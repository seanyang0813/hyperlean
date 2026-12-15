#!/usr/bin/env python3
"""Benchmark hyperlean across locally exported .ndjson Lean 4 proof corpora."""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def run_timed(cmd: list[str], timeout: int) -> tuple[int, float, float, float, float, str]:
    t0 = time.perf_counter()
    proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    timed_out = [False]

    def kill_proc() -> None:
        timed_out[0] = True
        try:
            proc.kill()
        except OSError:
            pass

    timer = threading.Timer(timeout, kill_proc)
    timer.start()
    _, status, ru = os.wait4(proc.pid, 0)
    timer.cancel()
    wall = time.perf_counter() - t0
    rc = -99 if timed_out[0] else os.waitstatus_to_exitcode(status)
    err = proc.stderr.read().decode(errors="replace").strip() if proc.stderr else ""
    return rc, wall, ru.ru_utime, ru.ru_stime, ru.ru_maxrss / 1024.0, err


def run_callgrind(binary: Path, corpus: Path) -> int | None:
    with tempfile.NamedTemporaryFile(prefix="cg_", suffix=".out", delete=False) as tf:
        out_path = tf.name
    try:
        proc = subprocess.run(
            [
                "valgrind",
                "--tool=callgrind",
                f"--callgrind-out-file={out_path}",
                str(binary),
                "-j",
                "1",
                str(corpus),
            ],
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            return None
        for line in Path(out_path).read_text(errors="replace").splitlines():
            m = re.match(r"^summary:\s*(\d+)", line)
            if m:
                return int(m.group(1))
        return None
    finally:
        try:
            os.unlink(out_path)
        except OSError:
            pass


def main() -> int:
    ap = argparse.ArgumentParser(description="Benchmark hyperlean on local .ndjson corpora.")
    ap.add_argument(
        "--bin",
        type=Path,
        default=ROOT / "target" / "release" / "hyperlean",
        help="Path to hyperlean binary.",
    )
    ap.add_argument(
        "--dir",
        type=Path,
        default=ROOT / "benchmarks" / "data",
        help="Directory containing .ndjson corpora (searched recursively).",
    )
    ap.add_argument("--jobs", type=int, nargs="+", default=[1, 2], help="Thread counts (-j N).")
    ap.add_argument("--only", nargs="+", help="Only run corpora whose stem matches.")
    ap.add_argument("--timeout", type=int, default=300, help="Per-run timeout in seconds.")
    ap.add_argument("--callgrind", action="store_true", help="Also measure exact -j 1 callgrind Ir.")
    ap.add_argument("--json-out", type=Path, help="Optional JSON report path.")
    args = ap.parse_args()

    if not args.bin.is_file():
        print(f"Binary not found: {args.bin} (build first with cargo build --release)", file=sys.stderr)
        return 1

    corpora = sorted(p for p in args.dir.rglob("*.ndjson") if "_repos" not in p.parts)
    if args.only:
        allow = set(args.only)
        corpora = [p for p in corpora if p.stem in allow]
    if not corpora:
        print(f"No .ndjson files found under {args.dir}", file=sys.stderr)
        return 1

    hdr = f"{'Corpus':<18} {'Size':>7} {'Mode':<6} {'RC':>3} {'Wall(s)':>8} {'User(s)':>8} {'Sys(s)':>6} {'RSS(MB)':>8}"
    if args.callgrind:
        hdr += f" {'Ir':>15}"
    print(hdr)
    print("-" * len(hdr))

    results = []
    any_fail = False
    for path in corpora:
        mb = path.stat().st_size / (1024 * 1024)
        ir_val = run_callgrind(args.bin, path) if args.callgrind else None
        for j in args.jobs:
            rc, wall, ut, st, rss, err = run_timed([str(args.bin), "-j", str(j), str(path)], args.timeout)
            if rc != 0:
                any_fail = True
            row = f"{path.stem:<18} {mb:6.0f}M -j {j:<3} {rc:>3} {wall:>8.2f} {ut:>8.2f} {st:>6.2f} {rss:>8.0f}"
            if args.callgrind:
                row += f" {ir_val:>15,d}" if (j == 1 and ir_val is not None) else f" {'-':>15}"
            if rc != 0 and err:
                row += f"  [{err.splitlines()[-1][:60]}]"
            print(row, flush=True)
            results.append(
                {
                    "corpus": path.stem,
                    "size_bytes": path.stat().st_size,
                    "jobs": j,
                    "rc": rc,
                    "wall_s": round(wall, 3),
                    "user_s": round(ut, 3),
                    "sys_s": round(st, 3),
                    "rss_mb": round(rss, 1),
                    "ir": ir_val if j == 1 else None,
                }
            )

    if args.json_out:
        args.json_out.write_text(json.dumps(results, indent=2) + "\n")
    return 1 if any_fail else 0


if __name__ == "__main__":
    raise SystemExit(main())
