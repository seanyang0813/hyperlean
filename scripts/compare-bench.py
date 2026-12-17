#!/usr/bin/env python3
"""Multi-dimensional head-to-head benchmark suite with geometric mean summary.

Compares `hyperlean` against `slean-kcheck` (or another baseline binary) across
a directory of real-world Lean 4 `.ndjson` proof corpora on:
  - Single-threaded (-j 1): wall time, CPU time (user+sys), peak RSS, throughput (MB/s)
  - Multi-threaded (-j N): wall time, CPU time (user+sys), peak RSS, parallel scaling
  - Optional exact instruction counts (-j 1 Callgrind Ir)
  - Geometric mean ratios (baseline / hyperlean; >1.00x means hyperlean is faster / leaner)
  - Per-category geometric mean breakdown
"""

import argparse
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import threading
import time
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

CATEGORY_MAP = {
    "init": "stdlib",
    "std": "stdlib",
    "lake": "stdlib",
    "lean-compiler": "compiler",
    "lean-meta-grind": "compiler",
    "kernel-reduce": "kernel-stress",
    "big-proof": "kernel-stress",
    "recursion-match": "kernel-stress",
    "bv-lrat": "sat-bv",
    "bv-sat": "sat-bv",
    "structures": "algebra-structures",
    "grind": "tactics-automation",
    "simp": "tactics-automation",
    "reachability": "decide-kernel",
    "con-leche": "verified-systems",
    "cedar": "verified-systems",
    "custom-bignatbitops": "custom-suite",
    "custom-deepconversion": "custom-suite",
    "custom-deepetadiamond": "custom-suite",
    "custom-mutualrecbrec": "custom-suite",
    "custom-wideparallel": "custom-suite",
}


def geomean(values: list[float]) -> float | None:
    pos = [v for v in values if v is not None and v > 0]
    if not pos:
        return None
    return math.exp(sum(math.log(v) for v in pos) / len(pos))


def build_cmd(kind: str, binary: Path, corpus: Path, jobs: int) -> list[str]:
    if kind == "hyperlean":
        return [str(binary), "-j", str(jobs), str(corpus)]
    if kind == "slean":
        return [str(binary), "check", str(corpus), "-j", str(jobs)]
    raise ValueError(f"Unknown checker kind: {kind}")


def run_timed(cmd: list[str], timeout: int) -> dict:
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
    return {
        "rc": rc,
        "wall_s": round(wall, 4),
        "user_s": round(ru.ru_utime, 4),
        "sys_s": round(ru.ru_stime, 4),
        "cpu_s": round(ru.ru_utime + ru.ru_stime, 4),
        "rss_mb": round(ru.ru_maxrss / 1024.0, 1),
        "err": err.splitlines()[-1][:80] if (rc != 0 and err) else "",
    }


def run_callgrind(cmd: list[str]) -> int | None:
    with tempfile.NamedTemporaryFile(prefix="cg_", suffix=".out", delete=False) as tf:
        out_path = tf.name
    try:
        proc = subprocess.run(
            ["valgrind", "--tool=callgrind", f"--callgrind-out-file={out_path}", *cmd],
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


def fmt_ratio(base: float | None, cand: float | None) -> str:
    if not base or not cand or base <= 0 or cand <= 0:
        return "   -  "
    r = base / cand
    return f"{r:5.2f}x"


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Multi-dimensional hyperlean vs slean benchmark with geometric mean."
    )
    ap.add_argument(
        "--hyperlean",
        type=Path,
        default=ROOT / "target" / "release" / "hyperlean",
        help="Path to hyperlean binary.",
    )
    ap.add_argument(
        "--slean",
        type=Path,
        default=Path("/home/antigravity/top-checkers/slean/target/release/slean-kcheck"),
        help="Path to slean-kcheck binary.",
    )
    ap.add_argument(
        "--dirs",
        type=Path,
        nargs="+",
        default=[Path("/home/antigravity/corpora")],
        help="Directories to scan recursively for .ndjson corpora.",
    )
    ap.add_argument("--jobs", type=int, nargs="+", default=[1, 2], help="Thread counts to test.")
    ap.add_argument("--only", nargs="+", help="Only run corpora matching these stems.")
    ap.add_argument("--exclude", nargs="+", default=[], help="Skip corpora matching these stems.")
    ap.add_argument("--timeout", type=int, default=240, help="Per-run timeout in seconds.")
    ap.add_argument("--callgrind", action="store_true", help="Also compare -j 1 Callgrind Ir.")
    ap.add_argument("--json-out", type=Path, help="Write full structured JSON results.")
    args = ap.parse_args()

    if not args.hyperlean.is_file():
        print(f"hyperlean binary not found: {args.hyperlean}", file=sys.stderr)
        return 1
    if not args.slean.is_file():
        print(f"slean binary not found: {args.slean}", file=sys.stderr)
        return 1

    seen: dict[str, Path] = {}
    for d in args.dirs:
        if not d.exists():
            continue
        for p in sorted(d.rglob("*.ndjson")):
            if "_repos" in p.parts:
                continue
            seen.setdefault(p.stem, p)

    allow = set(args.only) if args.only else None
    deny = set(args.exclude)
    corpora = [
        (stem, path)
        for stem, path in sorted(seen.items())
        if (allow is None or stem in allow) and stem not in deny
    ]
    if not corpora:
        print("No matching .ndjson corpora found.", file=sys.stderr)
        return 1

    print(f"Comparing hyperlean ({args.hyperlean}) vs slean ({args.slean})")
    print(f"Corpora ({len(corpora)}): {', '.join(s for s, _ in corpora)}")
    print(f"Thread modes: {', '.join(f'-j {j}' for j in args.jobs)}\n")

    records: list[dict] = []
    for stem, path in corpora:
        size_mb = path.stat().st_size / (1024 * 1024)
        cat = CATEGORY_MAP.get(stem, "other")
        rec: dict = {
            "corpus": stem,
            "category": cat,
            "size_mb": round(size_mb, 1),
            "runs": {},
        }

        # Warm OS page cache so neither checker pays asymmetric cold disk I/O
        if size_mb <= 2048.0:
            try:
                with path.open("rb") as fh:
                    while fh.read(4 << 20):
                        pass
            except OSError:
                pass
        for j in args.jobs:
            h_res = run_timed(build_cmd("hyperlean", args.hyperlean, path, j), args.timeout)
            s_res = run_timed(build_cmd("slean", args.slean, path, j), args.timeout)
            rec["runs"][str(j)] = {"hyperlean": h_res, "slean": s_res}
            print(
                f"[{stem:<16} {size_mb:5.0f}M -j {j}] "
                f"hyperlean: rc={h_res['rc']} wall={h_res['wall_s']:6.2f}s cpu={h_res['cpu_s']:6.2f}s rss={h_res['rss_mb']:6.0f}M | "
                f"slean: rc={s_res['rc']} wall={s_res['wall_s']:6.2f}s cpu={s_res['cpu_s']:6.2f}s rss={s_res['rss_mb']:6.0f}M | "
                f"wall={fmt_ratio(s_res['wall_s'], h_res['wall_s'])} cpu={fmt_ratio(s_res['cpu_s'], h_res['cpu_s'])} rss={fmt_ratio(s_res['rss_mb'], h_res['rss_mb'])}",
                flush=True,
            )

        if args.callgrind:
            h_ir = run_callgrind(build_cmd("hyperlean", args.hyperlean, path, 1))
            s_ir = run_callgrind(build_cmd("slean", args.slean, path, 1))
            rec["callgrind_ir"] = {"hyperlean": h_ir, "slean": s_ir}
            if h_ir and s_ir:
                print(
                    f"[{stem:<16} callgrind] hyperlean={h_ir/1e9:7.3f}G  slean={s_ir/1e9:7.3f}G  ratio={s_ir/h_ir:.2f}x",
                    flush=True,
                )

        records.append(rec)

    print("\n" + "=" * 96)
    print("GEOMETRIC MEAN SUMMARY (Ratio = slean / hyperlean; >1.00x means hyperlean wins)")
    print("=" * 96)

    summary: dict = {"modes": {}, "categories": {}}
    for j in args.jobs:
        js = str(j)
        valid = [
            r
            for r in records
            if r["runs"][js]["hyperlean"]["rc"] == 0 and r["runs"][js]["slean"]["rc"] == 0
        ]
        h_walls = [r["runs"][js]["hyperlean"]["wall_s"] for r in valid]
        s_walls = [r["runs"][js]["slean"]["wall_s"] for r in valid]
        h_cpus = [r["runs"][js]["hyperlean"]["cpu_s"] for r in valid]
        s_cpus = [r["runs"][js]["slean"]["cpu_s"] for r in valid]
        h_rss = [r["runs"][js]["hyperlean"]["rss_mb"] for r in valid]
        s_rss = [r["runs"][js]["slean"]["rss_mb"] for r in valid]
        h_mbps = [r["size_mb"] / r["runs"][js]["hyperlean"]["wall_s"] for r in valid]
        s_mbps = [r["size_mb"] / r["runs"][js]["slean"]["wall_s"] for r in valid]

        wall_ratios = [s / h for s, h in zip(s_walls, h_walls)]
        cpu_ratios = [s / h for s, h in zip(s_cpus, h_cpus)]
        rss_ratios = [s / h for s, h in zip(s_rss, h_rss)]

        gm_wall_r = geomean(wall_ratios)
        gm_cpu_r = geomean(cpu_ratios)
        gm_rss_r = geomean(rss_ratios)
        gm_h_wall = geomean(h_walls)
        gm_s_wall = geomean(s_walls)
        gm_h_cpu = geomean(h_cpus)
        gm_s_cpu = geomean(s_cpus)
        gm_h_rss = geomean(h_rss)
        gm_s_rss = geomean(s_rss)
        gm_h_mbps = geomean(h_mbps)
        gm_s_mbps = geomean(s_mbps)

        summary["modes"][js] = {
            "passed_both": len(valid),
            "total": len(records),
            "geomean_wall_ratio": round(gm_wall_r, 4) if gm_wall_r else None,
            "geomean_cpu_ratio": round(gm_cpu_r, 4) if gm_cpu_r else None,
            "geomean_rss_ratio": round(gm_rss_r, 4) if gm_rss_r else None,
            "geomean_hyperlean_wall_s": round(gm_h_wall, 3) if gm_h_wall else None,
            "geomean_slean_wall_s": round(gm_s_wall, 3) if gm_s_wall else None,
            "geomean_hyperlean_cpu_s": round(gm_h_cpu, 3) if gm_h_cpu else None,
            "geomean_slean_cpu_s": round(gm_s_cpu, 3) if gm_s_cpu else None,
            "geomean_hyperlean_rss_mb": round(gm_h_rss, 1) if gm_h_rss else None,
            "geomean_slean_rss_mb": round(gm_s_rss, 1) if gm_s_rss else None,
            "geomean_hyperlean_mbps": round(gm_h_mbps, 2) if gm_h_mbps else None,
            "geomean_slean_mbps": round(gm_s_mbps, 2) if gm_s_mbps else None,
        }

        print(f"\nMode -j {j} ({len(valid)}/{len(records)} corpora passed both):")
        print(
            f"  Wall Time  : hyperlean={gm_h_wall:6.2f}s  slean={gm_s_wall:6.2f}s  geomean={gm_wall_r:.3f}x"
        )
        print(
            f"  CPU Time   : hyperlean={gm_h_cpu:6.2f}s  slean={gm_s_cpu:6.2f}s  geomean={gm_cpu_r:.3f}x"
        )
        print(
            f"  Peak RSS   : hyperlean={gm_h_rss:6.0f}M  slean={gm_s_rss:6.0f}M  geomean={gm_rss_r:.3f}x"
        )
        print(
            f"  Throughput : hyperlean={gm_h_mbps:6.1f} MB/s  slean={gm_s_mbps:6.1f} MB/s"
        )

        by_cat: dict[str, list[dict]] = defaultdict(list)
        for r in valid:
            by_cat[r["category"]].append(r)
        print("  By category (wall / cpu / rss ratio):")
        for cat, items in sorted(by_cat.items()):
            cw = geomean([i["runs"][js]["slean"]["wall_s"] / i["runs"][js]["hyperlean"]["wall_s"] for i in items])
            cc = geomean([i["runs"][js]["slean"]["cpu_s"] / i["runs"][js]["hyperlean"]["cpu_s"] for i in items])
            cr = geomean([i["runs"][js]["slean"]["rss_mb"] / i["runs"][js]["hyperlean"]["rss_mb"] for i in items])
            print(f"    {cat:<20} (n={len(items)}): wall={cw:5.2f}x  cpu={cc:5.2f}x  rss={cr:5.2f}x")

    if 1 in args.jobs and len(args.jobs) > 1:
        for j in args.jobs:
            if j == 1:
                continue
            js = str(j)
            both = [
                r
                for r in records
                if r["runs"]["1"]["hyperlean"]["rc"] == 0
                and r["runs"][js]["hyperlean"]["rc"] == 0
                and r["runs"]["1"]["slean"]["rc"] == 0
                and r["runs"][js]["slean"]["rc"] == 0
            ]
            h_scale = geomean([r["runs"]["1"]["hyperlean"]["wall_s"] / r["runs"][js]["hyperlean"]["wall_s"] for r in both])
            s_scale = geomean([r["runs"]["1"]["slean"]["wall_s"] / r["runs"][js]["slean"]["wall_s"] for r in both])
            print(f"\nParallel scaling (-j 1 -> -j {j} wall speedup): hyperlean={h_scale:.2f}x  slean={s_scale:.2f}x")

    if args.callgrind:
        cg_ratios = [
            r["callgrind_ir"]["slean"] / r["callgrind_ir"]["hyperlean"]
            for r in records
            if r.get("callgrind_ir")
            and r["callgrind_ir"]["hyperlean"]
            and r["callgrind_ir"]["slean"]
        ]
        if cg_ratios:
            print(f"\nCallgrind -j 1 Ir geomean (slean / hyperlean): {geomean(cg_ratios):.3f}x")

    if args.json_out:
        args.json_out.write_text(json.dumps({"summary": summary, "records": records}, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
