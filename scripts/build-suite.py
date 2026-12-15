#!/usr/bin/env python3
"""Compile and export the custom local benchmark suite in `benchmarks/suite/` to NDJSON."""

import argparse
import os
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SUITE_DIR = ROOT / "benchmarks" / "suite"


def find_toolchain_dir(toolchain: str) -> Path:
    elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    norm = toolchain.replace("/", "--").replace(":", "---")
    tc_dir = elan_home / "toolchains" / norm
    if tc_dir.is_dir():
        return tc_dir
    raise RuntimeError(
        f"Toolchain {toolchain} not found at {tc_dir}. Install with: elan toolchain install {toolchain}"
    )


def main() -> int:
    ap = argparse.ArgumentParser(description="Compile & export benchmarks/suite/*.lean to NDJSON.")
    ap.add_argument(
        "--toolchain",
        default="leanprover/lean4:v4.36.0",
        help="Lean toolchain containing lean and leanexport.",
    )
    ap.add_argument(
        "--out-dir",
        type=Path,
        default=ROOT / "benchmarks" / "data" / "suite",
        help="Output directory for gitignored .ndjson exports.",
    )
    ap.add_argument("--only", nargs="+", help="Only build matching suite stems.")
    args = ap.parse_args()

    tc = find_toolchain_dir(args.toolchain)
    lean = tc / "bin" / "lean"
    leanexport = tc / "bin" / "leanexport"
    args.out_dir.mkdir(parents=True, exist_ok=True)

    files = sorted(SUITE_DIR.glob("*.lean"))
    if args.only:
        allow = set(args.only)
        files = [f for f in files if f.stem in allow]

    with tempfile.TemporaryDirectory(prefix="hyperbench_olean_") as tmp:
        tmp_path = Path(tmp)
        for src in files:
            stem = src.stem
            olean = tmp_path / f"{stem}.olean"
            out_file = args.out_dir / f"custom-{stem.lower()}.ndjson"
            part_file = out_file.with_suffix(".ndjson.part")
            print(f"[compile] {src.name}", flush=True)
            subprocess.run([str(lean), "-o", str(olean), str(src)], check=True)
            env = os.environ.copy()
            env["LEAN_PATH"] = f"{tmp_path}:{tc / 'lib' / 'lean'}"
            print(f"[export]  {stem} -> {out_file}", flush=True)
            try:
                with open(part_file, "wb") as f:
                    subprocess.run([str(leanexport), stem], env=env, stdout=f, check=True)
                part_file.replace(out_file)
                mb = out_file.stat().st_size / (1024 * 1024)
                print(f"[done]    {out_file.name} ({mb:.1f} MB)", flush=True)
            except BaseException:
                part_file.unlink(missing_ok=True)
                raise
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
