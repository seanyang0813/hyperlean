#!/usr/bin/env python3
"""Fetch and export representative Lean 4 proof workloads locally into NDJSON.

Reads `benchmarks/workloads.json` and writes `.ndjson` exports into a gitignored
output directory (default: `benchmarks/data/`). Never commits exports to git.
"""

import argparse
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "benchmarks" / "workloads.json"


def find_toolchain_dir(toolchain: str) -> Path:
    elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    norm = toolchain.replace("/", "--").replace(":", "---")
    tc_dir = elan_home / "toolchains" / norm
    if tc_dir.is_dir():
        return tc_dir
    raise RuntimeError(
        f"Toolchain {toolchain} not found at {tc_dir}. Install it with: elan toolchain install {toolchain}"
    )


def ensure_repo(url: str, ref: str | None, dest: Path) -> None:
    if dest.exists():
        return
    dest.parent.mkdir(parents=True, exist_ok=True)
    cmd = ["git", "clone", "--depth", "1"]
    if ref:
        cmd += ["--branch", ref]
    cmd += [url, str(dest)]
    subprocess.run(cmd, check=True)


def run_export_to_file(cmd: list[str], out_file: Path, *, env: dict[str, str] | None = None, cwd: Path | None = None) -> None:
    part_file = out_file.with_suffix(out_file.suffix + ".part")
    try:
        with open(part_file, "wb") as f:
            subprocess.run(cmd, env=env, cwd=cwd, stdout=f, check=True)
        part_file.replace(out_file)
    except BaseException:
        part_file.unlink(missing_ok=True)
        raise


def export_lean_module(w: dict, out_file: Path) -> None:
    tc = find_toolchain_dir(w["toolchain"])
    leanexport = tc / "bin" / "leanexport"
    env = os.environ.copy()
    env["LEAN_PATH"] = str(tc / "lib" / "lean")
    cmd = [str(leanexport), w["module"]]
    if w.get("export_decls"):
        cmd += ["--"] + w["export_decls"]
    print(f"[export] {w['id']} -> {out_file}")
    run_export_to_file(cmd, out_file, env=env)


def export_lean_file(w: dict, out_file: Path, repos_dir: Path, tmp_olean: Path) -> None:
    tc = find_toolchain_dir(w["toolchain"])
    repo_slug = w["source"].replace("/", "_")
    repo_dir = repos_dir / repo_slug
    ensure_repo(w["url"], w.get("ref"), repo_dir)

    src_file = repo_dir / w["path"]
    mod_name = src_file.stem
    tmp_olean.mkdir(parents=True, exist_ok=True)
    olean = tmp_olean / f"{mod_name}.olean"

    print(f"[compile] {w['id']} ({src_file.name})")
    subprocess.run([str(tc / "bin" / "lean"), "-o", str(olean), str(src_file)], check=True)

    env = os.environ.copy()
    env["LEAN_PATH"] = f"{tmp_olean}:{tc / 'lib' / 'lean'}"
    print(f"[export] {w['id']} -> {out_file}")
    run_export_to_file([str(tc / "bin" / "leanexport"), mod_name], out_file, env=env)


def export_lake_project(w: dict, out_file: Path, repos_dir: Path) -> None:
    repo_slug = w["source"].replace("/", "_")
    repo_dir = repos_dir / repo_slug
    ensure_repo(w["url"], w.get("ref"), repo_dir)
    proj_dir = repo_dir / w["subdir"] if w.get("subdir") else repo_dir

    if w.get("pre_build"):
        print(f"[pre-build] {w['id']}: {w['pre_build']}")
        subprocess.run(w["pre_build"], shell=True, cwd=proj_dir, check=True)

    print(f"[lake build] {w['id']} ({w['module']})")
    subprocess.run(["lake", "build", w["module"]], cwd=proj_dir, check=True)

    leanexport = shutil.which("leanexport") or shutil.which("lean4export")
    if w.get("toolchain"):
        tc = find_toolchain_dir(w["toolchain"])
        cand = tc / "bin" / "leanexport"
        if cand.is_file():
            leanexport = str(cand)
    if not leanexport:
        raise RuntimeError(
            f"No leanexport/lean4export binary found on PATH for {w['id']}; install Lean v4.36.0 or lean4export."
        )

    cmd = ["lake", "env", leanexport, w["module"]]
    if w.get("export_decls"):
        cmd += ["--"] + w["export_decls"]
    print(f"[export] {w['id']} -> {out_file}")
    run_export_to_file(cmd, out_file, cwd=proj_dir)


def main() -> int:
    ap = argparse.ArgumentParser(description="Fetch/export Lean 4 proof workloads locally.")
    ap.add_argument("--list", action="store_true", help="List cataloged workloads and exit.")
    ap.add_argument("--category", nargs="+", help="Filter workloads by category.")
    ap.add_argument("--only", nargs="+", help="Filter workloads by id.")
    ap.add_argument(
        "--out-dir",
        type=Path,
        default=ROOT / "benchmarks" / "data",
        help="Output directory for local .ndjson exports (gitignored).",
    )
    ap.add_argument("--force", action="store_true", help="Re-export even if output exists.")
    args = ap.parse_args()

    manifest = json.loads(MANIFEST.read_text())
    workloads = manifest["workloads"]

    if args.list:
        print(f"{'ID':<22} {'Category':<19} {'Kind':<13} {'Source'}")
        print("-" * 82)
        for w in workloads:
            print(f"{w['id']:<22} {w['category']:<19} {w['kind']:<13} {w['source']}")
        return 0

    selected = workloads
    if args.category:
        cats = set(args.category)
        selected = [w for w in selected if w["category"] in cats]
    if args.only:
        ids = set(args.only)
        selected = [w for w in selected if w["id"] in ids]

    if not selected:
        print("No matching workloads selected. Use --list to see available IDs.", file=sys.stderr)
        return 1

    args.out_dir.mkdir(parents=True, exist_ok=True)
    repos_dir = args.out_dir / "_repos"
    tmp_olean = args.out_dir / "_olean"

    for w in selected:
        out_file = args.out_dir / f"{w['id']}.ndjson"
        if out_file.exists() and not args.force:
            mb = out_file.stat().st_size / (1024 * 1024)
            print(f"[skip] {w['id']} already exists ({mb:.1f} MB)")
            continue
        kind = w["kind"]
        if kind == "lean_module":
            export_lean_module(w, out_file)
        elif kind == "lean_file":
            export_lean_file(w, out_file, repos_dir, tmp_olean)
        elif kind == "lake_project":
            export_lake_project(w, out_file, repos_dir)
        else:
            raise ValueError(f"Unknown workload kind: {kind}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
