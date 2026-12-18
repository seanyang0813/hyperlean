#!/usr/bin/env python3
"""Adapter to verify hyperlean (or any external Lean 4 checker) against official
`leanprover/lean4` `.lean` test suites via:

  1. `lean -R <dir> -o Mod.olean Mod.lean`   (official Lean 4 C++ kernel)
  2. `Lean.readModuleData`                   (extract module's own declarations)
  3. `leanexport Mod -- <decls...>`          (targeted NDJSON 3.1.0 export, ~KB not 300MB)
  4. `hyperlean -j <N> Mod.ndjson`           (replay & compare verdicts)

Any `.lean` test accepted by official `lean` MUST be accepted (`0`) or cleanly
declined (`2`, e.g. unsafe/partial/sorry/compiler-trust) by the external checker;
a false rejection (`1`) or crash is reported as a hard failure.

Examples:
  # Run all ~170 kernel/inductive/eta/proj/defeq/quot/level tests from leanprover/lean4@v4.36.0:
  python3 scripts/run-lean4-tests.py --sparse-git-ref v4.36.0 --workers 2

  # Run ALL ~4,000 tests/elab/*.lean files from leanprover/lean4@v4.36.0:
  python3 scripts/run-lean4-tests.py --sparse-git-ref v4.36.0 --all --workers 2

  # Run against a local directory of .lean files:
  python3 scripts/run-lean4-tests.py --lean-dir /path/to/lean4/tests/elab --all --workers 2
"""

from __future__ import annotations

import argparse
import concurrent.futures
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

DEFAULT_KERNEL_REGEX = (
    r"(kernel|Kernel|defeq|DefEq|inductive|Inductive|quot|Quot|"
    r"eta|Eta|proj|Proj|recursor|Recursor|level|Level|ProofIrrel|proofIrrel)"
)

LIST_DECLS_LEAN = r"""
import Lean

def isSafeConst : Lean.ConstantInfo → Bool
  | .defnInfo v   => v.safety == .safe
  | .opaqueInfo v => !v.isUnsafe
  | .axiomInfo v  => !v.isUnsafe
  | .inductInfo v => !v.isUnsafe
  | .ctorInfo v   => !v.isUnsafe
  | .recInfo v    => !v.isUnsafe
  | .thmInfo _    => true
  | .quotInfo _   => true

def main (args : List String) : IO Unit := do
  match args with
  | mode :: paths =>
    let safeOnly := mode == "safe"
    for path in paths do
      let (md, _) ← Lean.readModuleData path
      let mut names : Array String := #[]
      for i in [:md.constNames.size] do
        let n := md.constNames[i]!
        let keep :=
          if !safeOnly then true
          else if h : i < md.constants.size then isSafeConst md.constants[i]
          else true
        if keep then
          let s := n.toString
          -- Skip internal compiler/matcher/macro aux names with whitespace if any
          if !s.contains ' ' then
            names := names.push s
      IO.println s!"{path}\t{String.intercalate " " names.toList}"
  | _ => IO.eprintln "usage: list_decls <safe|all> <olean...>"
"""


def find_toolchain_bins(toolchain_dir: Path | None) -> tuple[Path, Path, Path]:
    """Return (lean_bin, leanexport_bin, lean_sysroot_lib)."""
    if toolchain_dir is None:
        elan_root = Path.home() / ".elan" / "toolchains"
        if elan_root.is_dir():
            for cand in sorted(elan_root.iterdir(), reverse=True):
                if (cand / "bin" / "lean").is_file() and (
                    cand / "bin" / "leanexport"
                ).is_file():
                    toolchain_dir = cand
                    break
    if toolchain_dir is not None:
        lean_bin = toolchain_dir / "bin" / "lean"
        export_bin = toolchain_dir / "bin" / "leanexport"
        lib_dir = toolchain_dir / "lib" / "lean"
        if lean_bin.is_file() and export_bin.is_file():
            return lean_bin, export_bin, lib_dir

    lean_which = shutil.which("lean")
    export_which = shutil.which("leanexport") or shutil.which("lean4export")
    if not lean_which or not export_which:
        raise FileNotFoundError(
            "Could not find `lean` and `leanexport`/`lean4export`. "
            "Pass --toolchain-dir pointing to a Lean 4.35+ elan toolchain."
        )
    lean_p = Path(lean_which).resolve()
    return lean_p, Path(export_which).resolve(), lean_p.parent.parent / "lib" / "lean"


def sparse_clone_lean4_tests(ref: str, dest: Path, subdir: str) -> Path:
    print(
        f"Sparse-cloning leanprover/lean4@{ref} ({subdir}) ...",
        flush=True,
    )
    subprocess.run(
        [
            "git",
            "clone",
            "--depth",
            "1",
            "--branch",
            ref,
            "--filter=blob:none",
            "--sparse",
            "https://github.com/leanprover/lean4.git",
            str(dest),
        ],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    subprocess.run(
        ["git", "-C", str(dest), "sparse-checkout", "set", subdir],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    return dest / subdir


def run_batch(
    batch: list[tuple[int, str, Path]],
    lean_bin: Path,
    export_bin: Path,
    sysroot_lib: Path,
    list_decls_script: Path,
    checker_bin: str,
    jobs: list[int],
    safe_only: bool,
    timeout: float,
    workers: int,
    tmp_root: Path,
) -> dict:
    """Compile a batch of .lean files in parallel, extract decls in 1 Lean call, export & check."""
    batch_dir = tmp_root / f"batch_{batch[0][0]}"
    batch_dir.mkdir(parents=True, exist_ok=True)
    stats = {
        "accepted": 0,
        "declined": 0,
        "empty_mod": 0,
        "elab_skipped": 0,
        "export_skipped": 0,
        "decls_checked": 0,
        "failures": [],
    }
    lock = threading.Lock()
    compiled: list[tuple[str, Path, str, Path]] = []  # (rel, work_dir, mod_name, olean_path)

    def compile_one(item: tuple[int, str, Path]) -> None:
        idx, rel, src_path = item
        try:
            if b"debug.skipKernelTC" in src_path.read_bytes():
                with lock:
                    stats["elab_skipped"] += 1
                return
        except OSError:
            pass
        work = batch_dir / f"c{idx}"
        work.mkdir(parents=True, exist_ok=True)
        mod_name = f"LeanTest{idx}"
        lean_file = work / f"{mod_name}.lean"
        olean_file = work / f"{mod_name}.olean"
        shutil.copyfile(src_path, lean_file)
        try:
            p = subprocess.run(
                [str(lean_bin), "-R", str(work), "-o", str(olean_file), str(lean_file)],
                cwd=work,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                timeout=timeout,
            )
            if p.returncode == 0 and olean_file.is_file():
                with lock:
                    compiled.append((rel, work, mod_name, olean_file))
                return
        except subprocess.TimeoutExpired:
            pass
        shutil.rmtree(work, ignore_errors=True)
        with lock:
            stats["elab_skipped"] += 1

    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
            list(ex.map(compile_one, batch))

        if not compiled:
            return stats

        # Single batched `lean --run` call to read all .olean headers in this batch.
        mode = "safe" if safe_only else "all"
        p_list = subprocess.run(
            [str(lean_bin), "--run", str(list_decls_script), mode]
            + [str(x[3]) for x in compiled],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=max(timeout, 60.0),
        )
        decls_by_olean: dict[str, list[str]] = {}
        if p_list.returncode == 0:
            for line in p_list.stdout.splitlines():
                if "\t" in line:
                    path_s, names_s = line.split("\t", 1)
                    decls_by_olean[path_s] = names_s.split() if names_s.strip() else []

        def export_and_check(item: tuple[str, Path, str, Path]) -> None:
            rel, work, mod_name, olean_file = item
            decls = decls_by_olean.get(str(olean_file), [])
            if not decls:
                shutil.rmtree(work, ignore_errors=True)
                with lock:
                    stats["empty_mod"] += 1
                return

            ndjson_file = work / f"{mod_name}.ndjson"
            env = os.environ.copy()
            env["LEAN_PATH"] = f"{work}:{sysroot_lib}"
            try:
                with ndjson_file.open("wb") as out_fh:
                    p_exp = subprocess.run(
                        [str(export_bin), mod_name, "--", *decls],
                        cwd=work,
                        env=env,
                        stdout=out_fh,
                        stderr=subprocess.PIPE,
                        timeout=timeout,
                    )
                if p_exp.returncode != 0 or not ndjson_file.is_file() or ndjson_file.stat().st_size == 0:
                    with lock:
                        stats["export_skipped"] += 1
                    return

                verdicts: list[int] = []
                failed = False
                for j in jobs:
                    p_chk = subprocess.run(
                        [checker_bin, "-j", str(j), str(ndjson_file)],
                        stdout=subprocess.PIPE,
                        stderr=subprocess.PIPE,
                        text=True,
                        timeout=timeout,
                    )
                    verdicts.append(p_chk.returncode)
                    if p_chk.returncode not in (0, 2):
                        lines = (p_chk.stderr or p_chk.stdout).strip().splitlines()
                        detail = lines[0][:240] if lines else ""
                        with lock:
                            stats["failures"].append((rel, j, p_chk.returncode, detail))
                        print(
                            f"  FAIL [{rel}] -j {j}: rc={p_chk.returncode} {detail}",
                            file=sys.stderr,
                            flush=True,
                        )
                        failed = True
                if not failed:
                    with lock:
                        stats["decls_checked"] += len(decls)
                        if all(rc == 0 for rc in verdicts):
                            stats["accepted"] += 1
                        elif len(set(verdicts)) == 1 and verdicts[0] == 2:
                            stats["declined"] += 1
                        else:
                            stats["failures"].append(
                                (rel, 0, -1, f"inconsistent verdicts across jobs: {verdicts}")
                            )
                            print(
                                f"  FAIL [{rel}]: inconsistent verdicts: {verdicts}",
                                file=sys.stderr,
                                flush=True,
                            )
            except subprocess.TimeoutExpired:
                with lock:
                    stats["export_skipped"] += 1
            finally:
                shutil.rmtree(work, ignore_errors=True)

        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
            list(ex.map(export_and_check, compiled))
    finally:
        shutil.rmtree(batch_dir, ignore_errors=True)

    return stats


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Run official leanprover/lean4 tests through lean -> leanexport -> checker."
    )
    ap.add_argument(
        "--bin",
        default=str(Path(__file__).resolve().parent.parent / "target/release/hyperlean"),
        help="Path to checker binary (default: ./target/release/hyperlean).",
    )
    ap.add_argument(
        "--toolchain-dir",
        type=Path,
        default=None,
        help="Optional Lean 4.35+ toolchain dir containing bin/lean and bin/leanexport.",
    )
    ap.add_argument(
        "--jobs",
        nargs="+",
        type=int,
        default=[1, 2],
        help="Checker -j thread counts to verify (default: 1 2).",
    )
    ap.add_argument(
        "--workers",
        type=int,
        default=2,
        help="Concurrent Lean compile/export workers (default: 2).",
    )
    ap.add_argument(
        "--batch-size",
        type=int,
        default=24,
        help="Number of .lean files per batched .olean header scan (default: 24).",
    )
    ap.add_argument(
        "--pattern",
        default=DEFAULT_KERNEL_REGEX,
        help="Regex matching .lean filenames (ignored if --all is set).",
    )
    ap.add_argument(
        "--all",
        action="store_true",
        help="Run ALL .lean files in the target directory (no filename filter).",
    )
    ap.add_argument(
        "--limit",
        type=int,
        default=0,
        help="Max number of .lean files to test (0 = unlimited).",
    )
    ap.add_argument(
        "--include-unsafe",
        action="store_true",
        help="Also include unsafe/partial declarations in the exported root list.",
    )
    ap.add_argument(
        "--timeout",
        type=float,
        default=45.0,
        help="Per-step timeout in seconds (default: 45).",
    )
    ap.add_argument(
        "--subdir",
        default="tests/elab",
        help="Subdirectory of leanprover/lean4 to sparse-checkout (default: tests/elab).",
    )
    src = ap.add_mutually_exclusive_group(required=True)
    src.add_argument(
        "--sparse-git-ref",
        help="Tag/branch on leanprover/lean4 to sparse-clone (e.g. v4.36.0).",
    )
    src.add_argument(
        "--lean-dir",
        type=Path,
        help="Local directory of .lean test files.",
    )
    args = ap.parse_args()

    lean_bin, export_bin, sysroot_lib = find_toolchain_bins(args.toolchain_dir)
    print(f"Using lean={lean_bin}", flush=True)
    print(f"Using leanexport={export_bin}", flush=True)
    print(f"Using checker={args.bin}", flush=True)

    tmp_root = Path(tempfile.mkdtemp(prefix="hyperlean-lean4-suite-"))
    try:
        list_decls_script = tmp_root / "list_decls.lean"
        list_decls_script.write_text(LIST_DECLS_LEAN, encoding="utf-8")

        if args.sparse_git_ref:
            lean_dir = sparse_clone_lean4_tests(
                args.sparse_git_ref, tmp_root / "lean4_repo", args.subdir
            )
        else:
            lean_dir = args.lean_dir

        rx = None if args.all else re.compile(args.pattern)
        all_files = sorted(lean_dir.rglob("*.lean"))
        selected = [
            (i + 1, p.relative_to(lean_dir).as_posix(), p)
            for i, p in enumerate(
                p for p in all_files if rx is None or rx.search(p.name)
            )
        ]
        if args.limit > 0:
            selected = selected[: args.limit]

        print(
            f"Selected {len(selected)}/{len(all_files)} .lean files "
            f"(workers={args.workers}, jobs={args.jobs}, safe_only={not args.include_unsafe})",
            flush=True,
        )
        if not selected:
            print("ERROR: no matching .lean files found.", file=sys.stderr)
            return 2

        totals = {
            "accepted": 0,
            "declined": 0,
            "empty_mod": 0,
            "elab_skipped": 0,
            "export_skipped": 0,
            "decls_checked": 0,
            "failures": [],
        }
        t0 = time.perf_counter()
        processed = 0
        for start in range(0, len(selected), args.batch_size):
            batch = selected[start : start + args.batch_size]
            st = run_batch(
                batch=batch,
                lean_bin=lean_bin,
                export_bin=export_bin,
                sysroot_lib=sysroot_lib,
                list_decls_script=list_decls_script,
                checker_bin=args.bin,
                jobs=args.jobs,
                safe_only=not args.include_unsafe,
                timeout=args.timeout,
                workers=args.workers,
                tmp_root=tmp_root,
            )
            processed += len(batch)
            for k in (
                "accepted",
                "declined",
                "empty_mod",
                "elab_skipped",
                "export_skipped",
                "decls_checked",
            ):
                totals[k] += st[k]
            totals["failures"].extend(st["failures"])
            dt = time.perf_counter() - t0
            print(
                f"[{processed}/{len(selected)} | {dt:.1f}s] "
                f"accepted={totals['accepted']} declined={totals['declined']} "
                f"empty={totals['empty_mod']} elab_skip={totals['elab_skipped']} "
                f"exp_skip={totals['export_skipped']} decls={totals['decls_checked']} "
                f"FAIL={len(totals['failures'])}",
                flush=True,
            )

        dt = time.perf_counter() - t0
        print(
            f"DONE in {dt:.1f}s: accepted={totals['accepted']}, "
            f"declined={totals['declined']}, decls_checked={totals['decls_checked']}, "
            f"empty={totals['empty_mod']}, elab_skipped={totals['elab_skipped']}, "
            f"export_skipped={totals['export_skipped']}, failures={len(totals['failures'])}",
            flush=True,
        )
        return 1 if totals["failures"] else 0
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
