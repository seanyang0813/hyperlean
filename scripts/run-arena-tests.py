#!/usr/bin/env python3
"""Run Lean Kernel Arena and exported kernel-spec NDJSON test suites.

Supports three input modes (stdlib-only, zero external dependencies):
  1. --tarball-url URL          Download & extract a good/ + bad/ tarball
                                (e.g. https://arena.lean-lang.org/lean-arena-tests.tar.gz)
  2. --good-bad-dir DIR         Run all DIR/good/**/*.ndjson (expect 0),
                                DIR/bad/**/*.ndjson (expect 1), and optional
                                DIR/either/**/*.ndjson (expect 0 or 1).
                                Works directly on HYPERLEAN_DUMP_SPEC_DIR output.
  3. --results-json JSON --tests-dir DIR
                                Run tests listed in a local lean-kernel-arena
                                results.json manifest.
"""

from __future__ import annotations

import argparse
import json
import os
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import urllib.request
from pathlib import Path
from typing import Iterable

DEFAULT_TARBALL_URL = "https://arena.lean-lang.org/lean-arena-tests.tar.gz"
CODE_MAP: dict[str, set[int]] = {
    "accept": {0},
    "reject": {1},
    "decline": {2},
    "either": {0, 1},
}


def collect_good_bad(root: Path, exclude: set[str]) -> list[tuple[str, Path, set[int]]]:
    cases: list[tuple[str, Path, set[int]]] = []
    for bucket, expected in (("good", {0}), ("bad", {1}), ("either", {0, 1})):
        bucket_dir = root / bucket
        if not bucket_dir.is_dir():
            continue
        for path in sorted(bucket_dir.rglob("*.ndjson")):
            rel = path.relative_to(root).as_posix()
            stem = rel[: -len(".ndjson")]
            if rel in exclude or stem in exclude:
                continue
            cases.append((rel, path, expected))
    return cases


def collect_results_json(
    results_path: Path, tests_dir: Path, exclude: set[str]
) -> list[tuple[str, Path, set[int]]]:
    with results_path.open("r", encoding="utf-8") as fh:
        data = json.load(fh)
    cases: list[tuple[str, Path, set[int]]] = []
    for entry in data["tests"]:
        name = entry["name"]
        if name in exclude:
            continue
        outcome = entry["outcome"]
        if outcome not in CODE_MAP:
            raise ValueError(f"unknown outcome {outcome!r} for test {name!r}")
        path = tests_dir / f"{name}.ndjson"
        if not path.is_file():
            raise FileNotFoundError(f"missing test file: {path}")
        cases.append((name, path, CODE_MAP[outcome]))
    return cases


def safe_extract_tarball(url: str, dest: Path) -> None:
    req = urllib.request.Request(
        url, headers={"User-Agent": "hyperlean-arena-test-runner/1.0"}
    )
    archive_path = dest / "archive.tar.gz"
    with urllib.request.urlopen(req, timeout=120) as resp, archive_path.open("wb") as out:
        shutil.copyfileobj(resp, out)

    extract_root = dest / "extracted"
    extract_root.mkdir(parents=True, exist_ok=True)
    resolved_root = extract_root.resolve()
    with tarfile.open(archive_path, mode="r:gz") as tf:
        for member in tf.getmembers():
            if not member.isfile():
                continue
            target = (extract_root / member.name).resolve()
            if resolved_root not in target.parents:
                raise ValueError(f"unsafe tarball member path: {member.name!r}")
            target.parent.mkdir(parents=True, exist_ok=True)
            src = tf.extractfile(member)
            if src is None:
                continue
            with src, target.open("wb") as dst:
                shutil.copyfileobj(src, dst)


def run_suite(
    checker_bin: str,
    extra_args: list[str],
    cases: Iterable[tuple[str, Path, set[int]]],
    jobs_list: list[int],
    pass_jobs_flag: bool,
    timeout_sec: float | None,
) -> int:
    case_list = list(cases)
    if not case_list:
        print("ERROR: no .ndjson test cases found", file=sys.stderr)
        return 2

    good_n = sum(1 for _, _, exp in case_list if exp == {0})
    bad_n = sum(1 for _, _, exp in case_list if exp == {1})
    other_n = len(case_list) - good_n - bad_n
    print(
        f"Loaded {len(case_list)} tests "
        f"(accept={good_n}, reject={bad_n}, other={other_n})"
    )

    total_fail = 0
    for j in jobs_list:
        t0 = time.perf_counter()
        passed = 0
        failed: list[tuple[str, set[int], int | str, str]] = []
        for name, path, expected in case_list:
            cmd = [checker_bin, *extra_args]
            if pass_jobs_flag:
                cmd.extend(["-j", str(j)])
            cmd.append(str(path))
            try:
                proc = subprocess.run(
                    cmd,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                    timeout=timeout_sec,
                )
            except subprocess.TimeoutExpired:
                failed.append((name, expected, "TIMEOUT", f">{timeout_sec}s"))
                continue

            if proc.returncode in expected:
                passed += 1
            else:
                snippet = (proc.stderr or proc.stdout).strip().splitlines()
                msg = snippet[0][:240] if snippet else ""
                failed.append((name, expected, proc.returncode, msg))

        dt = time.perf_counter() - t0
        label = f"-j {j}" if pass_jobs_flag else "default"
        print(f"[{label}] {passed}/{len(case_list)} passed in {dt:.2f}s")
        for name, expected, got, msg in failed:
            exp_str = "/".join(str(x) for x in sorted(expected))
            print(
                f"  FAIL {name}: expected={exp_str} got={got} detail={msg!r}",
                file=sys.stderr,
            )
        total_fail += len(failed)

    return 1 if total_fail else 0


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Run Lean Kernel Arena or exported spec NDJSON suites."
    )
    ap.add_argument(
        "--bin",
        default=str(Path(__file__).resolve().parent.parent / "target/release/hyperlean"),
        help="Path to the checker binary (default: ./target/release/hyperlean).",
    )
    ap.add_argument(
        "--extra-args",
        default="",
        help="Optional extra flags passed to the checker before -j / file path.",
    )
    ap.add_argument(
        "--jobs",
        nargs="+",
        type=int,
        default=[1, 2, 4],
        help="Thread counts to test with -j (default: 1 2 4).",
    )
    ap.add_argument(
        "--no-jobs-flag",
        action="store_true",
        help="Do not pass -j N (useful for testing third-party single-threaded checkers).",
    )
    ap.add_argument(
        "--timeout",
        type=float,
        default=120.0,
        help="Per-test timeout in seconds (default: 120).",
    )
    ap.add_argument(
        "--exclude",
        nargs="*",
        default=[],
        help="Optional test names or relative paths to exclude.",
    )

    src = ap.add_mutually_exclusive_group(required=True)
    src.add_argument(
        "--tarball-url",
        nargs="?",
        const=DEFAULT_TARBALL_URL,
        help=f"Download & run a good/+bad/ tarball (default URL: {DEFAULT_TARBALL_URL}).",
    )
    src.add_argument(
        "--good-bad-dir",
        type=Path,
        help="Directory containing good/ and bad/ NDJSON subtrees.",
    )
    src.add_argument(
        "--results-json",
        type=Path,
        help="Path to local lean-kernel-arena _build/results.json (requires --tests-dir).",
    )
    ap.add_argument(
        "--tests-dir",
        type=Path,
        help="Path to local lean-kernel-arena _build/tests directory.",
    )

    args = ap.parse_args()
    extra_args = shlex.split(args.extra_args) if args.extra_args else []
    exclude = set(args.exclude)
    jobs_list = [1] if args.no_jobs_flag else args.jobs

    if args.results_json is not None:
        if args.tests_dir is None:
            ap.error("--results-json requires --tests-dir")
        cases = collect_results_json(args.results_json, args.tests_dir, exclude)
        return run_suite(
            args.bin,
            extra_args,
            cases,
            jobs_list,
            pass_jobs_flag=not args.no_jobs_flag,
            timeout_sec=args.timeout,
        )

    if args.good_bad_dir is not None:
        cases = collect_good_bad(args.good_bad_dir, exclude)
        return run_suite(
            args.bin,
            extra_args,
            cases,
            jobs_list,
            pass_jobs_flag=not args.no_jobs_flag,
            timeout_sec=args.timeout,
        )

    tmp_dir = Path(tempfile.mkdtemp(prefix="hyperlean-arena-"))
    try:
        print(f"Downloading {args.tarball_url} ...")
        safe_extract_tarball(args.tarball_url, tmp_dir)
        extracted = tmp_dir / "extracted"
        cases = collect_good_bad(extracted, exclude)
        return run_suite(
            args.bin,
            extra_args,
            cases,
            jobs_list,
            pass_jobs_flag=not args.no_jobs_flag,
            timeout_sec=args.timeout,
        )
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
