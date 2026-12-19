#!/usr/bin/env python3
"""Benchmark hyperlean across Phase 1 (NDJSON parse), Phase 2 (checking), sys time, and Peak RSS."""
import argparse
import os
import re
import resource
import subprocess
import sys
import time
from pathlib import Path

DEFAULT_CORPORA = [
    ("init", "/home/antigravity/corpora/init.ndjson"),
    ("std", "/home/antigravity/corpora/std.ndjson"),
    ("con-leche", "/home/antigravity/corpora/con-leche.ndjson"),
    ("reachability", "/home/antigravity/corpora/reachability.ndjson"),
    ("lake", "/home/antigravity/corpora/lake.ndjson"),
    ("lean-meta-grind", "/home/antigravity/corpora/lean-meta-grind.ndjson"),
]

HELDOUT_CORPORA = [
    ("oai-algebra", "/home/antigravity/corpora/public-snapshots/openai-math-seed20261217/algebra-dimensionbound.ndjson"),
    ("oai-tactic", "/home/antigravity/corpora/public-snapshots/openai-math-seed20261217/tactic-wiremodel.ndjson"),
]


def run_one(bin_path: str, corpus_path: str, jobs: int, timeout: int):
    env = os.environ.copy()
    env["HYPERLEAN_STATS"] = "1"
    t0 = time.perf_counter()
    proc = subprocess.Popen(
        [bin_path, "-j", str(jobs), corpus_path],
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    _, status, rusage = os.wait4(proc.pid, 0)
    wall = time.perf_counter() - t0
    rc = os.waitstatus_to_exitcode(status)
    stderr = proc.stderr.read().decode("utf-8", errors="replace") if proc.stderr else ""
    if proc.stdout:
        proc.stdout.close()
    if proc.stderr:
        proc.stderr.close()

    user_s = rusage.ru_utime
    sys_s = rusage.ru_stime
    rss_mb = rusage.ru_maxrss / 1024.0

    p1 = re.search(r"phase1:\s+total=([0-9.]+)s\s+\(reserve=([0-9.]+)s fast=([0-9.]+)s slow=([0-9.]+)s evict=([0-9.]+)s", stderr)
    p2 = re.search(r"phase2:\s+total=([0-9.]+)s\s+\(prep=([0-9.]+)s check=([0-9.]+)s", stderr)
    p1_total = float(p1.group(1)) if p1 else 0.0
    p1_fast = float(p1.group(3)) if p1 else 0.0
    p1_slow = float(p1.group(4)) if p1 else 0.0
    p2_total = float(p2.group(1)) if p2 else 0.0
    p2_prep = float(p2.group(2)) if p2 else 0.0
    p2_check = float(p2.group(3)) if p2 else 0.0
    size_mb = os.path.getsize(corpus_path) / (1024 * 1024)
    return {
        "rc": rc,
        "wall": wall,
        "user": user_s,
        "sys": sys_s,
        "rss_mb": rss_mb,
        "size_mb": size_mb,
        "p1": p1_total,
        "p1_fast": p1_fast,
        "p1_slow": p1_slow,
        "p2": p2_total,
        "p2_prep": p2_prep,
        "p2_check": p2_check,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bin", default="/home/antigravity/hyperlean/target/release/hyperlean")
    ap.add_argument("--jobs", nargs="+", type=int, default=[1, 2])
    ap.add_argument("--heldout", action="store_true")
    ap.add_argument("--only", nargs="*", default=None)
    ap.add_argument("--timeout", type=int, default=180)
    args = ap.parse_args()

    corpora = list(DEFAULT_CORPORA)
    if args.heldout:
        corpora.extend(HELDOUT_CORPORA)
    if args.only:
        only = set(args.only)
        corpora = [(n, p) for (n, p) in corpora if n in only]

    hdr = f"{'corpus':16s} {'j':>2s} {'rc':>2s} {'wall':>7s} {'user':>7s} {'sys':>6s} {'P1':>6s} {'P1%':>5s} {'P1fast':>6s} {'P1slow':>6s} {'P2':>6s} {'P2prep':>6s} {'MB/s':>6s} {'RSS(MB)':>8s}"
    print(hdr, flush=True)
    print("-" * len(hdr), flush=True)
    for name, path in corpora:
        if not Path(path).exists():
            continue
        for j in args.jobs:
            r = run_one(args.bin, path, j, args.timeout)
            p1_pct = (100.0 * r["p1"] / r["wall"]) if r["wall"] > 0 else 0.0
            mbps = r["size_mb"] / r["wall"] if r["wall"] > 0 else 0.0
            print(
                f"{name:16s} {j:2d} {r['rc']:2d} {r['wall']:6.3f}s {r['user']:6.3f}s {r['sys']:5.3f}s "
                f"{r['p1']:5.3f}s {p1_pct:4.1f}% {r['p1_fast']:5.3f}s {r['p1_slow']:5.3f}s "
                f"{r['p2']:5.3f}s {r['p2_prep']:5.3f}s {mbps:6.1f} {r['rss_mb']:8.1f}",
                flush=True,
            )


if __name__ == "__main__":
    main()
