#!/usr/bin/env python3
"""Sample a reproducible random snapshot of Lean 4 proofs from public repos (`openai/math`),
compile and export them to `lean4export 3.1.0` NDJSON locally (gitignored), and benchmark
`hyperlean` vs `slean-kcheck-pgo` across `-j 1` and `-j 2` to guard against benchmark overfitting.
"""

import argparse
import json
import math
import os
import random
import re
import resource
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_HYPERLEAN = ROOT / "target" / "release" / "hyperlean"
DEFAULT_SLEAN = Path("/home/antigravity/top-checkers/slean/slean-kcheck-pgo")
DEFAULT_SPARSE = Path("/home/antigravity/corpora/openai-math-sparse")
DEFAULT_OAI_WS = Path("/home/antigravity/corpora/oai-ws")
DEFAULT_EXPORTER = Path("/home/antigravity/corpora/lean4export-434/.lake/build/bin/lean4export")
DEFAULT_TOOLCHAIN_434 = Path.home() / ".elan/toolchains/leanprover--lean4---v4.34.1"
DEFAULT_OUT = Path("/home/antigravity/corpora/public-snapshots")

ALLOWED_ROOTS = ("Init", "Std", "Lean", "Mathlib", "Batteries", "Aesop", "Qq", "OAI")


def git_prefetch_blobs(repo: Path, paths: list[str]) -> None:
    """Trigger one single Git promisor batch fetch for many candidate paths."""
    if not paths:
        return
    missing = [p for p in paths if not (repo / p).is_file()]
    if not missing:
        return
    subprocess.run(
        ["git", "-C", str(repo), "checkout", "HEAD", "--", *missing],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )


def git_read_blob(repo: Path, path: str) -> str | None:
    local = repo / path
    if local.is_file():
        try:
            return local.read_text(encoding="utf-8", errors="replace")
        except OSError:
            pass
    p = subprocess.run(
        ["git", "-C", str(repo), "show", f"HEAD:{path}"],
        capture_output=True,
        text=True,
    )
    if p.returncode != 0:
        return None
    return p.stdout


IMPORT_RE = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»]+)")


def parse_imports(text: str) -> list[str]:
    imps = []
    in_block = False
    for line in text.splitlines():
        s = line.strip()
        if in_block:
            if "-/" in s:
                in_block = False
            continue
        if not s or s.startswith("--") or s == "module":
            continue
        if s.startswith("/-"):
            if "-/" not in s:
                in_block = True
            continue
        m = IMPORT_RE.match(s)
        if m:
            imps.append(m.group(1))
        else:
            break
    return imps


def has_real_proof(text: str) -> bool:
    if re.search(r"\bsorry\b", text):
        return False
    return bool(re.search(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+", text, re.M))


def resolve_oai_closure(
    repo: Path,
    root_rel: str,
    max_local_files: int = 4,
    max_mathlib_imports: int = 8,
) -> dict[str, str] | None:
    """Resolve `OAI.*` local transitive imports for `root_rel` (e.g., `lean/OAI/...`).
    Returns map `{module_name: source_text}` or `None` if disqualified.
    """
    visited: dict[str, str] = {}
    mathlib_imps: set[str] = set()
    queue = [root_rel]

    while queue:
        rel = queue.pop(0)
        if not rel.startswith("lean/OAI/") or not rel.endswith(".lean"):
            return None
        mod = rel[len("lean/") : -len(".lean")].replace("/", ".")
        if mod in visited:
            continue
        if len(visited) >= max_local_files:
            return None
        txt = git_read_blob(repo, rel)
        if txt is None:
            return None
        if re.search(r"\bsorry\b", txt):
            return None
        imps = parse_imports(txt)
        for imp in imps:
            if imp == "Mathlib" or imp == "OAI":
                return None  # skip omnibus imports (multi-GB export)
            top = imp.split(".")[0]
            if top not in ALLOWED_ROOTS:
                return None
            if top == "Mathlib":
                mathlib_imps.add(imp)
                if len(mathlib_imps) > max_mathlib_imports:
                    return None
            elif top == "OAI":
                dep_rel = "lean/" + imp.replace(".", "/") + ".lean"
                queue.append(dep_rel)
        visited[mod] = txt

    return visited


def ensure_sparse_repo(sparse_dir: Path) -> str:
    if not (sparse_dir / ".git").exists():
        sparse_dir.parent.mkdir(parents=True, exist_ok=True)
        print(f"[clone] blobless openai/math index -> {sparse_dir}", flush=True)
        subprocess.run(
            [
                "git",
                "clone",
                "--depth=1",
                "--filter=blob:none",
                "--no-checkout",
                "https://github.com/openai/math.git",
                str(sparse_dir),
            ],
            check=True,
        )
    sha = (
        subprocess.check_output(["git", "-C", str(sparse_dir), "rev-parse", "HEAD"], text=True)
        .strip()
    )
    return sha


def list_oai_domains(sparse_dir: Path) -> dict[str, list[str]]:
    out = subprocess.check_output(
        ["git", "-C", str(sparse_dir), "ls-tree", "-r", "--name-only", "HEAD", "--", "lean/OAI"],
        text=True,
    )
    by_domain: dict[str, list[str]] = {}
    for line in out.splitlines():
        if not line.endswith(".lean"):
            continue
        parts = line.split("/")
        if len(parts) >= 4:
            by_domain.setdefault(parts[2], []).append(line)
    return by_domain


def compile_and_export(
    ws_dir: Path,
    exporter: Path,
    tc_bin: Path,
    root_mod: str,
    closure: dict[str, str],
    out_ndjson: Path,
    max_mb: float,
) -> tuple[bool, float, str]:
    """Write `closure` modules into `ws_dir`, compile with `lake build`, export NDJSON."""
    # Write files into ws_dir/OAI/...
    written_files = []
    for mod, txt in closure.items():
        rel = Path(*mod.split(".")).with_suffix(".lean")
        dst = ws_dir / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_text(txt, encoding="utf-8")
        written_files.append(dst)

    env = os.environ.copy()
    env["PATH"] = f"{tc_bin}:{env.get('PATH', '')}"

    # Compile root_mod (and its local OAI deps) using lake build
    b = subprocess.run(
        ["lake", "-d", str(ws_dir), "build", root_mod],
        env=env,
        capture_output=True,
        text=True,
        timeout=180,
    )
    if b.returncode != 0:
        err_tail = (b.stderr or b.stdout).strip().splitlines()[-3:]
        return False, 0.0, f"lake build failed: {' | '.join(err_tail)}"

    # Resolve LEAN_PATH via `lake env printenv LEAN_PATH`
    lp = subprocess.check_output(
        ["lake", "-d", str(ws_dir), "env", "printenv", "LEAN_PATH"],
        env=env,
        text=True,
    ).strip()
    exp_env = env.copy()
    exp_env["LEAN_PATH"] = lp

    part = out_ndjson.with_suffix(".ndjson.part")
    try:
        with open(part, "wb") as f:
            p = subprocess.Popen(
                [str(exporter), root_mod],
                env=exp_env,
                stdout=f,
                stderr=subprocess.PIPE,
            )
            max_bytes = int(max_mb * 1024 * 1024)
            while p.poll() is None:
                time.sleep(0.2)
                if part.exists() and part.stat().st_size > max_bytes:
                    p.kill()
                    p.wait()
                    part.unlink(missing_ok=True)
                    return False, 0.0, f"export exceeded {max_mb:.0f} MB cap"
            if p.returncode != 0:
                err = p.stderr.read().decode("utf-8", "replace").strip()
                part.unlink(missing_ok=True)
                return False, 0.0, f"lean4export failed: {err[:200]}"
        sz_mb = part.stat().st_size / (1024 * 1024)
        if sz_mb > max_mb:
            part.unlink(missing_ok=True)
            return False, 0.0, f"export size {sz_mb:.1f} MB > {max_mb:.0f} MB cap"
        part.replace(out_ndjson)
        return True, sz_mb, "ok"
    except Exception as e:
        part.unlink(missing_ok=True)
        return False, 0.0, str(e)


def run_checker(binary: Path, jobs: int, ndjson: Path) -> dict:
    cmd = [str(binary), "-j", str(jobs), str(ndjson)]
    t0 = time.perf_counter()
    p = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    _, status, ru = os.wait4(p.pid, 0)
    wall = time.perf_counter() - t0
    rc = os.waitstatus_to_exitcode(status)
    err = p.stderr.read().decode("utf-8", "replace").strip() if p.stderr else ""
    return {
        "rc": rc,
        "wall": round(wall, 4),
        "cpu": round(ru.ru_utime + ru.ru_stime, 4),
        "user": round(ru.ru_utime, 4),
        "sys": round(ru.ru_stime, 4),
        "rss_mb": round(ru.ru_maxrss / 1024.0, 1),
        "stderr": err[:200] if rc != 0 else "",
    }


def gmean(vals: list[float]) -> float:
    return math.exp(sum(math.log(max(v, 1e-9)) for v in vals) / len(vals))


def benchmark_snapshot(
    manifest: dict,
    snap_dir: Path,
    hyperlean: Path,
    slean: Path,
    jobs_list: list[int],
) -> None:
    items = manifest["samples"]
    print(
        f"\nBenchmarking snapshot ({len(items)} unseen openai/math modules, seed={manifest['seed']})",
        flush=True,
    )
    print(f"  hyperlean: {hyperlean}")
    print(f"  slean:     {slean}\n", flush=True)

    results: dict[str, dict] = {str(j): {} for j in jobs_list}
    for item in items:
        ndjson = snap_dir / item["ndjson"]
        mb = item["ndjson_mb"]
        name = item["id"]
        if mb <= 2048.0:
            try:
                with ndjson.open("rb") as fh:
                    while fh.read(4 << 20):
                        pass
            except OSError:
                pass
        for j in jobs_list:
            hl = run_checker(hyperlean, j, ndjson)
            sl = run_checker(slean, j, ndjson)
            results[str(j)][name] = {"hyperlean": hl, "slean": sl}
            wr = sl["wall"] / hl["wall"] if hl["wall"] > 0 else 0
            cr = sl["cpu"] / hl["cpu"] if hl["cpu"] > 0 else 0
            rr = sl["rss_mb"] / hl["rss_mb"] if hl["rss_mb"] > 0 else 0
            print(
                f"[{name:36s} {mb:5.0f}M -j {j}] "
                f"hl: rc={hl['rc']} wall={hl['wall']:6.2f}s cpu={hl['cpu']:6.2f}s rss={hl['rss_mb']:5.0f}M | "
                f"sl: rc={sl['rc']} wall={sl['wall']:6.2f}s cpu={sl['cpu']:6.2f}s rss={sl['rss_mb']:5.0f}M | "
                f"wall={wr:5.2f}x cpu={cr:5.2f}x rss={rr:5.2f}x",
                flush=True,
            )

    summary = {}
    print("\n" + "=" * 96)
    print(f"HELD-OUT PUBLIC SNAPSHOT SUMMARY (openai/math @ {manifest['commit'][:10]}, seed={manifest['seed']})")
    print("=" * 96)
    for j in jobs_list:
        rows = results[str(j)]
        ok_names = [
            k for k, v in rows.items() if v["hyperlean"]["rc"] == 0 and v["slean"]["rc"] == 0
        ]
        if not ok_names:
            print(f"\nMode -j {j}: 0/{len(rows)} passed both")
            continue
        hw = gmean([rows[k]["hyperlean"]["wall"] for k in ok_names])
        sw = gmean([rows[k]["slean"]["wall"] for k in ok_names])
        hc = gmean([rows[k]["hyperlean"]["cpu"] for k in ok_names])
        sc = gmean([rows[k]["slean"]["cpu"] for k in ok_names])
        hr = gmean([rows[k]["hyperlean"]["rss_mb"] for k in ok_names])
        sr = gmean([rows[k]["slean"]["rss_mb"] for k in ok_names])
        wwins = sum(1 for k in ok_names if rows[k]["hyperlean"]["wall"] <= rows[k]["slean"]["wall"])
        cwins = sum(1 for k in ok_names if rows[k]["hyperlean"]["cpu"] <= rows[k]["slean"]["cpu"])
        rwins = sum(
            1 for k in ok_names if rows[k]["hyperlean"]["rss_mb"] <= rows[k]["slean"]["rss_mb"]
        )
        summary[str(j)] = {
            "passed_both": len(ok_names),
            "total": len(rows),
            "wall_ratio": round(sw / hw, 4),
            "cpu_ratio": round(sc / hc, 4),
            "rss_ratio": round(sr / hr, 4),
            "hl_wall_gmean": round(hw, 3),
            "sl_wall_gmean": round(sw, 3),
            "hl_cpu_gmean": round(hc, 3),
            "sl_cpu_gmean": round(sc, 3),
            "hl_rss_gmean": round(hr, 1),
            "sl_rss_gmean": round(sr, 1),
        }
        print(f"\nMode -j {j} ({len(ok_names)}/{len(rows)} passed both):")
        print(f"  Wall Time : hyperlean={hw:6.2f}s  slean={sw:6.2f}s  geomean={sw/hw:.3f}x  (wins={wwins}/{len(ok_names)})")
        print(f"  CPU Time  : hyperlean={hc:6.2f}s  slean={sc:6.2f}s  geomean={sc/hc:.3f}x  (wins={cwins}/{len(ok_names)})")
        print(f"  Peak RSS  : hyperlean={hr:5.0f}M   slean={sr:5.0f}M   geomean={sr/hr:.3f}x  (wins={rwins}/{len(ok_names)})")

    manifest["benchmark"] = {
        "timestamp": datetime.now(timezone.utc).isoformat(),
        "hyperlean": str(hyperlean),
        "slean": str(slean),
        "summary": summary,
        "results": results,
    }
    (snap_dir / "snapshot.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Randomly sample unseen Lean 4 proofs from openai/math and benchmark vs slean."
    )
    ap.add_argument("--seed", default="20261217", help="Integer seed or 'random'.")
    ap.add_argument("--count", type=int, default=6, help="Number of distinct-domain modules to sample.")
    ap.add_argument("--max-mb", type=float, default=1400.0, help="Max NDJSON size per exported module.")
    ap.add_argument("--min-lines", type=int, default=40, help="Minimum Lean source lines.")
    ap.add_argument("--out-dir", type=Path, default=DEFAULT_OUT)
    ap.add_argument("--sparse-dir", type=Path, default=DEFAULT_SPARSE)
    ap.add_argument("--ws-dir", type=Path, default=DEFAULT_OAI_WS)
    ap.add_argument("--exporter", type=Path, default=DEFAULT_EXPORTER)
    ap.add_argument("--hyperlean", type=Path, default=DEFAULT_HYPERLEAN)
    ap.add_argument("--slean", type=Path, default=DEFAULT_SLEAN)
    ap.add_argument("--jobs", type=int, nargs="+", default=[1, 2])
    ap.add_argument("--bench-only", type=Path, help="Re-benchmark an existing snapshot directory.")
    ap.add_argument("--no-bench", action="store_true", help="Only build snapshot without running checkers.")
    args = ap.parse_args()

    if args.bench_only:
        snap_dir = args.bench_only
        manifest = json.loads((snap_dir / "snapshot.json").read_text(encoding="utf-8"))
        benchmark_snapshot(manifest, snap_dir, args.hyperlean, args.slean, args.jobs)
        return 0

    seed = random.SystemRandom().randint(1, 2**31 - 1) if args.seed == "random" else int(args.seed)
    rng = random.Random(seed)
    snap_dir = args.out_dir / f"openai-math-seed{seed}"
    snap_dir.mkdir(parents=True, exist_ok=True)

    sha = ensure_sparse_repo(args.sparse_dir)
    by_domain = list_oai_domains(args.sparse_dir)
    domains = sorted(by_domain.keys())
    rng.shuffle(domains)

    print(
        f"[poll] openai/math @ {sha[:10]} ({sum(len(v) for v in by_domain.values())} files across {len(domains)} domains), seed={seed}",
        flush=True,
    )

    tc_bin = DEFAULT_TOOLCHAIN_434 / "bin"
    samples = []
    used_domains: set[str] = set()

    # Round-robin across shuffled domains so every sample comes from a distinct math area if possible.
    domain_iters = []
    prefetch_batch = []
    for d in domains:
        files = list(by_domain[d])
        rng.shuffle(files)
        domain_iters.append((d, files))
        prefetch_batch.extend(files[-12:])

    print(f"[prefetch] fetching {len(prefetch_batch)} candidate files in one batch...", flush=True)
    git_prefetch_blobs(args.sparse_dir, prefetch_batch)

    # Try up to 12 probes per domain in two passes (pass 0: distinct domains, pass 1: any domain).
    for allow_repeat_domain in (False, True):
        if len(samples) >= args.count:
            break
        for d, files in domain_iters:
            if len(samples) >= args.count:
                break
            if not allow_repeat_domain and d in used_domains:
                continue
            checked_in_dom = 0
            while files and checked_in_dom < 12 and len(samples) < args.count:
                rel = files.pop()
                checked_in_dom += 1
                txt = git_read_blob(args.sparse_dir, rel)
                if not txt:
                    continue
                nlines = len(txt.splitlines())
                if nlines < args.min_lines or not has_real_proof(txt):
                    continue
                closure = resolve_oai_closure(args.sparse_dir, rel)
                if closure is None:
                    continue
                root_mod = rel[len("lean/") : -len(".lean")].replace("/", ".")
                slug = f"{d.lower()}-{Path(rel).stem.lower()}"
                # Deduplicate slug
                if any(s["id"] == slug for s in samples):
                    slug = f"{slug}-{len(samples)}"
                ndjson_name = f"{slug}.ndjson"
                ndjson_path = snap_dir / ndjson_name
                skip_path = snap_dir / f"{slug}.skip"
                if skip_path.exists():
                    continue
                if ndjson_path.exists():
                    sz_mb = ndjson_path.stat().st_size / (1024 * 1024)
                    print(f"[cached] {slug} ({sz_mb:.1f} MB) <- {root_mod}", flush=True)
                else:
                    print(
                        f"[build]  {slug} <- {root_mod} ({nlines}L, {len(closure)} local file(s))",
                        flush=True,
                    )
                    ok, sz_mb, msg = compile_and_export(
                        args.ws_dir,
                        args.exporter,
                        tc_bin,
                        root_mod,
                        closure,
                        ndjson_path,
                        args.max_mb,
                    )
                    if not ok:
                        skip_path.write_text(f"{root_mod}: {msg}\n", encoding="utf-8")
                        print(f"  [skip] {root_mod}: {msg}", flush=True)
                        continue
                    print(f"  [ok]   exported {ndjson_name} ({sz_mb:.1f} MB)", flush=True)
                samples.append(
                    {
                        "id": slug,
                        "domain": d,
                        "path": rel,
                        "module": root_mod,
                        "lines": nlines,
                        "local_closure_files": len(closure),
                        "imports": parse_imports(txt),
                        "ndjson": ndjson_name,
                        "ndjson_mb": round(sz_mb, 2),
                    }
                )
                used_domains.add(d)
                break

    manifest = {
        "schema_version": 1,
        "source": "https://github.com/openai/math",
        "commit": sha,
        "toolchain": "leanprover/lean4:v4.34.1",
        "seed": seed,
        "created_at": datetime.now(timezone.utc).isoformat(),
        "samples": samples,
    }
    (snap_dir / "snapshot.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"\n[snapshot] wrote {len(samples)} samples to {snap_dir / 'snapshot.json'}", flush=True)

    if not args.no_bench and samples:
        benchmark_snapshot(manifest, snap_dir, args.hyperlean, args.slean, args.jobs)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
