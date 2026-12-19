# hyperlean

A zero-dependency Lean 4 external kernel checker written from scratch in Rust for `lean4export` NDJSON (`3.2.0` — Lean `v4.38.0-rc1` kernel logic renovation — and `3.1.0` backward-compatible) exports, organized around a strict **two-layer architecture**:

- **Layer 1 — Cold Batch Core (`hyperlean::core`, inside TCB)**: Zero-overhead Arena batch CLI (`0` accept, `1` reject, `2` decline) with single-threaded (`-j 1`, default) and multi-threaded (`-j N`) NbE verification, full Lean `v4.38.0-rc1` kernel renovation (`lean4#14977` / export `3.2.0`: per-inductive feature flags `#16595`, `byteArrayVal` literals & `ByteArray.size`/`getAsNat!`/`data` + `String.toByteArray` `#16917`, strict Unicode/`natVal` validation `#16877`, complete universe level comparison `#15198`, extended eta rules `#15371`–`#15374`/`#16896`, proof-irrelevance before `whnf_core` `#15103`, and `Quot` in `Sort (max 1 u)` `#15023`) alongside 100% `3.1.0` compatibility.
- **Layer 2 — Persistent Incremental Layer (`hyperlean::inc`, outside TCB)**: Orchestration wrapper for progressive AI and interactive proof loops exposing `check_append` / `check_append_verdict`, `reload_diff` / `reload_diff_verdict`, `fork_snapshot`, `switch_snapshot`, and `drop_snapshot` over content-addressed `NameId`/`LevelId`/`ExprId`/`LitId` slabs and pure-Rust BLAKE3-256 early-cutoff hashing (`sig_hash`/`body_hash`).

## What Makes `hyperlean` Distinct

`hyperlean` is a **zero-external-dependency** Rust kernel checker designed to stay fast across single-thread instruction count, multi-thread wall time, peak memory, and interactive proof loops:

- **Two-Layer Architecture (Batch + Persistent Incremental Cache)**: Separates a zero-overhead Cold Batch Core (inside the TCB) from a Persistent Incremental Layer (`CheckAppend`, `ReloadDiff`, `ForkSnapshot`/`DropSnapshot`) using content-addressed slabs and pure-Rust BLAKE3 `sig_hash`/`body_hash` early cutoff (`27.5×` faster on 1-theorem proof edits; `9,935×–21,777×` on theorem appends).
- **Strong Single-Thread Performance & Bounded Memory**: Combines hash-consed NbE, static `sort_class` Prop-stratification, L3-matched zero-churn table recycling, zero-stack hot-path specialization, and `Init`-only PGO to reach **`÷25–÷35`** Arena instruction speedups (**`1.92s` / `11.533G Ir`** on `Init`, `3.57s` on `Std`, `0.93s` on `reachability`) within `~288 MB` Peak RSS on `Init`.
- **Deterministic Multi-Threading (`-j N`) + Windowed Parallel NDJSON Parsing**: Combines a **`64 MiB` windowed parallel NDJSON parser** (`-15% to -18.5%` Phase-1 wall time at `-j 2` with bounded RSS) with shared `Arc<SharedEnv>` + proof-carrying Forward Factoring + Reverse-Tail LPT scheduling, reaching **`81–86 MB/s`** on 2 vCPUs (`init -j 2 = 4.01s`, `std -j 2 = 7.07s`, `con-leche -j 2 = 7.79s`) while preserving exact file-order first-error verdicts.
- **Grounded in PL & Systems Literature**: Independently integrates compiled bytecode reduction with TCO (Grégoire & Leroy), hash-tagged consing (Filliâtre & Conchon), uncurried telescope fusion & decision-tree splitting (Maranget; Boespflug), canonical constructor mismatch rejection (Courant & Leroy), Union-Find E-graph congruence closure, static `Prop`-stratification, dependent regularity (Carneiro), and factoring/LPT scheduling (Hummel et al.; Graham).
- **Anti-Overfitting & 4-Gate Verification**: Guarded by deterministic `callgrind Ir`, **444/444 (100.0%)** live `v4.38.0-rc1` / `3.2.0` Lean Kernel Arena tests (`-j 1`, `-j 2`, `-j 4`, non-PGO & PGO under 8 MiB stack; 0 false accepts across 196 reject tests), **74/74 (100.0%, ALL 4 GATES GREEN)** on [`lean4-kernel-conformance`](https://github.com/seanyang0813/lean4-kernel-conformance), **90/90** upstream `lean-kernel-arena` (`master` / `3.2.0`) static `.ndjson` runs (`-j 1` & `-j 2`), **240/240** local Arena `3.1.0` tests (`-j 1` & `-j 2`), **50** unit/spec/renovation/differential/roadmap Rust tests, and held-out randomly sampled public [`openai/math`](https://github.com/openai/math) proofs (`scripts/sample-public-bench.py`), with `Init`-only PGO and documented negative ablations.

> See **[`OPTIMIZATIONS.md`](OPTIMIZATIONS.md)** for the full trick-by-trick catalog, ranked **Measured Impact Matrix**, profiling lessons, and negative ablations.

## Building, Testing & Running

```bash
# Standard release build (builds both `hyperlean` and `hyperlean-rpc`)
cargo build --release --locked

# Profile-guided optimization (PGO) build trained strictly on Lean 4.36.0 Init
# (downloads SHA-256 verified Init release asset if PGO_CORPUS is unset)
scripts/build-pgo.sh

# Or train against a local Init export:
PGO_CORPUS=/path/to/init.ndjson scripts/build-pgo.sh

# Run all 50 unit, spec-by-spec (tests/kernel_spec.rs), 3.2.0 renovation (tests/renovation_320.rs),
# differential fuzz, and roadmap feature tests
# Note: run cargo test BEFORE scripts/build-pgo.sh so it does not overwrite the PGO binary!
cargo test --release --locked

# Export all 58 good/ + bad/ (30 good + 28 bad) NDJSON 3.1.0 spec test cases for reuse by any Lean 4 checker
# (see tests/README.md for the full spec coverage matrix)
HYPERLEAN_DUMP_SPEC_DIR=/tmp/lean4-kernel-spec cargo test --test kernel_spec

# Single-threaded Cold Batch CLI (default; optimal for total instruction count & Arena scoring)
target/release/hyperlean path/to/export.ndjson

# Multi-threaded Cold Batch CLI (`-j N`, or `-j 0` to auto-detect CPU cores)
target/release/hyperlean -j 0 path/to/export.ndjson

# Anti-cheat axiom auditing, deterministic budgets, and structured JSON verdicts (zero overhead when omitted)
target/release/hyperlean --audit path/to/export.ndjson
target/release/hyperlean --audit-json --strict-axioms --json path/to/export.ndjson
target/release/hyperlean --max-steps 5000000 --timeout-ms 10000 --stack-mb 8 --json path/to/export.ndjson

# Stateful newline-delimited JSON-RPC daemon over stdin/stdout
# Methods: load_base, fork, switch, drop, check_append, reload_diff,
#          check_branches, audit_axioms, search_symbols, decl_info, status, shutdown
target/release/hyperlean-rpc -j 2

# Benchmark Phase-1 (NDJSON) vs Phase-2 (checking) wall time, throughput, and Peak RSS
python3 scripts/bench-phases.py --only init std con-leche --jobs 1 2

# Benchmark Persistent Incremental Layer (ReloadDiff & CheckAppend vs Cold Batch)
cargo run --release --example bench_inc -- path/to/export.ndjson 2
```

Exit codes follow the [Lean Kernel Arena](https://arena.lean-lang.org/) convention:
- `0`: accepted
- `1`: rejected (type error / soundness violation, or failed `--strict-axioms`)
- `2`: declined (unsupported feature, step/stack limit, or timeout)

## Benchmarks

### 1. Deterministic Instruction Counts (`-j 1` Callgrind `Ir`, `Init`-only PGO)

The Lean Kernel Arena ranks checkers by exact single-threaded instruction count (`Ir`) converted to virtual CPU time at `6.0 Ginstr/s`. All headline numbers below use **default CLI flags** (no environment overrides):

| Corpus (Size) | Default `hyperlean -j 1` (`1.55M` retention) | Arena Virtual Time (`Ir / 6.0G/s`) | Speedup vs Official Lean C++ Kernel | Peak RSS (`-j 1`) | High-Retention Ablation (`HYPERLEAN_RETENTION=30M`) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `init.ndjson` (`332M`) | **`11.533G` Ir** | **`1.92s`** | **`÷34.8`** (`66.9s` ref) | `288 MB` | `9.527G` Ir (`1.59s`, `÷42`) |
| `std.ndjson` (`557M`) | **`21.392G` Ir** | **`3.57s`** | **`÷31`** (`111.0s` ref) | `416 MB` | `16.804G` Ir (`2.80s`, `÷40`) |
| `reachability.ndjson` (`18M`) | **`5.554G` Ir** | **`0.93s`** | **`÷25.5`** (`23.6s` ref) | `431 MB` | `5.554G` Ir (`0.93s`, `÷25.5`) |

Soundness & spec verification: **444/444 (100.0%)** live `v4.38.0-rc1` / `3.2.0` Lean Kernel Arena tests across `-j 1`, `-j 2`, and `-j 4` (both non-PGO and PGO binaries under 8 MiB stack limits; 0 false accepts across 196 reject tests), **74/74 (100.0%, ALL 4 GATES GREEN)** on [`lean4-kernel-conformance`](https://github.com/seanyang0813/lean4-kernel-conformance) (0 false accepts, 0 false rejects, 0 declines, 0 crashes; 100/100 EMI & opt-toggle metamorphic checks; 74/74 multi-thread determinism; 10/10 4 MiB tight-stack torture), **90/90** upstream `lean-kernel-arena` (`master` / `3.2.0`) static `.ndjson` runs (`-j 1` & `-j 2`), **240/240** local Lean Kernel Arena `3.1.0` tests across `-j 1` and `-j 2`, plus **50** standalone Rust tests ([`tests/kernel_spec.rs`](tests/kernel_spec.rs), [`tests/renovation_320.rs`](tests/renovation_320.rs), [`tests/differential_inc.rs`](tests/differential_inc.rs), and [`tests/roadmap_features.rs`](tests/roadmap_features.rs)).

### 2. Multi-Domain Core & Held-Out `openai/math` Throughput (`Init`-only PGO, 2-vCPU Xeon)

To guard against overfitting, we profile Phase-1 (NDJSON parsing) and Phase-2 (type checking) separately across core libraries and unseen randomly sampled Mathlib proofs from [`openai/math`](https://github.com/openai/math) via [`scripts/bench-phases.py`](scripts/bench-phases.py) and [`scripts/sample-public-bench.py`](scripts/sample-public-bench.py):

| Corpus (Size) | Category | `-j 1` Wall | `-j 1` Peak RSS | `-j 2` Wall (Throughput) | `-j 2` P1 (Windowed Parallel) | `-j 2` Peak RSS |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `init` (`332M`) | stdlib | `7.32s` | `325 MB` | **`4.01s`** (`82.8 MB/s`) | `0.54s` (`13.5%`) | `329 MB` |
| `std` (`557M`) | stdlib | `13.45s` | `436 MB` | **`7.07s`** (`78.8 MB/s`) | `0.97s` (`13.7%`) | `464 MB` |
| `con-leche` (`669M`) | verified-systems | `18.00s` | `527 MB` | **`7.79s`** (`85.9 MB/s`) | `1.10s` (`14.1%`) | `538 MB` |
| `lake` (`434M`) | build-tool | `11.26s` | `335 MB` | **`5.31s`** (`81.8 MB/s`) | `0.83s` (`15.6%`) | `383 MB` |
| `lean-meta-grind` (`525M`) | tactic-engine | `14.06s` | `412 MB` | **`6.46s`** (`81.3 MB/s`) | `1.06s` (`16.3%`) | `461 MB` |
| `reachability` (`18M`) | decide-kernel | `3.84s` | `431 MB` | **`2.56s`** (`7.1 MB/s`) | `0.04s` (`1.7%`) | `479 MB` |
| `oai-algebra` (`737M`) | unseen `openai/math` | `20.38s` | `506 MB` | **`9.19s`** (`80.2 MB/s`) | `1.54s` (`16.7%`) | `544 MB` |
| `oai-tactic` (`748M`) | unseen `openai/math` | `20.21s` | `516 MB` | **`9.24s`** (`80.9 MB/s`) | `1.50s` (`16.2%`) | `562 MB` |

### 3. Persistent Incremental Layer (`examples/bench_inc.rs`, `-j 2`, non-PGO release)

| Workload | Cold Batch | `ReloadDiff` (1-thm proof edit, early cutoff) | `CheckAppend` (+1 theorem, hot cache) |
| --- | ---: | ---: | ---: |
| **`init.ndjson`** (58,547 decls) | `5062.8 ms` | `3516.9 ms` (`1.4×`, `1` checked / `58,547` skipped) | **`0.232 ms` (`21,777×`)** |
| **`reachability.ndjson`** (4,413 decls) | `4403.1 ms` | **`160.1 ms` (`27.5×`, `1` checked / `4,413` skipped)** | **`0.443 ms` (`9,935×`)** |

See [`benchmarks/README.md`](benchmarks/README.md), [`benchmarks/workloads.json`](benchmarks/workloads.json), and [`OPTIMIZATIONS.md`](OPTIMIZATIONS.md) for full reproduction instructions, our 21-workload catalog, and our random public-proof polling workflow.

## Architecture Overview

`hyperlean` is written from scratch in Rust with zero external crates:

- **Cold Batch Core (`src/lib.rs`, `src/main.rs`, `src/sys.rs`)**: Thin CLI over `hyperlean::core` + `ThpAlloc` with zero incremental overhead by default, plus optional `--audit`/`--audit-json`/`--strict-axioms`, `--max-steps`/`--timeout-ms`/`--stack-mb`, and `--json` flags.
- **Persistent Incremental Layer & RPC Daemon (`src/inc/{hash,deps,snapshot,audit,index,rpc,mod}.rs`, `src/bin/hyperlean-rpc.rs`)**: Zero-dependency BLAKE3-256 (verified against official `BLAKE3-team/BLAKE3` test vectors), content-addressed `ExprInterner` / `LitPool` / `NamePool` / `LevelStore` canonical slab hashing, topological `sig_hash`/`body_hash` early cutoff, transitive axiom propagation, anti-cheat axiom auditing with BFS shortest witness chains (`audit.rs`), deterministic symbol search & reverse-dependency lookup (`index.rs`), `ForkSnapshot` / `DropSnapshot` handles, parallel candidate-branch verification (`check_branches_parallel`), and the stateful `hyperlean-rpc` stdin/stdout JSON-RPC server.
- **Two-phase L3-resident checking & zero-churn bounded recycling (`src/decl.rs`, `src/tables.rs`, `src/value.rs`)**: `defer_decls` separates Phase-1 AST parsing (`free_phase1_maps()` + `munmap`) from Phase-2 verification, matching `-j 1` (`1.55M` retention) and `-j N` (`900k` retention) strictly below table grow thresholds (`4–32 MiB` Phase-2 `ThpAlloc`, drop-before-allocate `recycle_capped`/`Store::clear_and_cap`) with O(1) `is_certifiable_def_name`-guarded Phase-1 `with_scratch` certification.
- **`#[repr(C)]` hot-field layout, zero-stack `mk_app1`/`mk_app2`, & canonical binders (`src/env.rs`, `src/value.rs`, `src/eval.rs`, `src/conv.rs`)**: Packs hot `Kernel` scalars into the first two cache lines (`disp8` addressing) while boxing cold subsystems (`scratch_store`, `scratch_tables`, `alpha`, `derive`, `dep_windows`); separates 16-byte `ValRec` from 16-byte `ValMemo`; specializes 1-/2-arg apps in registers with closed-env `is_open()` scan elimination and short-spine `eq_val_slices`; interns locals by `(type_id, let_val_opt_id, same_key_local_depth)` with a `dom & 255` L1 history cache; and expires negative `is_def_eq` entries in O(1) via `decl_epoch`.
- **Compact 16-byte `Node` with packed `support_sat: u8` (`src/ast.rs`, `src/env.rs`)**: Packs `uses: u8` and `support_sat: u8` into `Node` (spilling only rare `support >= 255` nodes to a sparse `deep_supports` map), eliminating a 4-byte-per-node `fact_supports` vector.
- **O(1) constant `head_class`, static `sort_class` Prop-stratification, walk-first `unfold_plain`, & E-graph conversion (`src/env.rs`, `src/reduce.rs`, `src/infer.rs`, `src/conv.rs`)**: Classifies constants into 1-byte `head_class` (`HC_*`) and `sort_class` (`SC_* | arity`) tables for O(1) WHNF dispatch, `is_prop`, and `definitely_non_proof`; peels lambda telescopes in `unfold_plain` before touching `tables.envs`; preserves WHNF alias memoization across iterative `reduce_nat_binop`/`proj_core`; uses Union-Find E-classes with zero-fuel `args_uf_congruent` & multi-arg `cached_whnf_congruent`, O(1) canonical non-`Prop` constructor mismatch rejection (Courant & Leroy POPL 2026 §2), right-to-left `same_spine`, left-to-right dependent regularity in `args_eq` (Carneiro TYPES 2025), and bidirectional `Annot`-peeling + monomorphic `Const` domain reuse in `check_lambda`.
- **Compiled `<=16B` DAG-bytecode hot-rule derivation & adaptive `AlphaCache` (`src/derive.rs`, `src/alpha.rs`)**: Flat post-order DAG bytecode (`<=16B TemplateOp` with `MaybeUninit` register arrays and `self_head` TCO loop in `fire_rule`, Grégoire & Leroy ICFP 2002), decision-tree splitting through nested `App(Proj)` blockers (Maranget 2008; Boespflug PADL 2010), and a SipHash-free flat `AlphaCache` with an automatic low-hit-rate circuit breaker.
- **Stored-hash compact hash tables & 8B `NamePool` (`src/tables.rs`, `src/name.rs`, `src/eval.rs`)**: 8-byte hash-tagged `SpineSlot` tables (Filliâtre & Conchon, ML Workshop 2006 §2.1) for zero-rehash growth in `SpineTable`, `NamePool`, and `AlphaCache`, 4× small-table growth below `1 << 20`, single-probe `Memo64::get_or_slot`/`put_at`, and single-probe `enter_or_mark_cold_pi` in `src/infer.rs`.
- **BigNat slab arena, power-of-2 bitops & outlined `u64` folding (`src/bignat.rs`, `src/eval.rs`, `src/reduce.rs`)**: Slab storage with O(1) limb-sampled hashing, power-of-2 `BigNat` `div`/`mod`, fused `Nat.land`/`Nat.mod` extraction over `Nat.shiftRight`, and `#[inline(never)] try_fold_u64_nat_op` keeping WHNF hot code compact.
- **Register-hoisted SWAR & `64 MiB` windowed parallel NDJSON reader (`src/reader.rs`, `src/main.rs`)**: Single-pass Lemire SWAR pointer loop with register-hoisted `fast_app_run` handling `app` + `lam` + `forallE` (~95% of all NDJSON lines) for `-j 1`, and a **`64 MiB` windowed parallel NDJSON parser** (`try_parse_parallel_ndjson`) for `-j N` (`>= 16 MiB` files) that parallelizes line parsing per window and immediately evicts each `64 MiB` slice via `MADV_DONTNEED` to cap Peak RSS.
- **Parallel verification (`-j N`, `src/decl.rs`, `src/level.rs`)**: Read-only `Arc<SharedEnv>`, shared `LevelStore::clone_for_worker()`, strict topological visibility (`d.seq < cur_seq`), proof-carrying `has_forward_const` Forward Factoring + Reverse-Tail LPT (Graham 1969; Hummel, Schonberg & Flynn CACM 1992), deterministic file-order first-error reporting (`earliest_reject_seq`), and Phase-2 `4–32 MiB` `ThpAlloc` hints.

## Roadmap & Ecosystem Feature Checklist

Beyond raw batch speed, scaling AI proof search and interactive Lean 4 verification requires a shared stack of reliability, latency, and grounding primitives across the Lean 4 tooling ecosystem. Below is the ranked priority checklist we use to guide `hyperlean`'s Persistent Incremental Layer (outside the Cold Batch TCB) and that we advocate adopting more widely across Lean 4 checkers, verifiers, and proof servers:

| Rank | Feature | Category | Why It Sits Here | Status in `hyperlean` / Ecosystem |
| ---: | --- | --- | --- | --- |
| **1** | **Kernel Soundness & Anti-Cheat Auditing** | Gate | Without airtight checking, agents reward-hack proofs. | - [x] Zero-overhead TCB batch core, **444/444 (100%)** live `v4.38.0-rc1` / `3.2.0` Arena + **74/74 (100%)** 4-Gate [`lean4-kernel-conformance`](https://github.com/seanyang0813/lean4-kernel-conformance) + **240/240** `3.1.0` Arena + 58 spec vectors + PGO tight-stack CI<br>- [x] CLI & API anti-cheat axiom audit (`--audit`, `--audit-json`, `--strict-axioms`, `src/inc/audit.rs`) classifying `Standard`/`Cheat`/`Custom` axioms with BFS shortest witness chains (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`)<br>- [ ] Leap-style Charon/Aeneas formal refinement roadmap |
| **2** | **Multi-Tier Caching & Proof-State Snapshotting** | Latency | 10×–50× speedup; eliminates dominant Mathlib startup cost. | - [x] Content-addressed slabs, `CheckAppend`, `ReloadDiff` BLAKE3 early cutoff, `ForkSnapshot` / `DropSnapshot` in `hyperlean::inc`<br>- [ ] Cross-process warm snapshot sharing & Mathlib-scale base-snapshot preloading |
| **3** | **Structured Goal Feedback & InfoTree Access** | Sample Efficiency | Turns blind trial-and-error into guided search/repair. | - [ ] Elaborator/tactic-layer integration (rich JSON goal states, hypothesis diffs, InfoTree spans alongside kernel diagnostics) |
| **4** | **Deterministic Budgets, Timeouts & Sandboxing** | Stability | Stops one runaway tactic or OOM from killing the worker pool. | - [x] Iterative O(1)-C-stack `Nat`/proj/`let`/unary-chain evaluators, exact thread stack headroom guard (`Verdict::decline`), bounded retention caps<br>- [x] Explicit `--max-steps`, `--timeout-ms`, `--stack-mb` budget flags + `--json` structured verdict diagnostics (`src/main.rs`, `src/env.rs`) |
| **5** | **Concurrency (Worker Pools + Task Parallelism)** | Throughput | Scales search—after caching and isolation are solved. | - [x] Deterministic `-j N` parallel checking (`Arc<SharedEnv>`, Forward Factoring + Reverse-Tail LPT, `64 MiB` windowed parallel NDJSON parser)<br>- [x] Parallel candidate-branch verification (`IncrementalSession::check_branches_parallel` & RPC `check_branches`) |
| **6** | **Machine-to-Machine Stateful REPL / RPC** | Architecture | Human-centric LSP adds friction for non-linear tree search. | - [x] Zero-dependency newline-delimited JSON-RPC daemon (`hyperlean-rpc` / `src/inc/rpc.rs`) supporting `load_base`, `fork`, `switch`, `drop`, `check_append`, `reload_diff`, `check_branches`, `audit_axioms`, `search_symbols`, `decl_info`, `status`, `shutdown` |
| **7** | **Memory Sharing & Leak Control** | Cost / Density | 2–4 GB per Mathlib Environment bottlenecks cores by RAM. | - [x] Read-only `Arc<SharedEnv>`, zero-churn `recycle_capped` / `Store::clear_and_cap`, `64 MiB` windowed `MADV_DONTNEED` streaming `mmap` eviction<br>- [ ] Cross-process read-only mmap'd base environment slabs for dense multi-agent worker nodes |
| **8** | **Fast Built-in Automation & Decision Procedures** | Proof Depth | Offloads mechanical algebra/SMT steps from LLM tokens. | - [ ] Ecosystem/elaborator-side certified tactics (`grind`, `omega`, `bv_decide`, `ring`) paired with fast kernel replay verification |
| **9** | **Fast Premise Retrieval & Symbol Indexing** | Grounding | Prevents hallucinated names across 300k+ Mathlib declarations. | - [x] Deterministic symbol search (`search_symbols`: ranked exact/prefix/segment/substring + kind & `clean_only` filters) and full `decl_info` (hashes, direct/reverse deps, transitive axioms, `cheat_clean`) in `src/inc/index.rs` & `hyperlean-rpc` |
| **10** | **Toolchain & Artifact Reproducibility** | Reliability | Prevents silent proof breakage across rapid Lean 4 releases. | - [x] Pinned `lean4export 3.2.0` + `3.1.0` schema validation, SHA-256 verified PGO corpus, locked `Cargo.lock` builds<br>- [ ] Export manifest + Lean toolchain version pinning & multi-version Lean 4 conformance matrix |

## Inspirations, Papers & Acknowledgments

`hyperlean` was developed with AI assistance after studying the official Lean 4 kernel, open-source checkers in the Lean Kernel Arena, and peer-reviewed literature on dependent type checking, hash-consing, and parallel loop scheduling. Every line of `hyperlean` is an independent Rust implementation; see [`ACKNOWLEDGMENTS.md`](ACKNOWLEDGMENTS.md) for full module-by-module attribution and ablation notes.

### Academic Literature
- **Ronald L. Graham** (SIAM J. Appl. Math. 1969) & **Susan Flynn Hummel, Edith Schonberg & Lawrence E. Flynn** (CACM 1992) — Stage B Forward Factoring (`0..bulk_end`) + proof-carrying (`has_forward_const`) Stage A Reverse-Tail LPT (`total-1..bulk_end`) without cache flushes (`src/decl.rs`).
- **Benjamin Grégoire & Xavier Leroy** (ICFP 2002), *"A Compiled Implementation of Strong Reduction"*, pp. 235–246 — flat `<=16B` bytecode compilation (`TemplateOp`) and tail-call optimization for derived-rule templates (`src/derive.rs`).
- **Jean-Christophe Filliâtre & Sylvain Conchon** (ML Workshop 2006), *"Type-Safe Modular Hash-Consing"*, §2.1 — stored mixed hashes in `SpineSlot.tag` for zero-rehash growth (`src/tables.rs`, `src/eval.rs`, `src/alpha.rs`).
- **Luc Maranget** (ML Workshop 2008) & **Mathieu Boespflug** (PADL 2010), §3.1–3.2 — uncurried `Pi`-telescope fusion (`src/infer.rs`) and decision-tree splitting through nested `App(Proj)` blockers (`src/derive.rs`).
- **Nathanaël Courant & Xavier Leroy** (POPL 2026), *"A Lazy, Concurrent Convertibility Checker"*, arXiv:2510.18418v2, §2 — O(1) canonical constructor-mismatch rejection and right-to-left syntactic comparison (`src/conv.rs`).
- **Mario Carneiro** (TYPES 2025), *"Lean4Lean: Verifying a Typechecker for Lean, in Lean"*, arXiv:2403.14064 — dependent typing regularity invariant guiding left-to-right `args_eq` (`src/conv.rs`).

### Open-Source Projects & Articles
- **[Lean 4](https://github.com/leanprover/lean4) & [Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena)** (Lean FRO, Apache-2.0)
- **[Lean.jl](https://github.com/tani/Lean.jl)** & **[Alien (ILEAN)](https://github.com/tani/alien)** (tani)
- **[nano-lean](https://github.com/sdiehl/nano-lean)** (Stephen Diehl, MIT)
- **[Gruszka](https://github.com/jasisz/gruszka) & [Pestka](https://github.com/jasisz/pestka)** (jasisz, MIT / Apache-2.0)
- **[slean](https://github.com/vjeux/slean)** & **[lean-bench](https://github.com/vjeux/lean-bench)** (vjeux, Apache-2.0)
- **Daniel Lemire** ([*"SWAR explained: parsing eight digits"*](https://lemire.me/blog/2022/01/21/swar-explained-parsing-eight-digits/))
