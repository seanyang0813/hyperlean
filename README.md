# hyperlean

A zero-dependency Lean 4 external kernel checker written from scratch in Rust for `lean4export` NDJSON (`3.1.0`) exports, organized around a strict **two-layer architecture**:

- **Layer 1 — Cold Batch Core (`hyperlean::core`, inside TCB)**: Zero-overhead Arena batch CLI (`0` accept, `1` reject, `2` decline) with single-threaded (`-j 1`, default) and multi-threaded (`-j N`) NbE verification, linear backward-only ref order enforcement, kernel-derived inductive recursors/iota rules matching exported recursors, and `Init.Prelude` structural checks before enabling `Nat`/`String` literal shortcuts.
- **Layer 2 — Persistent Incremental Layer (`hyperlean::inc`, outside TCB)**: Orchestration wrapper for progressive AI and interactive proof loops exposing `check_append` / `check_append_verdict`, `reload_diff` / `reload_diff_verdict`, `fork_snapshot`, `switch_snapshot`, and `drop_snapshot` over content-addressed `NameId`/`LevelId`/`ExprId`/`LitId` slabs and pure-Rust BLAKE3-256 early-cutoff hashing (`sig_hash`/`body_hash`).

## What Makes `hyperlean` Distinct

`hyperlean` is a **zero-external-dependency** Rust kernel checker designed to stay fast across single-thread instruction count, multi-thread wall time, peak memory, and interactive proof loops:

- **Two-Layer Architecture (Batch + Persistent Incremental Cache)**: Separates a zero-overhead Cold Batch Core (inside the TCB) from a Persistent Incremental Layer (`CheckAppend`, `ReloadDiff`, `ForkSnapshot`/`DropSnapshot`) using content-addressed slabs and pure-Rust BLAKE3 `sig_hash`/`body_hash` early cutoff (`27.5×` faster on 1-theorem proof edits; `9,935×–21,777×` on theorem appends).
- **Strong Single-Thread Performance & Bounded Memory**: Combines hash-consed NbE, L3-matched zero-churn table recycling, zero-stack hot-path specialization, and `Init`-only PGO to reach **`÷26–÷33`** Arena instruction speedups (`2.02s` on `Init`, `3.57s` on `Std`, `0.90s` on `reachability`) within `~426 MB` geomean Peak RSS.
- **Deterministic Multi-Threading (`-j N`)**: Shares the immutable AST and universe levels across workers using proof-carrying Forward Factoring + Reverse-Tail LPT scheduling, scaling **`1.58×` on 2 vCPUs** at `+10%` RSS while preserving exact file-order first-error verdicts.
- **Grounded in PL & Systems Literature**: Independently integrates compiled bytecode reduction with TCO (Grégoire & Leroy), hash-tagged consing (Filliâtre & Conchon), uncurried telescope fusion & decision-tree splitting (Maranget; Boespflug), canonical constructor mismatch rejection (Courant & Leroy), dependent regularity (Carneiro), and factoring/LPT scheduling (Hummel et al.; Graham).
- **Anti-Overfitting Validation**: Guarded by deterministic `callgrind Ir`, 239/239 Arena soundness tests across thread counts, 20 standard corpora, and held-out randomly sampled public [`openai/math`](https://github.com/openai/math) proofs (`scripts/sample-public-bench.py`), with `Init`-only PGO and documented negative ablations.

> See **[`OPTIMIZATIONS.md`](OPTIMIZATIONS.md)** for the full trick-by-trick catalog, ranked **Measured Impact Matrix**, profiling lessons, and negative ablations.

## Building, Testing & Running

```bash
# Standard release build
cargo build --release

# Profile-guided optimization (PGO) build trained strictly on Lean 4.36.0 Init
# (downloads SHA-256 verified Init release asset if PGO_CORPUS is unset)
scripts/build-pgo.sh

# Or train against a local Init export:
PGO_CORPUS=/path/to/init.ndjson scripts/build-pgo.sh

# Run all 38 unit, spec-by-spec (tests/kernel_spec.rs), and differential fuzz tests
# Note: run cargo test BEFORE scripts/build-pgo.sh so it does not overwrite the PGO binary!
cargo test --release

# Export all 58 good/ + bad/ (30 good + 28 bad) NDJSON 3.1.0 spec test cases for reuse by any Lean 4 checker
# (see tests/README.md for the full spec coverage matrix)
HYPERLEAN_DUMP_SPEC_DIR=/tmp/lean4-kernel-spec cargo test --test kernel_spec

# Single-threaded Cold Batch CLI (default; optimal for total instruction count & Arena scoring)
target/release/hyperlean path/to/export.ndjson

# Multi-threaded Cold Batch CLI (`-j N`, or `-j 0` to auto-detect CPU cores)
target/release/hyperlean -j 0 path/to/export.ndjson

# Benchmark Persistent Incremental Layer (ReloadDiff & CheckAppend vs Cold Batch)
cargo run --release --example bench_inc -- path/to/export.ndjson 2
```

Exit codes follow the [Lean Kernel Arena](https://arena.lean-lang.org/) convention:
- `0`: accepted
- `1`: rejected (type error / soundness violation)
- `2`: declined (unsupported feature or resource limit)

## Benchmarks

### 1. Deterministic Instruction Counts (`-j 1` Callgrind `Ir`, `Init`-only PGO)

The Lean Kernel Arena ranks checkers by exact single-threaded instruction count (`Ir`) converted to virtual CPU time at `6.0 Ginstr/s`. All headline numbers below use **default CLI flags** (no environment overrides):

| Corpus (Size) | Default `hyperlean -j 1` (`1.55M` retention) | Arena Virtual Time (`Ir / 6.0G/s`) | Speedup vs Official Lean C++ Kernel | Peak RSS (`-j 1`) | High-Retention Ablation (`HYPERLEAN_RETENTION=30M`) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `init.ndjson` (`332M`) | **`11.994G` Ir** | **`2.00s`** | **`÷33.5`** (`66.9s` ref) | `322 MB` | `9.527G` Ir (`1.59s`, `÷42`) |
| `std.ndjson` (`557M`) | **`21.392G` Ir** | **`3.57s`** | **`÷31`** (`111.0s` ref) | `415 MB` | `16.804G` Ir (`2.80s`, `÷40`) |
| `reachability.ndjson` (`18M`) | **`5.395G` Ir** | **`0.90s`** | **`÷26`** (`23.6s` ref) | `415 MB` | `5.395G` Ir (`0.90s`, `÷26`) |

Soundness & spec verification: **239/239** downloadable Lean Kernel Arena tests pass across `-j 1`, `-j 2`, and `-j 4` (verified on both non-PGO and PGO binaries under tight stack limits), plus **38** standalone unit, spec-by-spec ([`tests/kernel_spec.rs`](tests/kernel_spec.rs), exporting **58** reusable NDJSON 3.1.0 vectors), and randomized differential fuzz ([`tests/differential_inc.rs`](tests/differential_inc.rs)) tests (`ReloadDiff(base, E) == CheckCold(E)`).

### 2. Multi-Domain 25-Corpus Suite (20 Standard + 5 Held-Out `openai/math` Proofs)

To guard against overfitting, we evaluate across **25 real-world Lean 4 corpora** (`Init`-only PGO, 2-vCPU Intel Xeon Linux VM, warm OS page cache; large `.ndjson` files are never committed):
- **20 standard corpora**: `Init`/`Std`/`Lake`, `Lean.Compiler`, `Lean.Meta.Tactic.Grind`, all 8 `vjeux/lean-bench` suites (`big-proof`, `bv-lrat`, `bv-sat`, `grind`, `kernel-reduce`, `recursion-match`, `simp`, `structures`), `reachability`, `con-leche`, and 5 custom kernel stress suites in [`benchmarks/suite/`](benchmarks/suite/).
- **5 held-out unseen Mathlib proofs (`seed=20261217`, `4.7 GB` total)** sampled randomly across 5 mathematical domains from [`openai/math`](https://github.com/openai/math) via [`scripts/sample-public-bench.py`](scripts/sample-public-bench.py).

| Corpus Slice (All `RC=0`) | `-j 1` Wall Geomean | `-j 1` Peak RSS | `-j 2` Wall Geomean | `-j 2` Peak RSS | `-j 2` Scaling (`-j 1 / -j 2`) |
| --- | ---: | ---: | ---: | ---: | ---: |
| **All 25 corpora** (20 std + 5 unseen `openai/math`) | **`12.65s`** | **`426 MB`** | **`8.01s`** (`57.5 MB/s`) | **`467 MB`** | **`1.58×`** |
| **Standard 20 corpora** | **`10.73s`** | **`388 MB`** | **`6.89s`** | **`427 MB`** | **`1.56×`** |
| **Unseen 5 `openai/math` proofs** (`seed=20261217`) | **`24.41s`** | **`621 MB`** | **`14.71s`** | **`664 MB`** | **`1.66×`** |

#### Representative Individual Corpora (`Init`-only PGO, 2-vCPU Xeon)

| Corpus (Size) | Category | `-j 1` Wall | `-j 1` Peak RSS | `-j 2` Wall | `-j 2` Peak RSS |
| --- | --- | ---: | ---: | ---: | ---: |
| `init` (`332M`) | stdlib | `8.12s` | `322 MB` | `5.05s` | `327 MB` |
| `std` (`557M`) | stdlib | `14.22s` | `415 MB` | `8.50s` | `449 MB` |
| `reachability` (`18M`) | decide-kernel | `3.48s` | `415 MB` | `3.04s` | `476 MB` |
| `con-leche` (`669M`) | verified-systems | `16.04s` | `525 MB` | `9.29s` | `562 MB` |
| `bv-lrat` (`559M`) | sat-bv | `13.69s` | `467 MB` | `8.36s` | `457 MB` |
| `big-proof` (`1556M`) | kernel-stress | `37.68s` | `970 MB` | `25.15s` | `1054 MB` |
| `algebra-dimensionbound` (`737M`) | unseen `openai/math` | `18.36s` | `502 MB` | `11.29s` | `537 MB` |
| `computability-regulararcgraph` (`845M`) | unseen `openai/math` | `24.47s` | `593 MB` | `13.02s` | `625 MB` |
| `geometrictopology-boundary` (`1067M`) | unseen `openai/math` | `26.55s` | `686 MB` | `17.39s` | `729 MB` |
| `lietheory-algebra` (`1385M`) | unseen `openai/math` | `39.38s` | `882 MB` | `24.58s` | `958 MB` |
| `tactic-wiremodel` (`748M`) | unseen `openai/math` | `18.46s` | `512 MB` | `10.97s` | `551 MB` |

### 3. Persistent Incremental Layer (`examples/bench_inc.rs`, `-j 2`, non-PGO release)

| Workload | Cold Batch | `ReloadDiff` (1-thm proof edit, early cutoff) | `CheckAppend` (+1 theorem, hot cache) |
| --- | ---: | ---: | ---: |
| **`init.ndjson`** (58,547 decls) | `5062.8 ms` | `3516.9 ms` (`1.4×`, `1` checked / `58,547` skipped) | **`0.232 ms` (`21,777×`)** |
| **`reachability.ndjson`** (4,413 decls) | `4403.1 ms` | **`160.1 ms` (`27.5×`, `1` checked / `4,413` skipped)** | **`0.443 ms` (`9,935×`)** |

See [`benchmarks/README.md`](benchmarks/README.md), [`benchmarks/workloads.json`](benchmarks/workloads.json), and [`OPTIMIZATIONS.md`](OPTIMIZATIONS.md) for full reproduction instructions, our 21-workload catalog, and our random public-proof polling workflow.

## Architecture Overview

`hyperlean` is written from scratch in Rust with zero external crates:

- **Cold Batch Core (`src/lib.rs`, `src/main.rs`, `src/sys.rs`)**: Thin CLI over `hyperlean::core` + `ThpAlloc` with zero incremental overhead.
- **Persistent Incremental Layer (`src/inc/hash.rs`, `src/inc/deps.rs`, `src/inc/snapshot.rs`, `src/inc/mod.rs`)**: Zero-dependency BLAKE3-256 (verified against official `BLAKE3-team/BLAKE3` test vectors), content-addressed `ExprInterner` / `LitPool` / `NamePool` / `LevelStore` canonical slab hashing (with sorted associative `Max` level canonicalization), topological `sig_hash`/`body_hash` early cutoff, transitive axiom propagation, `VerifiedEnvDelta` capture/replay, and isolated `ForkSnapshot` / `DropSnapshot` handles.
- **Two-phase L3-resident checking & zero-churn bounded recycling (`src/decl.rs`, `src/tables.rs`, `src/value.rs`)**: `defer_decls` separates Phase-1 AST parsing (`free_phase1_maps()` + `munmap`) from Phase-2 verification, matching `-j 1` (`1.55M` retention) and `-j N` (`900k` retention) strictly below table grow thresholds (`4–32 MiB` Phase-2 `ThpAlloc`, drop-before-allocate `recycle_capped`/`Store::clear_and_cap`) with O(1) `is_certifiable_def_name`-guarded Phase-1 `with_scratch` certification.
- **`#[repr(C)]` hot-field layout, zero-stack `mk_app1`/`mk_app2`, & canonical binders (`src/env.rs`, `src/value.rs`, `src/eval.rs`, `src/conv.rs`)**: Packs hot `Kernel` scalars into the first two cache lines (`disp8` addressing) while boxing cold subsystems (`scratch_store`, `scratch_tables`, `alpha`, `derive`, `dep_windows`); separates 16-byte `ValRec` from 16-byte `ValMemo`; specializes 1-/2-arg apps in registers with closed-env `is_open()` scan elimination and short-spine `eq_val_slices`; interns locals by `(type_id, let_val_opt_id, same_key_local_depth)` with a `dom & 255` L1 history cache; and expires negative `is_def_eq` entries in O(1) via `decl_epoch`.
- **Compact 16-byte `Node` with packed `support_sat: u8` (`src/ast.rs`, `src/env.rs`)**: Packs `uses: u8` and `support_sat: u8` into `Node` (spilling only rare `support >= 255` nodes to a sparse `deep_supports` map), eliminating a 4-byte-per-node `fact_supports` vector.
- **O(1) constant `head_class`, walk-first `unfold_plain`, & fast conversion (`src/env.rs`, `src/reduce.rs`, `src/infer.rs`, `src/conv.rs`)**: Classifies constants into a 1-byte table (`HC_INERT`, `HC_DEF`, `HC_REC`, `HC_NAT_ZERO`, `HC_NAT_SUCC`, `HC_NAT_OP`); peels lambda telescopes in `unfold_plain` before touching `tables.envs` (O(1) `Bound`, zero-push closed, exact `fact_mask` trimming); eliminates unfolding dispatch overhead with `unfold_step_resolved<ALLOW_REC_JUMP>`; adds zero-`expr_stack` 1-step `infer_spine` + `Bound` codomain bypass + single-load `expect_pi_rec`; accelerates iota rules with recursive/mutual `direct_rec_fields`; uses O(N) skip-checkpointed `reduce_succ`, uncurried `Pi`-telescope fusion (`proj_type`, `value_type_miss`), O(1) canonical non-`Prop` constructor mismatch rejection (Courant & Leroy POPL 2026 §2), right-to-left `same_spine`, and left-to-right dependent regularity in `args_eq` (Carneiro TYPES 2025).
- **Compiled `<=16B` DAG-bytecode hot-rule derivation & adaptive `AlphaCache` (`src/derive.rs`, `src/alpha.rs`)**: Flat post-order DAG bytecode (`<=16B TemplateOp` with `u8` registers and `self_head` TCO loop in `fire_rule`, Grégoire & Leroy ICFP 2002), decision-tree splitting through nested `App(Proj)` blockers (Maranget 2008; Boespflug PADL 2010), and a SipHash-free flat `AlphaCache` with an automatic low-hit-rate circuit breaker.
- **Stored-hash compact hash tables (`src/tables.rs`, `src/eval.rs`)**: 8-byte hash-tagged `SpineTable` (Filliâtre & Conchon, ML Workshop 2006 §2.1) for zero-rehash growth, 4× small-table growth below `1 << 20`, single-probe `Memo64::get_or_slot`/`put_at`, and single-probe `enter_or_mark_cold_pi` in `src/infer.rs`.
- **BigNat slab arena, power-of-2 bitops & outlined `u64` folding (`src/bignat.rs`, `src/eval.rs`, `src/reduce.rs`)**: Slab storage with O(1) limb-sampled hashing, power-of-2 `BigNat` `div`/`mod`, fused `Nat.land`/`Nat.mod` extraction over `Nat.shiftRight`, and `#[inline(never)] try_fold_u64_nat_op` keeping WHNF hot code compact.
- **Register-hoisted SWAR NDJSON reader (`src/reader.rs`, `src/main.rs`)**: Single-pass Lemire SWAR pointer loop with register-hoisted dense sequential `fast_app_run`, `nus == 0` constant paths, inline `natVal`/`strVal`/`mdata` handling, outlined cold sparse/error/deep-support paths, `DenseIdMap` sequential fast paths, and periodic 32 MiB `MADV_DONTNEED` `mmap` eviction.
- **Parallel verification (`-j N`, `src/decl.rs`, `src/level.rs`)**: Read-only `Arc<SharedEnv>`, shared `LevelStore::clone_for_worker()`, strict topological visibility (`d.seq < cur_seq`), proof-carrying `has_forward_const` Forward Factoring + Reverse-Tail LPT (Graham 1969; Hummel, Schonberg & Flynn CACM 1992), deterministic file-order first-error reporting (`earliest_reject_seq`), and Phase-2 `4–32 MiB` `ThpAlloc` hints.

## Roadmap & Ecosystem Feature Checklist

Beyond raw batch speed, scaling AI proof search and interactive Lean 4 verification requires a shared stack of reliability, latency, and grounding primitives across the Lean 4 tooling ecosystem. Below is the ranked priority checklist we use to guide `hyperlean`'s Persistent Incremental Layer (outside the Cold Batch TCB) and that we advocate adopting more widely across Lean 4 checkers, verifiers, and proof servers:

| Rank | Feature | Category | Why It Sits Here | Status in `hyperlean` / Ecosystem |
| ---: | --- | --- | --- | --- |
| **1** | **Kernel Soundness & Anti-Cheat Auditing** | Gate | Without airtight checking, agents reward-hack proofs. | - [x] Zero-overhead TCB batch core, 239/239 Arena + 58 spec vectors + PGO tight-stack CI, transitive axiom tracking in `hyperlean::inc`, standalone 4-Gate N-way conformance & fuzzing harness ([`lean4-kernel-conformance`](https://github.com/seanyang0813/lean4-kernel-conformance))<br>- [ ] CLI anti-cheat axiom audit report (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms) & Leap-style Charon/Aeneas formal refinement roadmap |
| **2** | **Multi-Tier Caching & Proof-State Snapshotting** | Latency | 10×–50× speedup; eliminates dominant Mathlib startup cost. | - [x] Content-addressed slabs, `CheckAppend`, `ReloadDiff` BLAKE3 early cutoff, `ForkSnapshot` / `DropSnapshot` in `hyperlean::inc`<br>- [ ] Cross-process warm snapshot sharing & Mathlib-scale base-snapshot preloading |
| **3** | **Structured Goal Feedback & InfoTree Access** | Sample Efficiency | Turns blind trial-and-error into guided search/repair. | - [ ] Elaborator/tactic-layer integration (rich JSON goal states, hypothesis diffs, InfoTree spans alongside kernel diagnostics) |
| **4** | **Deterministic Budgets, Timeouts & Sandboxing** | Stability | Stops one runaway tactic or OOM from killing the worker pool. | - [x] Iterative O(1)-C-stack `Nat`/proj/`let` evaluators, exact thread stack headroom guard (`Verdict::decline`), `HYPERLEAN_STACK_MB`, bounded retention caps<br>- [ ] Explicit per-declaration step, wall-time, and RSS budget flags with structured JSON `Decline` diagnostics |
| **5** | **Concurrency (Worker Pools + Task Parallelism)** | Throughput | Scales search—after caching and isolation are solved. | - [x] Deterministic `-j N` parallel checking (`Arc<SharedEnv>`, Forward Factoring + Reverse-Tail LPT)<br>- [ ] Persistent snapshot-backed worker pool for concurrent agent proof branches |
| **6** | **Machine-to-Machine Stateful REPL / RPC** | Architecture | Human-centric LSP adds friction for non-linear tree search. | - [ ] Lightweight newline-delimited JSON-RPC daemon wrapping `hyperlean::inc` (`load_base`, `fork`, `check_append`, `reload_diff`, `audit_axioms`, `drop`) |
| **7** | **Memory Sharing & Leak Control** | Cost / Density | 2–4 GB per Mathlib Environment bottlenecks cores by RAM. | - [x] Read-only `Arc<SharedEnv>`, zero-churn `recycle_capped` / `Store::clear_and_cap`, `MADV_DONTNEED` streaming `mmap` eviction<br>- [ ] Cross-process read-only mmap'd base environment slabs for dense multi-agent worker nodes |
| **8** | **Fast Built-in Automation & Decision Procedures** | Proof Depth | Offloads mechanical algebra/SMT steps from LLM tokens. | - [ ] Ecosystem/elaborator-side certified tactics (`grind`, `omega`, `bv_decide`, `ring`) paired with fast kernel replay verification |
| **9** | **Fast Premise Retrieval & Symbol Indexing** | Grounding | Prevents hallucinated names across 300k+ Mathlib declarations. | - [ ] Read-only symbol, type-signature, and reverse-dependency index over `hyperlean::inc`'s content-addressed `NamePool` / `SharedEnv` |
| **10** | **Toolchain & Artifact Reproducibility** | Reliability | Prevents silent proof breakage across rapid Lean 4 releases. | - [x] Pinned `lean4export 3.1.0` schema validation, SHA-256 verified PGO corpus, locked `Cargo.lock` builds<br>- [ ] Export manifest + Lean toolchain version pinning & multi-version Lean 4 conformance matrix |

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
