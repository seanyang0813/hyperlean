# hyperlean

A zero-dependency Lean 4 external kernel checker written from scratch in Rust for `lean4export` NDJSON (`3.1.0`) exports, organized around a strict **two-layer architecture**:

- **Layer 1 — Cold Batch Core (`hyperlean::core`, inside TCB)**: Zero-overhead Arena batch CLI (`0` accept, `1` reject, `2` decline) with single-threaded (`-j 1`, default) and multi-threaded (`-j N`) NbE verification, linear backward-only ref order enforcement, kernel-derived inductive recursors/iota rules matching exported recursors, and `Init.Prelude` structural checks before enabling `Nat`/`String` literal shortcuts.
- **Layer 2 — Persistent Incremental Layer (`hyperlean::inc`, outside TCB)**: Orchestration wrapper for progressive AI and interactive proof loops exposing `check_append` / `check_append_verdict`, `reload_diff` / `reload_diff_verdict`, `fork_snapshot`, `switch_snapshot`, and `drop_snapshot` over content-addressed `NameId`/`LevelId`/`ExprId`/`LitId` slabs and pure-Rust BLAKE3-256 early-cutoff hashing (`sig_hash`/`body_hash`).

## What Makes `hyperlean` Distinct

Most existing Lean Kernel Arena checkers optimize either for single-threaded instruction count or for multi-threaded wall time, often relying on external crate ecosystems or heavyweight per-value allocations. `hyperlean` combines several architectural choices in a single **zero-external-dependency** Rust codebase:

1. **Strict two-layer split with zero Arena overhead**:
   - At `-j 1` (default) and `-j N`, the Cold Batch Core disables content-addressed expression interning and incremental hashing completely. After streaming Phase-1 parsing (`free_phase1_maps()` + `munmap`), `-j 1` checks declarations in Phase 2 using L3-bounded durable tables (`1.2M` default retention via `HYPERLEAN_RETENTION`, `4–32 MiB` Phase-2 `ThpAlloc` hints, and drop-before-allocate `recycle_capped`/`clear_and_cap`; `30M` retention achieves **`9.86G` `callgrind Ir` on `Init`, `17.35G` on `Std`, `5.64G` on `reachability`**) while beating `slean-kcheck-pgo` by **`1.220×` wall / `1.270×` CPU / `1.146×` Peak RSS** across all 20 benchmark corpora.
   - At `-j N` (`N > 1`), `hyperlean` shares the immutable AST (`Arc<SharedEnv>`) and pre-shared `LevelStore::clone_for_worker()` across `std::thread::scope` workers, enforces topological visibility (`d.seq < cur_seq`), warms library caches via Forward Factoring (`0..bulk_end`, Hummel, Schonberg & Flynn CACM 1992) before running flush-free Reverse-Tail LPT (`total-1..bulk_end`, Graham 1969) gated on a Phase-1 proof-carrying forward-reference/literal flag (`has_forward_const`), guarantees deterministic file-order first-error reporting, and uses `4–128 MiB` Phase-2 `ThpAlloc` on `800k`-bounded worker arenas so `-j 2` beats `slean-kcheck-pgo` across 20 corpora (**`1.085×` wall / `1.198×` CPU / `1.154×` RSS**).
   - In the Persistent Incremental Layer (`hyperlean::inc`), `Theorem` and `Opaque` expose `sig_hash` (cutting off downstream invalidation on proof-only edits while keeping `Type`/`Whnf` caches hot), whereas `Def` (including `@[irreducible]` `Def`s — never treated as kernel-opaque), `Inductive`, `Quot`, and `Axiom` expose `body_hash` (bumping `env_epoch` and flushing ephemeral `Whnf`/`DefEq`/`Type` caches on any edit). Ready declarations are scheduled in parallel grouped by namespace with deterministic file-order first-error reporting.
2. **Cache-line `#[repr(C)]` `Kernel` layout & canonical binder identity**: Packs hot scalar/cursor fields into the first two cache lines for compact `disp8` x86-64 addressing (boxing cold scratch/alpha/derive/dep subsystems); interns binders by `(type_id, let_val_opt_id, same_key_local_depth)` with a `dom & 255` L1 history table and packed `u64` key stack; and expires negative `is_def_eq` entries in O(1) via `decl_epoch`.
3. **Compiled `<=16B` DAG-bytecode derived rules with TCO & `App(Proj)` splitting**: Compiles hot definitions into flat `<=16`-byte `TemplateOp` instructions with `u8` registers and `self_head` tail-call loops (`'tco` in `fire_rule`, Grégoire & Leroy ICFP 2002), unwraps nested `App(Proj)` blockers (Maranget 2008; Boespflug PADL 2010), and accelerates inductive recursion with recursive/mutual `direct_rec_fields`.
4. **`HC_NAT_OP` WHNF bypass, compact 16-byte SoA layouts & fast reduction**: Uses 1-byte `head_class` (`HC_INERT`/`HC_DEF`/`HC_REC`/`HC_NAT_ZERO`/`HC_NAT_SUCC`/`HC_NAT_OP`) to bypass unfolding and `is_nat_op_app` conversion on inert heads; splits 16-byte `ValRec` from `ValMemo`; stores 32-bit mixed hashes in 8-byte `SpineSlot` (Filliâtre & Conchon 2006 §2.1); eliminates `unfold_step` overhead via `unfold_step_resolved<ALLOW_REC_JUMP>`; and folds power-of-2 `BigNat` `div`/`mod`.
5. **Zero-allocation NbE & conversion hot paths with adaptive `AlphaCache`**: Fuses `infer_spine` into single-probe `enter_or_mark_cold_pi`, keeps `try_fold_u64_nat_op` out-of-line (`#[inline(never)]`) to shrink WHNF I-cache pressure, uses `CtorMeta::non_prop`/Sort-var proof-irrelevance fast paths and O(1) non-`Prop` constructor mismatch rejection (Courant & Leroy POPL 2026 §2), respects dependent regularity in `args_eq` (Carneiro TYPES 2025), and disables unhelpful `AlphaCache` tables dynamically via an adaptive hit-rate circuit breaker.
6. **Direct-pointer SWAR NDJSON parser with cold error outlining**: Single-pass Lemire SWAR pointer loop with `nus == 0` constant fast paths, inline `natVal`/`strVal`/`mdata` handling, outlined sparse/error paths (`-75%` `parse_bytes_stream` code size), `DenseIdMap` reserve optimization, and periodic 32 MiB `MADV_DONTNEED` `mmap` eviction.

## Building, Testing & Running

```bash
# Standard release build
cargo build --release

# Profile-guided optimization (PGO) build trained strictly on Lean 4.36.0 Init
# (downloads SHA-256 verified Init release asset if PGO_CORPUS is unset)
scripts/build-pgo.sh

# Or train against a local Init export:
PGO_CORPUS=/path/to/init.ndjson scripts/build-pgo.sh

# Run unit + differential + randomized fuzz suite (ReloadDiff(base, E) == CheckCold(E))
cargo test --release

# Single-threaded Cold Batch CLI (default; optimal for total instruction count)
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

### Cold Batch Core — 20-Corpus Suite vs `slean-kcheck-pgo`

To avoid overfitting to any single library, we maintain a 20-corpus local benchmark pool spanning `Init`/`Std`/`Lake`, Lean compiler/meta modules (`Lean.Compiler`, `Lean.Meta.Tactic.Grind`), all 8 `vjeux/lean-bench` suites (`big-proof`, `bv-lrat`, `bv-sat`, `grind`, `kernel-reduce`, `recursion-match`, `simp`, `structures`), `reachability`, `con-leche`, and 5 custom Lean 4 kernel stress programs in [`benchmarks/suite/`](benchmarks/suite/) (built via [`scripts/build-suite.py`](scripts/build-suite.py) and compared via [`scripts/compare-bench.py`](scripts/compare-bench.py); large `.ndjson` exports are never committed).

Head-to-head geometric means across all **20/20 corpora (`RC=0`)** on a 2-vCPU Intel Xeon Linux VM, comparing `hyperlean` (`Init`-only PGO) against `slean-kcheck-pgo` (ratio = `slean / hyperlean`, `>1.00×` means `hyperlean` wins):

| Mode / Metric | `hyperlean` (`Init`-PGO) | `slean-kcheck-pgo` | Ratio (`slean / hyperlean`) |
| --- | ---: | ---: | ---: |
| **`-j 1` Wall Time** (geomean) | **`10.77s`** | `13.14s` | **`1.220×`** (wins **18/20**; up to **`1.54×`** `con-leche`, `1.40×` `deepconversion`, `1.38×` `bignat`) |
| **`-j 1` CPU Time** (geomean) | **`10.63s`** | `13.50s` | **`1.270×`** (wins **20/20** corpora) |
| **`-j 1` Peak RSS** (geomean) | **`369 MB`** | `423 MB` | **`1.146×`** (wins **19/20** corpora) |
| **`-j 1` Throughput** (total) | **`39.3 MB/s`** | `33.1 MB/s` | **`1.19×`** |
| **`-j 2` Wall Time** (geomean) | **`6.60s`** | `7.17s` | **`1.085×`** (`1.35×` `con-leche`, `1.30×` `bignat`, `1.25×` `init`/`mutualrec`, `1.00×` `reachability`) |
| **`-j 2` CPU Time** (geomean) | **`11.67s`** | `13.98s` | **`1.198×`** (wins **19/20** corpora) |
| **`-j 2` Peak RSS** (geomean) | **`424 MB`** | `490 MB` | **`1.154×`** (wins **18/20** corpora) |
| **`-j 2` Throughput** (total) | **`58.6 MB/s`** | `54.0 MB/s` | **`1.09×`** |

Exact single-threaded `-j 1` `callgrind` retired instruction counts (`Ir`, `HYPERLEAN_RETENTION=30000000`, `Init`-only PGO):
- `init.ndjson`: **`9.860G` Ir** (`9,859,805,661`)
- `std.ndjson`: **`17.352G` Ir** (`17,352,254,946`)
- `reachability.ndjson`: **`5.640G` Ir** (`5,640,079,201`)

### Persistent Incremental Layer (`examples/bench_inc.rs`, `-j 2`, non-PGO release)

| Workload | Cold Batch | `ReloadDiff` (1-thm proof edit, early cutoff) | `CheckAppend` (+1 theorem, hot cache) |
| --- | ---: | ---: | ---: |
| **`init.ndjson`** (58,547 decls) | `5062.8 ms` | `3516.9 ms` (`1.4×`, `1` checked / `58,547` skipped) | **`0.232 ms` (`21,777×`)** |
| **`reachability.ndjson`** (4,413 decls) | `4403.1 ms` | **`160.1 ms` (`27.5×`, `1` checked / `4,413` skipped)** | **`0.443 ms` (`9,935×`)** |

See [`benchmarks/README.md`](benchmarks/README.md) and [`benchmarks/workloads.json`](benchmarks/workloads.json) for reproduction instructions and our 21-workload real-world catalog.

## Architecture Overview

`hyperlean` is written from scratch in Rust with zero external crates:

- **Cold Batch Core (`src/lib.rs`, `src/main.rs`, `src/sys.rs`)**: Thin CLI over `hyperlean::core` + `ThpAlloc` with zero incremental overhead.
- **Persistent Incremental Layer (`src/inc/hash.rs`, `src/inc/deps.rs`, `src/inc/snapshot.rs`, `src/inc/mod.rs`)**: Zero-dependency BLAKE3-256 (verified against official `BLAKE3-team/BLAKE3` test vectors), content-addressed `ExprInterner` / `LitPool` / `NamePool` / `LevelStore` canonical slab hashing (with sorted associative `Max` level canonicalization), topological `sig_hash`/`body_hash` early cutoff, transitive axiom propagation, `VerifiedEnvDelta` capture/replay, and isolated `ForkSnapshot` / `DropSnapshot` handles.
- **Two-phase L3-resident checking & bounded table recycling (`src/decl.rs`, `src/tables.rs`, `src/value.rs`)**: `defer_decls` separates Phase-1 AST parsing (`free_phase1_maps()` + `munmap`) from Phase-2 verification, keeping `-j 1` (`1.2M` retention, `4–32 MiB` THP) and `-j N` (`800k` retention, `4–128 MiB` THP) working sets L3-friendly via spike-capped `recycle_capped`/`Store::clear_and_cap` (drop-before-allocate) and isolated Phase-1 `with_scratch` inductive/quotient certification.
- **`#[repr(C)]` hot-field layout & canonical binders (`src/env.rs`, `src/value.rs`, `src/eval.rs`, `src/conv.rs`)**: Packs hot `Kernel` scalars into the first two cache lines (`disp8` addressing) while boxing cold subsystems (`scratch_store`, `scratch_tables`, `alpha`, `derive`, `dep_windows`); separates 16-byte `ValRec` from 16-byte `ValMemo`; interns locals by `(type_id, let_val_opt_id, same_key_local_depth)` with a `dom & 255` L1 history cache; and expires negative `is_def_eq` entries in O(1) via `decl_epoch`.
- **Compact 16-byte `Node` with packed `support_sat: u8` (`src/ast.rs`, `src/env.rs`)**: Packs `uses: u8` and `support_sat: u8` into `Node` (spilling only rare `support >= 255` nodes to a sparse `deep_supports` map), eliminating a 4-byte-per-node `fact_supports` vector.
- **O(1) constant `head_class` WHNF & conversion bypass (`src/env.rs`, `src/reduce.rs`, `src/conv.rs`)**: Classifies constants into a 1-byte table (`HC_INERT`, `HC_DEF`, `HC_REC`, `HC_NAT_ZERO`, `HC_NAT_SUCC`, `HC_NAT_OP`) to bypass unfolding, `reduce_nat`, and `is_nat_op_app` checks; eliminates unfolding dispatch overhead with `unfold_step_resolved<ALLOW_REC_JUMP>`; and accelerates iota rules with recursive/mutual `direct_rec_fields`.
- **O(N) memoized `Nat.succ` reduction & fast conversion (`src/reduce.rs`, `src/infer.rs`, `src/conv.rs`)**: Iterative `reduce_succ` walk with stuck-chain memoization and 32-step skip checkpoints; stack arrays for small `struct_eta`/`ctor_when_k`; uncurried `Pi`-telescope fusion (`proj_type`, `value_type_miss`); O(1) zero-reduction canonical non-`Prop` constructor mismatch rejection (`CtorMeta::non_prop` / Sort-var proof-irrelevance fast paths) (Courant & Leroy POPL 2026 §2); right-to-left syntactic comparison in `same_spine`; and left-to-right dependent regularity in `args_eq` (Carneiro TYPES 2025).
- **Compiled `<=16B` DAG-bytecode hot-rule derivation & adaptive `AlphaCache` (`src/derive.rs`, `src/alpha.rs`)**: Flat post-order DAG bytecode (`<=16B TemplateOp` with `u8` registers and `self_head` TCO loop in `fire_rule`, Grégoire & Leroy ICFP 2002), decision-tree splitting through nested `App(Proj)` blockers (Maranget 2008; Boespflug PADL 2010), and a SipHash-free flat `AlphaCache` with an automatic low-hit-rate circuit breaker.
- **Stored-hash compact hash tables (`src/tables.rs`, `src/eval.rs`)**: 8-byte hash-tagged `SpineTable` (Filliâtre & Conchon, ML Workshop 2006 §2.1) for zero-rehash growth, 4× small-table growth below `1 << 20`, single-probe `Memo64::get_or_slot`/`put_at`, and single-probe `enter_or_mark_cold_pi` in `src/infer.rs`.
- **BigNat slab arena, power-of-2 bitops & outlined `u64` folding (`src/bignat.rs`, `src/eval.rs`, `src/reduce.rs`)**: Slab storage with O(1) limb-sampled hashing, power-of-2 `BigNat` `div`/`mod`, fused `Nat.land`/`Nat.mod` extraction over `Nat.shiftRight`, and `#[inline(never)] try_fold_u64_nat_op` keeping WHNF hot code compact.
- **Direct-pointer SWAR NDJSON reader (`src/reader.rs`, `src/main.rs`)**: Single-pass Lemire SWAR pointer loop with `nus == 0` constant paths, inline `natVal`/`strVal`/`mdata` handling, outlined cold sparse/error paths (`-75%` `parse_bytes_stream` code size), `DenseIdMap` sequential fast paths, and periodic 32 MiB `MADV_DONTNEED` `mmap` eviction.
- **Parallel verification (`-j N`, `src/decl.rs`, `src/level.rs`)**: Read-only `Arc<SharedEnv>`, shared `LevelStore::clone_for_worker()`, strict topological visibility (`d.seq < cur_seq`), proof-carrying `has_forward_const` Forward Factoring + Reverse-Tail LPT (Graham 1969; Hummel, Schonberg & Flynn CACM 1992), deterministic file-order first-error reporting (`earliest_reject_seq`), and Phase-2 2 MiB `ThpAlloc` hints (`4–128 MiB`).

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
