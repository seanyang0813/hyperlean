# hyperlean

A zero-dependency Lean 4 external kernel checker written from scratch in Rust for `lean4export` NDJSON (`3.1.0`) exports, organized around a strict **two-layer architecture**:

- **Layer 1 — Cold Batch Core (`hyperlean::core`, inside TCB)**: Zero-overhead Arena batch CLI (`0` accept, `1` reject, `2` decline) with single-threaded (`-j 1`, default) and multi-threaded (`-j N`) NbE verification, linear backward-only ref order enforcement, kernel-derived inductive recursors/iota rules matching exported recursors, and `Init.Prelude` structural checks before enabling `Nat`/`String` literal shortcuts.
- **Layer 2 — Persistent Incremental Layer (`hyperlean::inc`, outside TCB)**: Orchestration wrapper for progressive AI and interactive proof loops exposing `check_append` / `check_append_verdict`, `reload_diff` / `reload_diff_verdict`, `fork_snapshot`, `switch_snapshot`, and `drop_snapshot` over content-addressed `NameId`/`LevelId`/`ExprId`/`LitId` slabs and pure-Rust BLAKE3-256 early-cutoff hashing (`sig_hash`/`body_hash`).

## What Makes `hyperlean` Distinct

Most existing Lean Kernel Arena checkers optimize either for single-threaded instruction count or for multi-threaded wall time, often relying on external crate ecosystems or heavyweight per-value allocations. `hyperlean` combines several architectural choices in a single **zero-external-dependency** Rust codebase:

1. **Strict two-layer split with zero Arena overhead**:
   - At `-j 1` (default), the Cold Batch Core disables content-addressed expression interning and incremental hashing completely, retaining cross-declaration NbE values up to `30M` entries in flat power-of-two tables to minimize total retired instructions (**`10.24G` `callgrind Ir` on `Init`, `17.62G` on `Std`, `6.45G` on `reachability`** with `Init`-only PGO).
   - At `-j N` (`N > 1`), `hyperlean` unmaps the input `mmap` before Phase 2, shares the immutable AST (`Arc<SharedEnv>`) read-only across `std::thread::scope` workers, enforces strict topological visibility (`d.seq < cur_seq`), schedules declarations with fine-tail factoring (Hummel, Schonberg & Flynn, CACM 1992) and deterministic file-order first-error reporting, and enables a zero-dependency 2 MiB Transparent Huge Page allocator (`ThpAlloc`) strictly on compact L3-sized worker arenas (`4–32 MiB`) so `-j 2` beats `slean-kcheck` on both total CPU (`1.006x`) and peak RSS (`1.042x`).
   - In the Persistent Incremental Layer (`hyperlean::inc`), `Theorem` and `Opaque` expose `sig_hash` (cutting off downstream invalidation on proof-only edits while keeping `Type`/`Whnf` caches hot), whereas `Def` (including `@[irreducible]` `Def`s — never treated as kernel-opaque), `Inductive`, `Quot`, and `Axiom` expose `body_hash` (bumping `env_epoch` and flushing ephemeral `Whnf`/`DefEq`/`Type` caches on any edit). Ready declarations are scheduled in parallel grouped by namespace with deterministic file-order first-error reporting.
2. **Canonical binder identity & O(1) epoch-stamped negative `is_def_eq` caches**: Binders are interned by `(type_id, let_val_opt_id, same_key_local_depth)` with a `dom & 255` L1 history table and branchless packed `u64` key stack so `infer_type`, `whnf`, and positive `is_def_eq` verdicts hit across declarations, while negative `is_def_eq` entries expire in O(1) per declaration via `decl_epoch` without zeroing hash tables (cutting `Init` `callgrind Ir` by 4.3% and `Std` by 6.0%).
3. **Compiled DAG-bytecode derived rules with `Proj`-blocker splitting**: Hot definitions compile into flat post-order bytecode (`TemplateOp`, Grégoire & Leroy ICFP 2002) with deduplicated `EnvId` construction and Maranget/Boespflug decision-tree splitting through monomorphic structure projections (`Fin`, `BitVec`, `UInt64`).
4. **1-byte constant `head_class` WHNF bypass & compact 16-byte SoA layouts**: A 1-byte `head_class` table short-circuits WHNF/unfolding on inert heads; `Node` packs `support_sat: u8` alongside `uses: u8` inside 16 bytes; `Store` splits 16-byte `ValRec` from 16-byte `ValMemo`; and `SpineTable` stores the 32-bit mixed hash in 8-byte slots for zero-rehash growth (Filliâtre & Conchon, ML Workshop 2006 §2.1).
5. **Fused single-probe NbE & conversion hot paths**: Single-probe `enter_or_mark_cold_pi` in `infer_spine`, zero-allocation SipHash-free `AlphaCache`, O(N) skip-checkpointed `Nat.succ` reduction, O(1) zero-reduction canonical non-`Prop` constructor mismatch filtering (Courant & Leroy POPL 2026 §2), and left-to-right dependent regularity in `args_eq` (Carneiro TYPES 2025).
6. **Streaming `MADV_DONTNEED` SWAR NDJSON parser**: Direct-pointer single-pass Lemire SWAR parser that evicts parsed `mmap` pages every 32 MiB behind the cursor and drops Phase-1 ID maps before Phase 2.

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

### Cold Batch Core — 20-Corpus Suite vs Full-PGO `slean-kcheck`

To avoid overfitting to any single library, we maintain a 20-corpus local benchmark pool spanning `Init`/`Std`/`Lake`, Lean compiler/meta modules (`Lean.Compiler`, `Lean.Meta.Tactic.Grind`), all 8 `vjeux/lean-bench` suites (`big-proof`, `bv-lrat`, `bv-sat`, `grind`, `kernel-reduce`, `recursion-match`, `simp`, `structures`), `reachability`, `con-leche`, and 5 custom Lean 4 kernel stress programs in [`benchmarks/suite/`](benchmarks/suite/) (built via [`scripts/build-suite.py`](scripts/build-suite.py) and compared via [`scripts/compare-bench.py`](scripts/compare-bench.py); large `.ndjson` exports are never committed).

Head-to-head geometric mean across all **20/20 corpora (`RC=0`)** on a 2-vCPU Linux VM, comparing `hyperlean` (`Init`-only PGO) against full-PGO `slean-kcheck` (`--profile dist`, `-C target-cpu=native`, PGO trained on `Init` + `Std`; ratio = `slean / hyperlean`, `>1.00x` means `hyperlean` wins):

| Mode / Metric | `hyperlean` (Init-PGO) | `slean-kcheck` (Init+Std PGO) | Ratio (`slean / hyperlean`) |
| --- | ---: | ---: | ---: |
| **`-j 2` CPU Time** (geomean) | **`12.11s`** | `12.18s` | **`1.006x`** (`1.13x` `bignat`/`kernel-reduce`, `1.10x` `con-leche`) |
| **`-j 2` Peak RSS** (geomean) | **`471 MB`** | `491 MB` | **`1.042x`** (`1.24x` `con-leche`, `1.19x` `std`, `1.15x` `bv-lrat`/`bv-sat`) |
| **`-j 2` Wall Time** (geomean) | `7.06s` | `6.22s` | `0.881x` (`1.06x` `bignat`, `1.01x` `kernel-reduce`, `1.00x` `grind`/`lean-compiler`) |

Exact single-threaded `-j 1` `callgrind` retired instruction counts (`Ir`, `Init`-only PGO):
- `init.ndjson`: **`10.241G` Ir** (`10,240,649,546`)
- `std.ndjson`: **`17.620G` Ir** (`17,619,916,106`)
- `reachability.ndjson`: **`6.451G` Ir** (`6,450,607,841`)

### Persistent Incremental Layer (`examples/bench_inc.rs`, `-j 2`, non-PGO release)

| Workload | Cold Batch | `ReloadDiff` (1-thm proof edit, early cutoff) | `CheckAppend` (+1 theorem, hot cache) |
| --- | ---: | ---: | ---: |
| **`init.ndjson`** (58,547 decls) | `5062.8 ms` | `3516.9 ms` (`1.4×`, `1` checked / `58,547` skipped) | **`0.232 ms` (`21,777×`)** |
| **`reachability.ndjson`** (4,413 decls) | `4373.0 ms` | **`137.4 ms` (`31.8×`, `1` checked / `4,413` skipped)** | **`0.391 ms` (`11,190×`)** |

See [`benchmarks/README.md`](benchmarks/README.md) and [`benchmarks/workloads.json`](benchmarks/workloads.json) for reproduction instructions and our 21-workload real-world catalog.

## Architecture Overview

`hyperlean` is written from scratch in Rust with zero external crates:

- **Cold Batch Core (`src/lib.rs`, `src/main.rs`, `src/sys.rs`)**: Thin CLI over `hyperlean::core` + `ThpAlloc` with zero incremental overhead.
- **Persistent Incremental Layer (`src/inc/hash.rs`, `src/inc/deps.rs`, `src/inc/snapshot.rs`, `src/inc/mod.rs`)**: Zero-dependency BLAKE3-256 (verified against official `BLAKE3-team/BLAKE3` test vectors), content-addressed `ExprInterner` / `LitPool` / `NamePool` / `LevelStore` canonical slab hashing (with sorted associative `Max` level canonicalization), topological `sig_hash`/`body_hash` early cutoff, transitive axiom propagation, `VerifiedEnvDelta` capture/replay, and isolated `ForkSnapshot` / `DropSnapshot` handles.
- **Two-array SoA value store & canonical binders (`src/value.rs`, `src/eval.rs`, `src/conv.rs`)**: Separates hot 16-byte `ValRec` payloads from 16-byte `ValMemo` slots; interns locals by `(type_id, let_val_opt_id, same_key_local_depth)` with a `dom & 255` L1 history cache; and expires negative `is_def_eq` entries in O(1) per declaration via `decl_epoch`.
- **Compact 16-byte `Node` with packed `support_sat: u8` (`src/ast.rs`, `src/env.rs`)**: Packs `uses: u8` and `support_sat: u8` into `Node` (spilling only rare `support >= 255` nodes to a sparse `deep_supports` map), eliminating a 4-byte-per-node `fact_supports` vector.
- **O(1) constant `head_class` WHNF dispatch (`src/env.rs`, `src/reduce.rs`)**: Classifies constants into a 1-byte table (`HC_INERT`, `HC_DEF`, `HC_REC`, `HC_NAT_ZERO`, `HC_NAT_SUCC`, `HC_NAT_OP`) so inert heads bypass `whnf_core`, `reduce_nat`, `unfold_step`, and memo writes.
- **O(N) memoized `Nat.succ` reduction (`src/reduce.rs`)**: Iterative walk with stuck-chain memoization and 32-step skip checkpoints on long unary numerals.
- **Stored-hash compact hash tables (`src/tables.rs`, `src/eval.rs`, `src/alpha.rs`)**: 8-byte hash-tagged `SpineTable` (Filliâtre & Conchon, ML Workshop 2006 §2.1) for zero-rehash growth, 4× small-table growth below `1 << 20`, single-probe `Memo64::get_or_slot`/`put_at`, and single-probe `enter_or_mark_cold_pi` in `src/infer.rs`.
- **Compiled DAG-bytecode hot-rule derivation & flat `AlphaCache` (`src/derive.rs`, `src/alpha.rs`)**: Flat post-order DAG bytecode (`TemplateOp`, Grégoire & Leroy ICFP 2002), decision-tree splitting through monomorphic `Proj` blockers (Maranget 2008; Boespflug PADL 2010), and a zero-allocation, SipHash-free flat `AlphaCache` with reusable build scratch buffers.
- **Uncurried `Pi`-telescope fusion & early canonical mismatch rejection (`src/infer.rs`, `src/conv.rs`)**: Uncurried `Pi` walks in `proj_type`/`value_type_miss` (Boespflug PADL 2010 §3.1), O(1) zero-reduction canonical constructor-mismatch rejection in `probe_same_head`, right-to-left syntactic comparison in `same_spine` (Courant & Leroy POPL 2026 §2), and left-to-right dependent regularity in `args_eq` (Carneiro TYPES 2025).
- **BigNat slab arena & fused bitfield extraction (`src/bignat.rs`, `src/reduce.rs`)**: Slab storage for arbitrary-precision limbs, O(1) limb-sampled hashing, and fused `Nat.land`/`Nat.mod` extraction over `Nat.shiftRight`.
- **Direct-pointer SWAR NDJSON reader with streaming page eviction (`src/reader.rs`, `src/main.rs`)**: Single-pass Lemire SWAR pointer loop with `DenseIdMap` sequential fast paths, periodic 32 MiB `MADV_DONTNEED` eviction behind the cursor, and pre-Phase-2 `munmap`.
- **Multi-threaded verification (`-j N`, `src/decl.rs`, `src/main.rs`)**: Read-only `Arc<SharedEnv>`, per-declaration topological visibility (`d.seq < cur_seq`), factoring with fine-grained tail (Hummel, Schonberg & Flynn, CACM 1992), namespace-grouped parallel scheduling (`check_decls_parallel_by_namespace`), deterministic file-order first-error reporting (`earliest_reject_seq`), L3-bounded per-worker arenas (`800k` retention), and multi-thread-gated interior 2 MiB `ThpAlloc`.

## Inspirations, Papers & Acknowledgments

`hyperlean` was developed with AI assistance after studying the official Lean 4 kernel, open-source checkers in the Lean Kernel Arena, and peer-reviewed literature on dependent type checking, hash-consing, and parallel loop scheduling. Every line of `hyperlean` is an independent Rust implementation; see [`ACKNOWLEDGMENTS.md`](ACKNOWLEDGMENTS.md) for full module-by-module attribution and ablation notes.

### Academic Literature
- **Susan Flynn Hummel, Edith Schonberg & Lawrence E. Flynn** (CACM 1992), *"Factoring: A Method for Scheduling Parallel Loops"*, Comm. ACM 35(8), pp. 90–101 — contiguous module-scale chunking with fine-grained tail (`src/decl.rs`).
- **Benjamin Grégoire & Xavier Leroy** (ICFP 2002), *"A Compiled Implementation of Strong Reduction"*, pp. 235–246 — flat bytecode compilation of derived-rule templates (`TemplateOp` in `src/derive.rs`).
- **Jean-Christophe Filliâtre & Sylvain Conchon** (ML Workshop 2006), *"Type-Safe Modular Hash-Consing"*, §2.1 — stored mixed hashes in `SpineSlot.tag` for zero-rehash growth (`src/tables.rs`, `src/eval.rs`, `src/alpha.rs`).
- **Luc Maranget** (ML Workshop 2008) & **Mathieu Boespflug** (PADL 2010), §3.1–3.2 — uncurried `Pi`-telescope fusion (`src/infer.rs`) and decision-tree splitting through `Proj` blockers (`src/derive.rs`).
- **Nathanaël Courant & Xavier Leroy** (POPL 2026), *"A Lazy, Concurrent Convertibility Checker"*, arXiv:2510.18418v2, §2 — O(1) canonical constructor-mismatch rejection and right-to-left syntactic comparison (`src/conv.rs`).
- **Mario Carneiro** (TYPES 2025), *"Lean4Lean: Verifying a Typechecker for Lean, in Lean"*, arXiv:2403.14064 — dependent typing regularity invariant guiding left-to-right `args_eq` (`src/conv.rs`).

### Open-Source Projects & Articles
- **[Lean 4](https://github.com/leanprover/lean4) & [Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena)** (Lean FRO, Apache-2.0)
- **[Lean.jl](https://github.com/tani/Lean.jl)** & **[Alien (ILEAN)](https://github.com/tani/alien)** (tani)
- **[nano-lean](https://github.com/sdiehl/nano-lean)** (Stephen Diehl, MIT)
- **[Gruszka](https://github.com/jasisz/gruszka) & [Pestka](https://github.com/jasisz/pestka)** (jasisz, MIT / Apache-2.0)
- **[slean](https://github.com/vjeux/slean)** & **[lean-bench](https://github.com/vjeux/lean-bench)** (vjeux, Apache-2.0)
- **Daniel Lemire** ([*"SWAR explained: parsing eight digits"*](https://lemire.me/blog/2022/01/21/swar-explained-parsing-eight-digits/))
