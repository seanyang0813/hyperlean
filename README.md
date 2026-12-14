# hyperlean

A zero-dependency Lean 4 kernel checker written in Rust for `lean4export` NDJSON (`3.1.0`) exports, using normalization by evaluation (NbE) with both single-threaded (`-j 1`, default) and multi-threaded (`-j N`) checking modes.

## Building & Running

```bash
# Standard release build
cargo build --release

# Profile-guided optimization (PGO) build (requires rustup component llvm-tools)
PGO_CORPUS=/path/to/init.ndjson scripts/build-pgo.sh

# Single-threaded check (default; optimal for total instruction count)
target/release/hyperlean path/to/export.ndjson

# Multi-threaded check (`-j N`, or `-j 0` to auto-detect CPU cores)
target/release/hyperlean -j 0 path/to/export.ndjson
```

Exit codes follow the [Lean Kernel Arena](https://arena.lean-lang.org/) convention:
- `0`: accepted
- `1`: rejected (type error / soundness violation)
- `2`: declined (unsupported feature or resource limit)

## Architecture Overview

`hyperlean` is written from scratch in Rust with zero external crates. Key engineering design choices include:

- **Two-array SoA value store (`src/value.rs`)**: Separates hot 16-byte `ValRec` payloads from 16-byte `ValMemo` slots (4 records per cache line) with single-check paired allocation and transparent hugepage hints (`MADV_HUGEPAGE`).
- **O(1) constant `head_class` WHNF dispatch (`src/env.rs`, `src/reduce.rs`)**: Classifies constants into a 1-byte table (`HC_INERT`, `HC_DEF`, `HC_REC`, `HC_NAT_ZERO`, `HC_NAT_SUCC`, `HC_NAT_OP`) so inert constructors, inductives, axioms, theorems, and opaques bypass `whnf_core`, `reduce_nat`, `unfold_step`, and memo-table writes completely.
- **O(N) memoized `Nat.succ` reduction (`src/reduce.rs`)**: Walks successor chains iteratively, settles terminal aliases, memoizes stuck chains in O(1) without extra allocations, and records skip-checkpoints every 32 steps on long unary numerals to eliminate quadratic suffix re-walking.
- **Compact hash tables (`src/tables.rs`, `src/eval.rs`)**: 8-byte hash-tagged `SpineTable` for application spines/closures/BigNats, single-probe `Memo64::get_or_slot` / `put_at`, inline `u32` spine comparison, and file-size-proportional upfront reservation.
- **BigNat slab arena & fused bitfield extraction (`src/bignat.rs`, `src/reduce.rs`)**: Hugepage slab storage for arbitrary-precision limbs, O(1) limb-sampled hashing, and fused `Nat.land` / `Nat.mod` extraction over `Nat.shiftRight`.
- **Direct-pointer SWAR NDJSON reader (`src/reader.rs`)**: Single-pass pointer loop dispatching on leading JSON keys with SWAR 8-digit integer parsing and `DenseIdMap` sequential fast paths.
- **Multi-threaded verification (`-j N`, `src/env.rs`, `src/decl.rs`)**: Shares the parsed immutable AST and declaration environment (`Arc<SharedEnv>`) read-only across `std::thread::scope` workers, enforces strict topological visibility via per-declaration `seq` stamps (`d.seq < cur_seq`), schedules declarations in module-scale guided contiguous chunks (preserving monotonic `seq` cache soundness and cross-declaration reuse), and keeps worker arenas L3-resident via per-worker retention limits.

## Inspirations & Acknowledgments

`hyperlean` was designed after studying the official Lean 4 kernel and the open-source checkers in the Lean Kernel Arena. Every line of `hyperlean` is an independent Rust implementation, and we explicitly credit the projects and authors whose published ideas, techniques, and algorithms informed our design (see [`ACKNOWLEDGMENTS.md`](ACKNOWLEDGMENTS.md) for full details):

- **[Lean 4](https://github.com/leanprover/lean4) & [Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena)** (Lean FRO, Apache-2.0): Lean 4 dependent type theory specification, kernel reduction/def-eq semantics (iota, K, structure-eta, quotients, proof irrelevance, universe levels), `lean4export` NDJSON format `3.1.0`, and the official test/benchmark harness.
- **[Lean.jl](https://github.com/tani/Lean.jl)** (tani, GPL-3.0): Core NbE-over-NDJSON design patterns — hash-consed semantic values and skip-2 de Bruijn environments, direct-mapped `ScopeWindow` agreeing-environment caching (`agrees`/`infer_agrees`) with 64-bit dependency bitmasks, `uses >= 2` shared partial-application stopping, first-use `Pi`-spine fusion, bounded WHNF probes (`whnf_major`), adaptive alpha-shape caching, and `ite` short-circuiting.
- **[Alien (ILEAN)](https://github.com/tani/alien)** (tani): NbE architecture and symbolic rule specialization insights for Lean 4 NDJSON checking.
- **[nano-lean](https://github.com/sdiehl/nano-lean)** (Stephen Diehl, MIT): PGO build methodology, compact Rust kernel engineering, and symbolic partial evaluation / hot-rule derivation concepts.
- **[Gruszka](https://github.com/jasisz/gruszka) & [Pestka](https://github.com/jasisz/pestka)** (jasisz, MIT / Apache-2.0): "What not to compute" principles — skipping unused binder arguments (`!reads_zero`), proof-irrelevant argument skipping, and session-scoped value retention.
- **[slean](https://github.com/vjeux/slean)** (vjeux, Apache-2.0): Rust NbE kernel architecture and hugepage memory layout considerations.
- **Daniel Lemire** ([*"SWAR explained: parsing eight digits"*](https://lemire.me/blog/2022/01/21/swar-explained-parsing-eight-digits/)): The 3-multiply SWAR decimal parsing algorithm used in [`src/reader.rs`](src/reader.rs).

See [`ACKNOWLEDGMENTS.md`](ACKNOWLEDGMENTS.md) for per-module attribution details.
