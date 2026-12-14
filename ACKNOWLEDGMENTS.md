# Acknowledgments & Prior Art

`hyperlean` is an independent Rust implementation of a Lean 4 kernel checker. Its design builds on ideas, data structures, and algorithms from the Lean 4 ecosystem, the Lean Kernel Arena community, and published systems algorithms. No source code was copied verbatim from other checkers; every module was written independently in Rust. Below is a transparent module-by-module record of inspirations and references.

## Projects & References

### 1. Lean 4 & Lean Kernel Arena
- **Repositories**: https://github.com/leanprover/lean4, https://github.com/leanprover/lean-kernel-arena
- **License**: Apache-2.0
- **Influence**: Formal specification of Lean 4's dependent type theory, kernel checking rules (universes `max`/`imax`, inductive positivity & recursor generation, K-reduction, structure eta, quotient reduction, proof irrelevance, certified `Nat`/`String` literals), the `lean4export` `3.1.0` NDJSON format, and the Arena test & benchmark suite.

### 2. Lean.jl
- **Repository**: https://github.com/tani/Lean.jl (author: tani)
- **License**: GPL-3.0
- **Influence**:
  - Normalization-by-evaluation (NbE) architecture over `lean4export` NDJSON (`src/eval.rs`, `src/value.rs`).
  - Hash-consed semantic values and skip-2 de Bruijn environments (`src/value.rs`, `src/eval.rs`).
  - Direct-mapped `ScopeWindow` agreeing-environment caches (`agrees`, `infer_agrees`) paired with per-expression de Bruijn dependency bitmasks and deep dependency windows (`src/tables.rs`, `src/eval.rs`, `src/infer.rs`).
  - Shared partial-application stopping (`uses >= 2`), direct beta-redex checking, and first-use `Pi`-spine fusion (`src/infer.rs`).
  - Bounded-fuel WHNF probing for non-recursive structure major premises (`whnf_major` / `bounded_whnf` in `src/reduce.rs`) and `whnf_core` vs `whnf` separation.
  - Adaptive alpha-shape caching (`src/alpha.rs`) and bounded `ite` branch short-circuiting (`src/eval.rs`) activated under high-step declarations.
  - Structural certification of native `Nat` operations against their defining equations (`src/primitives.rs`).

### 3. Alien (ILEAN)
- **Repository**: https://github.com/tani/alien (author: tani)
- **Influence**:
  - NbE architecture for `lean4export` NDJSON checking and symbolic specialization of hot definitions (`src/derive.rs`).

### 4. nano-lean
- **Repository**: https://github.com/sdiehl/nano-lean (author: Stephen Diehl)
- **License**: MIT
- **Influence**:
  - Profile-guided optimization (PGO) build workflow (`scripts/build-pgo.sh`).
  - Symbolic hot-rule derivation / partial evaluation ideas for frequently unfolded definitions (`src/derive.rs`).
  - Compact Rust arena and table layout benchmarking practices.

### 5. Gruszka & Pestka
- **Repositories**: https://github.com/jasisz/gruszka, https://github.com/jasisz/pestka (author: jasisz)
- **License**: MIT / Apache-2.0
- **Influence**:
  - "What not to compute" NbE principles: skipping evaluation of binder arguments that are never read by the body (`!reads_zero` / `VAL_UNUSED` in `src/eval.rs`, `src/infer.rs`, `src/reduce.rs`), avoiding unnecessary comparisons on proof-irrelevant arguments, and retaining durable values across declarations within a session.

### 6. slean
- **Repository**: https://github.com/vjeux/slean (author: vjeux)
- **License**: Apache-2.0
- **Influence**:
  - Rust NbE kernel architecture insights and transparent hugepage (`MADV_HUGEPAGE`) allocation strategy for large arenas (`src/tables.rs`, `src/value.rs`).

### 7. Daniel Lemire — SWAR Decimal Integer Parsing
- **Reference**: Daniel Lemire, *"SWAR explained: parsing eight digits"*, January 2022, https://lemire.me/blog/2022/01/21/swar-explained-parsing-eight-digits/
- **Influence**:
  - The 3-multiply SWAR digit conversion (`swar_digits`) and 8-byte ASCII digit boundary detection (`fast_u32` / `fast_u64`) used in `src/reader.rs`.

## Original Design Choices in `hyperlean`

Techniques introduced or refined specifically in `hyperlean` include:
- **1-byte constant `head_class` dispatch** (`HC_INERT` / `HC_DEF` / `HC_REC` / `HC_NAT_ZERO` / `HC_NAT_SUCC` / `HC_NAT_OP`) in `src/env.rs` and `src/reduce.rs` to short-circuit WHNF and `whnf_core` on inert heads without touching memo tables.
- **O(N) skip-checkpointed `reduce_succ`** with zero-allocation stuck-chain memoization in `src/reduce.rs`.
- **Two-array 16-byte SoA `Store`** (`recs` + `memos`) with single-capacity-check paired allocation (`src/value.rs`) and paired `nodes`/`facts` insertion (`src/env.rs`).
- **8-byte hash-tagged `SpineTable`** with inline `u32` equality loops and short-circuited `is_open()` scans (`src/tables.rs`, `src/eval.rs`).
- **Fused shift-bitfield extraction** (`Nat.land` / `Nat.mod` over `Nat.shiftRight`) and hugepage slab `BigNatArena` with O(1) limb-sampled hashing (`src/reduce.rs`, `src/bignat.rs`).
- **Syntactic `mentions_rec`** with a 256-slot stack direct-mapped cache and lazy `HashSet` spill (`src/inductive.rs`).
