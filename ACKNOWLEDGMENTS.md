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
  - Rust NbE kernel architecture insights and memory layout benchmarking (we evaluated transparent hugepage `MADV_HUGEPAGE` hints and intentionally omitted them to avoid Linux kernel compaction stalls).

### 7. Daniel Lemire — SWAR Decimal Integer Parsing
- **Reference**: Daniel Lemire, *"SWAR explained: parsing eight digits"*, January 2022, https://lemire.me/blog/2022/01/21/swar-explained-parsing-eight-digits/
- **Influence**:
  - The 3-multiply SWAR digit conversion (`swar_digits`) and 8-byte ASCII digit boundary detection (`fast_u32` / `fast_u64`) used in `src/reader.rs`.

## Academic Literature

### 8. Grégoire & Leroy (ICFP 2002) — Compiled Strong Reduction
- **Reference**: Benjamin Grégoire and Xavier Leroy, *"A Compiled Implementation of Strong Reduction"*, Proc. 7th ACM SIGPLAN International Conference on Functional Programming (ICFP 2002), pp. 235–246.
- **Influence**:
  - Compiling derived-rule reduction templates into flat post-order DAG bytecode (`TemplateOp` in `src/env.rs` and `src/derive.rs`) with deduplicated `EnvId` construction and direct `ConstApp -> mk_app_from_stack`, replacing recursive template tree interpretation.

### 9. Filliâtre & Conchon (ML Workshop 2006) — Hash-Consing with Stored Hashes
- **Reference**: Jean-Christophe Filliâtre and Sylvain Conchon, *"Type-Safe Modular Hash-Consing"*, Proc. ACM SIGPLAN Workshop on ML (2006), §2.1.
- **Influence**:
  - Storing the mixed 32-bit hash in `SpineSlot.tag` so `SpineTable::grow` (`src/tables.rs`, `src/eval.rs`) and `AlphaCache` (`src/alpha.rs`) reinsert entries directly on table growth without recomputing hashes or dereferencing `store.recs`/`store.args`.

### 10. Maranget (ML Workshop 2008) & Boespflug (PADL 2010) — Decision Trees & Conversion by Evaluation
- **References**:
  - Luc Maranget, *"Compiling Pattern Matching to Good Decision Trees"*, Proc. ACM SIGPLAN Workshop on ML (2008), pp. 35–46.
  - Mathieu Boespflug, *"Conversion by Evaluation"*, Practical Aspects of Declarative Languages (PADL 2010), LNCS 5937, pp. 58–72 (§3.1 *"Minimizing closures"*, §3.2 compiled algebraic pattern matching).
- **Influence**:
  - Uncurried multi-argument `Pi`-telescope fusion in `proj_type` and `value_type_miss(ValKind::App)` (`src/infer.rs`) to avoid allocating intermediate binder closures.
  - Extending symbolic decision-tree splitting (`find_blocker` in `src/derive.rs`) through monomorphic `Proj` structure blockers (`Fin`, `BitVec`, `UInt64`, etc.).

### 11. Courant & Leroy (POPL 2026) — Lazy, Concurrent Convertibility Checking
- **Reference**: Nathanaël Courant and Xavier Leroy, *"A Lazy, Concurrent Convertibility Checker"*, Proc. ACM Program. Lang. 10 (POPL 2026), arXiv:2510.18418v2, §2.
- **Influence**:
  - O(1) zero-reduction canonical non-`Prop` constructor-mismatch rejection (`definitely_distinct_canonical` / `has_distinct_canonical_arg` in `probe_same_head`, `src/conv.rs`, backed by `CtorMeta::non_prop` in `src/ast.rs` / `src/inductive.rs`).
  - Right-to-left syntactic comparison in `same_spine` (`src/conv.rs`) so discriminating payload arguments fail fast before shared type/instance parameters.

### 12. Carneiro (TYPES 2025) — Lean4Lean Typing Regularity
- **Reference**: Mario Carneiro, *"Lean4Lean: Verifying a Typechecker for Lean, in Lean"*, TYPES 2025, arXiv:2403.14064.
- **Influence**:
  - Preserving the dependent typing regularity invariant in `args_eq` (`src/conv.rs`): earlier dependent parameters must be checked left-to-right before `def_eq_lam`/`value_type` inspect later arguments, while zero-reduction canonical mismatch filtering (`has_distinct_canonical_arg`) and `same_spine` remain sound right-to-left.

### 13. Tarjan (1975) & Nelson & Oppen (1980) — Union-Find / Congruence Closure (Ablation Note)
- **References**:
  - Robert Endre Tarjan, *"Efficiency of a Good But Not Linear Set Union Algorithm"*, JACM 22(2), 1975.
  - Greg Nelson and Derek C. Oppen, *"Fast Decision Procedures Based on Congruence Closure"*, JACM 27(2), 1980.
- **Ablation Result**:
  - We prototyped and benchmarked both dense (`Vec<ValId>`) and sparse open-addressing (`UfTable`) Union-Find equivalence classes in `src/conv.rs`. On `Init`, dense Union-Find saved ~25M instructions (`-0.21%`) via transitive chains, but cost +24M instructions in `memset` on `reachability` (millions of `ValId`s, few unions), while sparse hash-probing added +117M instructions on `Init`. Because `tables.verdicts` + `cached_whnf_equal` + `same_conv` already cover nearly all repeated conversion pairs at lower cost, Union-Find was intentionally omitted from the final kernel.

## Original Design Choices in `hyperlean`

Techniques introduced or refined specifically in `hyperlean` include:
- **1-byte constant `head_class` dispatch** (`HC_INERT` / `HC_DEF` / `HC_REC` / `HC_NAT_ZERO` / `HC_NAT_SUCC` / `HC_NAT_OP`) in `src/env.rs` and `src/reduce.rs` to short-circuit WHNF and `whnf_core` on inert heads without touching memo tables.
- **O(N) skip-checkpointed `reduce_succ`** with zero-allocation stuck-chain memoization in `src/reduce.rs`.
- **Two-array 16-byte SoA `Store`** (`recs` + `memos`) with single-capacity-check paired allocation (`src/value.rs`) and paired `nodes`/`facts` insertion (`src/env.rs`).
- **8-byte stored-hash `SpineTable`** with zero-rehash growth, 4× small-table growth below `1 << 20`, inline `u32` equality loops, and short-circuited `is_open()` scans (`src/tables.rs`, `src/eval.rs`).
- **Zero-allocation, SipHash-free flat `AlphaCache`** with open-addressing `SpineSlot` tables and recursion-safe `key_stack` (`src/alpha.rs`, `src/env.rs`).
- **Fused shift-bitfield extraction** (`Nat.land` / `Nat.mod` over `Nat.shiftRight`) and slab `BigNatArena` with O(1) limb-sampled hashing (`src/reduce.rs`, `src/bignat.rs`).
- **Syntactic `mentions_rec`** with a 256-slot stack direct-mapped cache and lazy `HashSet` spill (`src/inductive.rs`).
- **Module-scale guided chunked parallel verification (`-j N`)** with immutable `Arc<SharedEnv>`, per-declaration topological visibility stamps (`d.seq < cur_seq`), and L3-bounded per-worker arena retention (`src/env.rs`, `src/decl.rs`).
