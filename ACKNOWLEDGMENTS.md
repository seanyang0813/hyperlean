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

### 6. slean & lean-bench
- **Repositories**: https://github.com/vjeux/slean, https://github.com/vjeux/lean-bench (author: vjeux)
- **License**: Apache-2.0
- **Influence**:
  - Rust NbE kernel architecture insights, `lean-bench` real-world kernel stress suites (`big-proof`, `bv-lrat`, `bv-sat`, `grind`, `kernel-reduce`, `recursion-match`, `simp`, `structures`), and transparent huge page (`MADV_HUGEPAGE`) benchmarking (leading to Phase-2-gated interior 2 MiB `ThpAlloc` hints in `src/main.rs`/`src/sys.rs`, capped at `32 MiB` for `-j 1` to avoid compaction stalls and `128 MiB` for `-j N` worker arenas).

### 7. Daniel Lemire — SWAR Decimal Integer Parsing
- **Reference**: Daniel Lemire, *"SWAR explained: parsing eight digits"*, January 2022, https://lemire.me/blog/2022/01/21/swar-explained-parsing-eight-digits/
- **Influence**:
  - The 3-multiply SWAR digit conversion (`swar_digits`) and 8-byte ASCII digit boundary detection (`fast_u32` / `fast_u64`) used in `src/reader.rs`.

## Academic Literature

### 8. Graham (1969) & Hummel, Schonberg & Flynn (CACM 1992) — Proof-Carrying Reverse-Tail LPT + Factoring
- **References**:
  - Ronald L. Graham, *"Bounds on Multiprocessing Timing Anomalies"*, SIAM J. Applied Mathematics 17(2), March 1969, pp. 416–429.
  - Susan Flynn Hummel, Edith Schonberg, and Lawrence E. Flynn, *"Factoring: A Method for Scheduling Parallel Loops"*, Communications of the ACM 35(8), August 1992, pp. 90–101.
- **Influence**:
  - Two-stage parallel declaration scheduling in `src/decl.rs`: Stage B warms library caches with strictly forward Factoring (`(rem / (nthreads * 16)).clamp(1, 512)`) over `0..bulk_end`, and when Phase 1 certifies `has_forward_const == false` (every `Const`, `Proj`, and `NatLit`/`StrLit` dependency resolved prior to any deferred declaration), Stage A drains the final user-module tail (`total-1 .. bulk_end`) one-by-one in Reverse-Tail LPT order without cache flushes so heavy top-level theorems balance evenly across workers without single-core tail stragglers.

### 9. Grégoire & Leroy (ICFP 2002) — Compiled Strong Reduction
- **Reference**: Benjamin Grégoire and Xavier Leroy, *"A Compiled Implementation of Strong Reduction"*, Proc. 7th ACM SIGPLAN International Conference on Functional Programming (ICFP 2002), pp. 235–246.
- **Influence**:
  - Compiling derived-rule reduction templates into flat post-order DAG bytecode (`TemplateOp` in `src/env.rs` and `src/derive.rs`) with deduplicated `EnvId` construction and direct `ConstApp -> mk_app_from_stack`, replacing recursive template tree interpretation.

### 10. Filliâtre & Conchon (ML Workshop 2006) — Hash-Consing with Stored Hashes
- **Reference**: Jean-Christophe Filliâtre and Sylvain Conchon, *"Type-Safe Modular Hash-Consing"*, Proc. ACM SIGPLAN Workshop on ML (2006), §2.1.
- **Influence**:
  - Storing the mixed 32-bit hash in `SpineSlot.tag` so `SpineTable::grow` (`src/tables.rs`, `src/eval.rs`) and `AlphaCache` (`src/alpha.rs`) reinsert entries directly on table growth without recomputing hashes or dereferencing `store.recs`/`store.args`.

### 11. Maranget (ML Workshop 2008) & Boespflug (PADL 2010) — Decision Trees & Conversion by Evaluation
- **References**:
  - Luc Maranget, *"Compiling Pattern Matching to Good Decision Trees"*, Proc. ACM SIGPLAN Workshop on ML (2008), pp. 35–46.
  - Mathieu Boespflug, *"Conversion by Evaluation"*, Practical Aspects of Declarative Languages (PADL 2010), LNCS 5937, pp. 58–72 (§3.1 *"Minimizing closures"*, §3.2 compiled algebraic pattern matching).
- **Influence**:
  - Uncurried multi-argument `Pi`-telescope fusion in `proj_type` and `value_type_miss(ValKind::App)` (`src/infer.rs`) to avoid allocating intermediate binder closures.
  - Extending symbolic decision-tree splitting (`find_blocker` in `src/derive.rs`) through monomorphic `Proj` structure blockers (`Fin`, `BitVec`, `UInt64`, etc.).

### 12. Courant & Leroy (POPL 2026) — Lazy, Concurrent Convertibility Checking
- **Reference**: Nathanaël Courant and Xavier Leroy, *"A Lazy, Concurrent Convertibility Checker"*, Proc. ACM Program. Lang. 10 (POPL 2026), arXiv:2510.18418v2, §2.
- **Influence**:
  - O(1) zero-reduction canonical non-`Prop` constructor-mismatch rejection (`definitely_distinct_canonical` / `has_distinct_canonical_arg` in `probe_same_head`, `src/conv.rs`, backed by `CtorMeta::non_prop` in `src/ast.rs` / `src/inductive.rs`).
  - Right-to-left syntactic comparison in `same_spine` (`src/conv.rs`) so discriminating payload arguments fail fast before shared type/instance parameters.

### 13. Carneiro (TYPES 2025) — Lean4Lean Typing Regularity
- **Reference**: Mario Carneiro, *"Lean4Lean: Verifying a Typechecker for Lean, in Lean"*, TYPES 2025, arXiv:2403.14064.
- **Influence**:
  - Preserving the dependent typing regularity invariant in `args_eq` (`src/conv.rs`): earlier dependent parameters must be checked left-to-right before `def_eq_lam`/`value_type` inspect later arguments, while zero-reduction canonical mismatch filtering (`has_distinct_canonical_arg`) and `same_spine` remain sound right-to-left.

### 14. Documented Negative Ablations (Ideas Prototyped & Rejected by Benchmarks)
- **Tarjan (1975) / Nelson & Oppen (1980) Union-Find**: Both dense (`Vec<ValId>`) and sparse (`UfTable`) equivalence classes were prototyped in `src/conv.rs`. Dense Union-Find saved `-0.21%` `Ir` on `Init` but regressed `reachability` by `+24M Ir` in `memset`, while sparse probing added `+117M Ir` on `Init`; `tables.verdicts` + `cached_whnf_equal` + `same_conv` already capture repeated conversion pairs at lower cost.
- **Cold-start Graham (1969) Heavy-Tail LPT before Stage B (`tail_cursor` + rewind flushes)**: Running top-level tail theorems first on cold caches before Stage B regressed `-j 2` wall time (`+0.36s` on `Init`, `+3.72s` on `Std`, `+1.39s` on `reachability`) due to duplicate library initialization and mandatory cache flushes. Flipping to Stage B (cache-warming Forward Factoring) first followed by flush-free Reverse-Tail LPT (enabled cleanly via Phase-1 `has_forward_const` tracking) eliminated the regression and brought `reachability -j 2` to `2.51s` (`1.08×` faster CPU than `slean`).
- **Two-stage pipelined & chunk-parallel NDJSON parsing (`RawRec` / `ParsedRec` channels)**: Copying intermediate records across cores and serially replaying IDs added cross-thread cache traffic (`std -j 2` regressed `+3.4s`) vs single-pass zero-copy SWAR parsing.

## Original Design Choices in `hyperlean`

Techniques introduced or refined specifically in `hyperlean` include:
- **Two-phase L3-resident checking (`defer_decls`) & bounded `recycle_capped`/`Store::clear_and_cap`**: Separates Phase-1 parsing (`free_phase1_maps()` + `munmap`) from Phase-2 checking across both `-j 1` (`1.2M` retention, `4–32 MiB` THP) and `-j N` (`800k` retention, `4–128 MiB` THP), dropping oversized buffers before reallocating and isolating Phase-1 `try_certify_def` inside `with_scratch` so `-j 1` achieves `1.220×` wall / `1.270×` CPU / `1.146×` Peak RSS across 20 corpora.
- **Cache-line `#[repr(C)]` `Kernel` layout** packing hot scalar fields at `disp8` offsets and boxing cold subsystems (`scratch_store`, `scratch_tables`, `alpha`, `derive`, `dep_windows`).
- **1-byte constant `head_class` dispatch** (`HC_INERT` / `HC_DEF` / `HC_REC` / `HC_NAT_ZERO` / `HC_NAT_SUCC` / `HC_NAT_OP`) in `src/env.rs`, `src/reduce.rs`, and `src/conv.rs` to short-circuit WHNF, unfolding, and `is_nat_op_app` conversion on inert heads without touching memo tables.
- **`unfold_step_resolved<ALLOW_REC_JUMP>`, stack-allocated `struct_eta`/`ctor_when_k`, and mutual `direct_rec_fields`** (`src/ast.rs`, `src/inductive.rs`, `src/reduce.rs`).
- **Compact `<=16B TemplateOp` bytecode with `u8` registers, `self_head` TCO loops (`fire_rule`), and `App(Proj)` blocker unwrapping** (`src/env.rs`, `src/derive.rs`).
- **Zero-allocation `AlphaCache` with adaptive hit-rate circuit breaker** (`src/alpha.rs`, `src/env.rs`).
- **Packed 16-byte `Node` with `support_sat: u8`** (`src/ast.rs`, `src/env.rs`) eliminating a separate `fact_supports: Vec<u32>` array while preserving arbitrary-depth exactness via a sparse `deep_supports` fallback for `support >= 255`.
- **Single-probe `enter_or_mark_cold_pi`** (`src/infer.rs`) fusing cold `Pi`-spine detection, warm `tables.insts` hits, and binder instantiation into one lookup.
- **O(N) skip-checkpointed `reduce_succ`** with zero-allocation stuck-chain memoization in `src/reduce.rs`.
- **Two-array 16-byte SoA `Store`** (`recs` + `memos`) with single-capacity-check paired allocation (`src/value.rs`) and paired `nodes`/`fact_masks` insertion (`src/env.rs`).
- **8-byte stored-hash `SpineTable`** with zero-rehash growth, 4× small-table growth below `1 << 20`, inline `u32` equality loops, and short-circuited `is_open()` scans (`src/tables.rs`, `src/eval.rs`).
- **Fused shift-bitfield extraction & power-of-2 `BigNat` `div`/`mod`** (`src/reduce.rs`, `src/bignat.rs`) plus `#[inline(never)] try_fold_u64_nat_op` (`src/eval.rs`).
- **Outlined SWAR NDJSON parser & streaming `MADV_DONTNEED` eviction** (`src/reader.rs`, `src/main.rs`), shrinking `parse_bytes_stream` code size by `-75%` while evicting mapped pages every 32 MiB.
- **Proof-carrying `has_forward_const` Forward Factoring + Reverse-Tail LPT parallel verification (`-j N`)** (`src/decl.rs`, `src/env.rs`, `src/level.rs`) with `LevelStore::clone_for_worker()`, `CtorMeta::non_prop`/Sort-var proof irrelevance (`src/conv.rs`), syntactic `mentions_rec` (`src/inductive.rs`), and deterministic file-order first-error reporting (`earliest_reject_seq`).
