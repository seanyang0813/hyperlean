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
  - Rust NbE kernel architecture insights, `lean-bench` real-world kernel stress suites (`big-proof`, `bv-lrat`, `bv-sat`, `grind`, `kernel-reduce`, `recursion-match`, `simp`, `structures`), and transparent huge page (`MADV_HUGEPAGE`) benchmarking (leading to our multi-thread-gated interior 2 MiB `ThpAlloc` in `src/main.rs`, which avoids Linux `defrag=madvise` compaction stalls on multi-GB `-j 1` tables while delivering full 2 MiB dTLB wins on compact `-j N` worker arenas).

### 7. Daniel Lemire — SWAR Decimal Integer Parsing
- **Reference**: Daniel Lemire, *"SWAR explained: parsing eight digits"*, January 2022, https://lemire.me/blog/2022/01/21/swar-explained-parsing-eight-digits/
- **Influence**:
  - The 3-multiply SWAR digit conversion (`swar_digits`) and 8-byte ASCII digit boundary detection (`fast_u32` / `fast_u64`) used in `src/reader.rs`.

## Academic Literature

### 8. Hummel, Schonberg & Flynn (CACM 1992) — Factoring Parallel Loop Scheduling
- **Reference**: Susan Flynn Hummel, Edith Schonberg, and Lawrence E. Flynn, *"Factoring: A Method for Scheduling Parallel Loops"*, Communications of the ACM 35(8), August 1992, pp. 90–101.
- **Influence**:
  - Dynamic chunking with a fine-grained single-declaration tail (`chunk = if rem <= nthreads * 128 { 1 } else { (rem / (nthreads * 12)).clamp(1, 512) }` in `src/decl.rs`), preserving module-scale cross-declaration cache locality early while eliminating tail stragglers near top-level target theorems.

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
- **Graham (1969) Heavy-Tail LPT (`tail_cursor` + `reset_for_seq_rewind`)**: Starting workers `1..N` on top-level tail theorems at `t = 0` regressed `-j 2` wall time (`+0.36s` on `Init`, `+3.72s` on `Std`, `+1.39s` on `reachability`) because checking final theorems on cold caches duplicated `Init`/`Std` type evaluation and threw away the warm cache on rewind. Forward factoring with fine-tail (`chunk = 1`) outperformed it across every corpus.
- **Two-stage pipelined NDJSON parsing (`RawRec` channel)**: Copying ~705 MB of intermediate records across cores lost `+0.1–0.4s` vs single-pass zero-copy SWAR parsing (~490 MB/s).
- **Bypassing `tables.insts` for `Const` telescopes in `infer_spine` & `TermTag::Sort` fast-path in `eval_with_node`**: Regressed `Init` `callgrind Ir` (`+248M` / `+173M`) due to lost warm `insts` memo reuse and extra hot-loop branch overhead.

## Original Design Choices in `hyperlean`

Techniques introduced or refined specifically in `hyperlean` include:
- **1-byte constant `head_class` dispatch** (`HC_INERT` / `HC_DEF` / `HC_REC` / `HC_NAT_ZERO` / `HC_NAT_SUCC` / `HC_NAT_OP`) in `src/env.rs` and `src/reduce.rs` to short-circuit WHNF and `whnf_core` on inert heads without touching memo tables.
- **Packed 16-byte `Node` with `support_sat: u8`** (`src/ast.rs`, `src/env.rs`) eliminating a separate `fact_supports: Vec<u32>` array (cutting `-j 2` RSS by 50–113 MB) while preserving arbitrary-depth exactness via a sparse `deep_supports` fallback for `support >= 255`.
- **Single-probe `enter_or_mark_cold_pi`** (`src/infer.rs`) fusing cold `Pi`-spine detection, warm `tables.insts` hits, and binder instantiation into one lookup.
- **O(N) skip-checkpointed `reduce_succ`** with zero-allocation stuck-chain memoization in `src/reduce.rs`.
- **Two-array 16-byte SoA `Store`** (`recs` + `memos`) with single-capacity-check paired allocation (`src/value.rs`) and paired `nodes`/`fact_masks` insertion (`src/env.rs`).
- **8-byte stored-hash `SpineTable`** with zero-rehash growth, 4× small-table growth below `1 << 20`, inline `u32` equality loops, and short-circuited `is_open()` scans (`src/tables.rs`, `src/eval.rs`).
- **Zero-allocation, SipHash-free flat `AlphaCache`** with open-addressing `SpineSlot` tables, reusable build scratch buffers, and recursion-safe `key_stack` (`src/alpha.rs`, `src/env.rs`).
- **Fused shift-bitfield extraction** (`Nat.land` / `Nat.mod` over `Nat.shiftRight`) and slab `BigNatArena` with O(1) limb-sampled hashing (`src/reduce.rs`, `src/bignat.rs`).
- **Streaming `MADV_DONTNEED` `mmap` eviction + pre-Phase-2 `munmap`** (`src/reader.rs`, `src/main.rs`) and **multi-thread-gated interior 2 MiB `ThpAlloc`** (`src/main.rs`), cutting `-j 2` RSS by ~50% while beating `slean-kcheck` on `-j 2` CPU geomean.
- **Syntactic `mentions_rec`** with a 256-slot stack direct-mapped cache and lazy `HashSet` spill (`src/inductive.rs`).
- **Fine-tail factored parallel verification (`-j N`)** with immutable `Arc<SharedEnv>`, per-declaration topological visibility stamps (`d.seq < cur_seq`), and L3-bounded per-worker arena retention (`src/env.rs`, `src/decl.rs`).
