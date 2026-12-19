# `hyperlean` Optimization Guide, Profiling Findings & Engineering Lessons

This document summarizes the architectural innovations, low-level performance tricks, profiling discoveries, and **negative ablations** behind `hyperlean`—plus how we guard against benchmark overfitting using random public Lean 4 snapshots.

---

## 1. Core Engineering Lessons (What Profiling Taught Us)

Before listing individual tricks, five empirical lessons shaped almost every real speedup in `hyperlean`:

1. **Use deterministic `callgrind Ir` alongside wall-clock benchmarks.**
   Shared cloud VMs exhibit ±5–15% wall-clock jitter from noisy neighbors and page-cache warmth. Every single-threaded algorithmic change in `hyperlean` was validated against deterministic Valgrind Callgrind retired instruction counts (`Ir`) on `init.ndjson` and `reachability.ndjson` (and `std.ndjson`), which immediately exposed regressions that wall-clock noise would have hidden (e.g., `+56M Ir` from outlining `follow_pis`, `+95M Ir` from an incremental ASCII ID counter in `fast_app_run`).
2. **Never let hash tables grow mid-cycle when using bounded retention.**
   In `Tables::reserve_for_worker` / `Tables::clear_and_cap` (`src/value.rs`), each durable table has a power-of-two capacity and load-factor grow threshold (`75%` for `Memo64`, `67%` for `Memo96`/`SpineTable`). When we tightened `envs_cap` too aggressively (`(ret * 11) / 20`), `envs` overflowed mid-cycle, triggered a 4× reallocation (`32 MiB`), and then `recycle_capped` dropped (`munmap`) and re-allocated (`mmap` + page faults) on every reset—adding `+1.3s` of kernel `sys` time on `Std`! Matching the retention trigger (`1.55M` for `-j 1`, `900k` for `-j N`) strictly *below* the grow thresholds of the existing power-of-two allocation (`(ret * 2) / 3` for `envs`, `ret / 2` for `spines`) eliminated mid-cycle reallocations completely and cut default-retention `init.ndjson` instructions by **`-15.53%`** (`14.378G -> 12.146G Ir`) with zero extra RAM.
3. **Cap Linux Transparent Huge Pages (`MADV_HUGEPAGE`) at `32 MiB` and gate strictly to Phase 2.**
   Enabling `MADV_HUGEPAGE` globally or up to `128 MiB` caused synchronous Linux THP compaction stalls (`+1.0–1.4s sys` time) on 1 GB+ Mathlib exports. Gating `ThpAlloc` strictly to Phase 2 and capping `THP_MAX_SIZE_SINGLE` and `THP_MAX_SIZE_PARALLEL` at `32 MiB` (`src/sys.rs`) captures TLB wins on `4–32 MiB` worker tables without triggering compaction stalls.
4. **Separate cold/error code from hot loops—but respect PGO on hot sub-loops.**
   Outlining rarely taken paths (`parse_bytes_stream` sparse/error paths, `fast_app_run_fallback`, `record_app_deep_support`, `try_fold_u64_nat_op`) and boxing cold subsystems in `#[repr(C)] Kernel` (`scratch_store`, `scratch_tables`, `alpha`, `derive`, `dep_windows`) keeps hot code in L1i (`32 KiB`) and hot fields within `disp8` offsets. Conversely, forcing `#[inline(never)]` on a hot sub-loop (`follow_pis`) regressed `init` by `+56M Ir` because PGO had already chosen the right inline boundary.
5. **Validate on unseen public Lean 4 proofs to prevent overfitting (`scripts/sample-public-bench.py`).**
   Testing on 5 randomly sampled, Mathlib-backed `openai/math` proofs (`0.74–1.39 GB` each, 170k–270k declarations) caught two real-world bottlenecks that smaller `Init`/`Std` runs masked:
   - Calling `with_scratch(|k| k.try_certify_def(...))` unconditionally on every Phase-1 `Def` swapped 21 hash tables (~1.6 KB) ~40,000 times per Mathlib file even though only ~17 names (`Nat.<op>`, `ite`) can ever certify.
   - `128 MiB` parallel THP hints inflated kernel `sys` time on 1 GB+ files (`+0.7–1.2s`).
   - Also watch for a subtle local-testing footgun: running `cargo test --release` without `RUSTFLAGS="-C target-cpu=native -C profile-use=..."` overwrites `target/release/hyperlean` with a non-PGO, non-SIMD binary. Always rebuild via `scripts/build-pgo.sh` (and verify `crc32`/`vpcmpeqd`/`shrx` via `objdump`) before benchmarking!

---

## 2. Measured Impact Matrix (Ranked by Magnitude)

To help others prioritize what actually moves the needle when building a fast dependent type checker, below are the **measured** impact tiers from `hyperlean`'s git history and deterministic Callgrind ablations (clearly separating single-trick ablations from grouped wave/commit wins):

### Tier 1 — Algorithmic & Architecture Leaps (`2×` to `20,000×` on targeted workloads)

| Trick / Architecture | Measured Win | Scope |
| --- | --- | --- |
| **Core NbE + hash-consed 16B SoA store + `ScopeWindow` bitmask agreement + 1-byte `head_class` + `Pi`-telescope fusion** (`df876f8`, `3b96fef`, `d6900f0`) | **`~26×–42×` fewer `Ir`** vs official Lean 4 C++ kernel (`init`, `std`, `reachability`) | All workloads |
| **Split `unfold_step_resolved<ALLOW_REC_JUMP>`** (`fffb5c1`) | **`8.4×` wall / `3.2×` RAM** on `bv-lrat` (`181.75s / 7.3 GB -> 21.69s / 2.3 GB`); **`1.43×`** on `big-proof` (`70.0s -> 49.0s`) | `bv_decide`, LRAT, lazy delta-height conversion |
| **Compiled `<=16B TemplateOp` DAG bytecode + TCO (`fire_rule`) + SipHash-free `AlphaCache`** (`d6900f0`, `fdf1af6`) | **`~35.5%` of total `Ir`** removed on `reachability` (`20%` recursive template interpreter + `15.5%` `AlphaCache` SipHash/`malloc`) | `decide +kernel`, heavy kernel reduction |
| **Persistent Incremental Layer (`BLAKE3` `sig_hash`/`body_hash` early cutoff + `CheckAppend`)** (`aeb9311`) | **`27.5×`** on 1-thm `ReloadDiff` (`4403ms -> 160ms` on `reachability`); **`9,935×–21,777×`** on `CheckAppend` (`0.23–0.44ms`) | Interactive / AI proof loops |
| **Parallel Phase-2 (`Arc<SharedEnv>` + Forward Factoring + proof-carrying Reverse-Tail LPT)** (`1a25a69`, `fdf1af6`) | **`1.58×` wall speedup** on 2 vCPUs (`12.65s -> 8.01s` geomean across 25 corpora; up to `1.70×` on `init`/`std`) at `+10%` RSS | All `-j N` (`N > 1`) workloads |

### Tier 2 — Major Systems & Memory Wins (`10%–25%` across broad workloads)

| Trick | Measured Win | Scope |
| --- | --- | --- |
| **`Init`-only PGO + `-C target-cpu=native` (`AVX2`/`SSE4.2`/`BMI2`)** (`scripts/build-pgo.sh`) | **`~15%–25%` wall speedup** (enables `crc32` spine hashing, `vpcmpeqd` slice compare, `shrx` `agree_asm`, hot-path layout) | All workloads |
| **Zero-churn L3-matched bounded retention (`1.55M` `-j 1`, `900k` `-j N`) + drop-before-allocate `recycle_capped`** (`c372539`, Wave 4) | **`-15.53%` total `Ir`** on default `-j 1` `init` (`14.378G -> 12.146G Ir`, zero extra RAM); keeps geomean Peak RSS at **`426 MB` (`-j 1`) / `467 MB` (`-j 2`)** across 25 multi-hundred-MB corpora | All default runs, especially large libraries |
| **Two-phase `defer_decls` + `free_phase1_maps()` + `32 MiB` `MADV_DONTNEED` + packed 16B `Node` + `IndexedNameTable`** (`c372539`, `fdf1af6`) | **`>100–200 MB` Peak RSS saved** on large exports (`big-proof`, Mathlib) | Large (`>300 MB`) exports |
| **Phase-2 `32 MiB`-capped `ThpAlloc` (`MADV_HUGEPAGE`)** (`src/sys.rs`) | TLB wins on `4–32 MiB` tables while eliminating **`+0.7–1.2s sys`** Linux compaction stalls seen at `128 MiB` | Large exports & `-j N` |

### Tier 3 — Surgical Hot-Path Wins (`0.5%–2%` each; additive `-3.4%` to `-4.3%` `Ir` combined in Wave 1–5)

| Trick | Exact Measured Win (`Init`-only PGO Callgrind `Ir` / profile) | Scope |
| --- | --- | --- |
| **Zero-`val_stack` `mk_app1` (`slen == 1`) + `apply1` `Const`/`Lam` shortcut** | **`-135M Ir` (`-1.4%`)** on `init` (`30M`); **`-105M Ir` (`-1.9%`)** on `reachability` | All NbE evaluation |
| **Zero-`val_stack` `mk_app2` (`slen == 2`) + zero-`expr_stack` 1-step `infer_spine`** | **`-112M Ir` (`-1.2%`)** on `init` (`30M`); **`-94M Ir` (`-1.7%`)** on `reachability` | All NbE evaluation & inference |
| **Register-hoisted dense `fast_app_run` + cold helper outlining** | **`-119M Ir` (`-9.8%` inside `fast_app_run`, `-1.2%` total `init`)**; code size `1,522 -> 695` insns | Phase-1 parsing (75–80% of all NDJSON lines) |
| **Walk-first exact-`fact_mask` `unfold_plain`** | **`-38M Ir`** across `unfold_step` (`-8.2M`), `fire_rule` (`-22.5M`), `whnf_slow`/`def_eq_slow` (`-7.7M`) on `init`; **`-10M Ir`** on `reachability` | Delta unfolding, projections, coercions |
| **Closed-env `is_open()` scan skip + `eq_val_slices` `len == 1, 2` + `infer_spine` `Bound` bypass / `expect_pi_rec` + `def_eq` load trimming** | Combined with `fast_app_run` in Wave 1+2: **`-93M Ir` (`-0.94%`)** on `init` (`30M`), **`-36M Ir` (`-0.64%`)** on `reachability` | General spine/conversion hot paths |
| **O(1) `is_certifiable_def_name` Phase-1 guard** | Eliminates **~40,000 wasted 21-table `with_scratch` swaps** per Mathlib export | Large Mathlib Phase 1 |
| **Cold-path outlining in `parse_bytes_stream` + `#[repr(C)]` `Kernel` layout + `#[inline(never)] try_fold_u64_nat_op`** (`fdf1af6`) | **`-75%` `parse_bytes_stream` code size**; improved L1i hit rate & `disp8` addressing | General hot paths |
| **WHNF alias preservation in iterative `reduce_nat_binop`/`proj_core` + `MaybeUninit` `fire_rule` registers** (Phase A2) | Fixed **`+9.425G Ir` (`-44.5%`)** memoization regression (`21.164G -> 11.740G Ir` on `init`; `differential_inc` `9.44s -> 1.94s`) | Iterative stack-safe WHNF & derived rules |
| **Extended `fast_app_run` (`app` + `lam` + `forallE`) + 8B `SpineSlot` `NamePool` + `64 MiB` windowed parallel NDJSON parser** (Phase B1–B4) | **`-56M Ir`** single-thread (`11.740G -> 11.684G Ir`, `fast_ie_first -95%`); **`-15.1% to -18.5%`** Phase-1 wall time at `-j 2` (`81–86 MB/s` across `init`/`std`/`con-leche`/`lake`/`grind`/OpenAI Math) with bounded RSS (`+4–28 MB`) | Phase-1 NDJSON parsing (`-j 1` & `-j N`) |
| **Static `sort_class` Prop-stratification + zero-fuel E-graph `args_uf_congruent`/`cached_whnf_congruent` + `Annot`/monomorphic `Const` bidirectional shortcut** (Phase C1–C3) | **`-79M Ir` (`-0.68%`)** on `init` (`11.684G -> 11.605G Ir`, new record: `1.93s` Arena virtual time, **`÷34.7`** vs Lean 4 C++) | Conversion, `is_prop`, proof-irrelevance, `check_lambda` |

---

## 3. Optimization Catalog (By Subsystem)

### A. Single-Thread NbE Evaluator & Value Store (`src/eval.rs`, `src/value.rs`, `src/tables.rs`, `src/env.rs`)

| Optimization | Where | Why It Works |
| --- | --- | --- |
| **Zero-`val_stack` `mk_app1` / `mk_app2` + `slen == 1, 2`** | [`eval_spine`](src/eval.rs), [`mk_app1`](src/eval.rs), [`mk_app2`](src/eval.rs), [`apply1`](src/eval.rs) | 1- and 2-arg applications account for the majority of Lean `App` spines. Bypassing `val_stack` reserve/store/load/truncate, `copy_nonoverlapping`, and generic slice equality with exact bit-for-bit SSE4.2 `crc32` hashes (`hash_spine1`/`hash_spine2`) and single `u32`/`u64` comparisons cut `reachability` by `-4.34% Ir` and `init` by `-3.37% Ir` (combined with Wave 1–5). |
| **Closed-env `is_open()` scan skip** | [`eval_spine`](src/eval.rs), [`mk_app_from_stack_inner`](src/eval.rs) | `META_OPEN` only originates from binder `Var`s in `env`. When `!env_is_open(env)` and head is a `Const`, every evaluated argument is guaranteed closed, skipping the entire backward `store.rec(arg).is_open()` loop on `SpineTable` misses. |
| **Short-spine fast paths in `eq_val_slices`** | [`eq_val_slices`](src/eval.rs) | Checks `len == 1` (`*a == *b`) and `len == 2` (unaligned `u64` compare) before AVX2/SSE2 vector branches, eliminating branch mispredictions on short spines. |
| **Two-array 16B SoA `Store` (`ValRec` + `ValMemo`)** | [`Store`](src/value.rs) | Packs 4 `ValRec`s (16B each) per 64B cache line for structural traversals while separating mutable memo fields (`whnf`, `core`, `ty`, `unfold`) into a parallel 16B `ValMemo` array so `push_val` touches only 2 `Vec`s instead of 5. |
| **8B stored-hash `SpineTable` & `NamePool` (Filliâtre & Conchon 2006)** | [`SpineTable`](src/tables.rs), [`NamePool`](src/name.rs) | Packs `(tag: u32, val: u32)` (8 entries/cache line). On `grow()`, entries reinsert directly from `slot.tag` without recomputing hashes or dereferencing `store.recs`/`store.args`/name payloads; tables `< 1 << 20` grow 4× to halve resize passes. |
| **Skip-2 environments & BMI2 `agree_asm`** | [`EnvRec`](src/value.rs), [`agree_asm`](src/eval.rs) | 16B `EnvRec` stores `skip = tail.tail` (2 de Bruijn steps per hop). On `x86_64+bmi2`, a branchless `cmove` + `shrx` loop eliminates branch mispredictions on mixed 64-bit dependency masks (`ScopeWindow` agreeing-environment cache). |
| **`#[repr(C)]` cache-line `Kernel` layout** | [`Kernel`](src/env.rs) | Packs hot scalars (`fuel`, `probe_fuel`, `depth`, `cur_seq`, `decl_epoch`, flags) into offsets `0..64` (`disp8` x86-64 addressing) and boxes cold subsystems (`scratch_store`, `scratch_tables`, `alpha`, `derive`, `dep_windows`). |
| **Canonical binder identity + L1 history** | [`binder_local_with_let`](src/eval.rs) | Keys binders by `(dom, let_val_opt, same_key_local_depth)` so caches hit across declarations regardless of outer depth, fronted by a 256-slot `dom & 255` L1 table for the common `(dom, 0, 0)` case. |

### B. Bidirectional Type Inference (`src/infer.rs`)

| Optimization | Where | Why It Works |
| --- | --- | --- |
| **Zero-`expr_stack` 1-step `infer_spine`** | [`infer_spine`](src/infer.rs) | Handles 1-arg applications and `uses >= 2` shared partial-application steps directly in registers without pushing/reloading/truncating `expr_stack` or checking `follow_pis`. |
| **Zero-probe `Bound` Pi-body bypass & `expect_pi_rec`** | [`infer_spine`](src/infer.rs), [`expect_pi_rec`](src/infer.rs) | Returns `(ValId, ValRec)` from `expect_pi_rec` to avoid double-loading `store.recs`, and resolves `!r.is_typed() && body.tag == TermTag::Bound` (`∀ α, α` / projection codomains) directly without hashing, probing, or polluting `tables.insts`. |
| **Single-probe `enter_or_mark_cold_pi` + `follow_pis`** | [`enter_or_mark_cold_pi`](src/infer.rs), [`follow_pis`](src/infer.rs) | Fuses cold-`Pi` detection and warm `tables.insts` lookup into one probe, avoiding intermediate `Pi` closures on first-visit multi-argument telescopes while keeping warm prefixes cached. |
| **Bidirectional `Annot` peeling & monomorphic `Const` domain shortcut** | [`check_arg_type`](src/infer.rs), [`check_lambda`](src/infer.rs), [`check_value_against_type_fast`](src/decl.rs) | Peels `TermTag::Annot` metadata wrappers before dispatching to `check_lambda` and reuses verified monomorphic `Const` domains (`params_id == 0`) directly without re-running `sort_of` + `eval`. |
| **Uncurried `Pi`-telescope fusion (Boespflug 2010)** | [`proj_type`](src/infer.rs), [`value_type_miss`](src/infer.rs) | Consumes consecutive AST `Pi` binders directly against constructor parameters and application spine arguments without allocating intermediate `Binder` closures. |
| **Shared partial-app stopping & unused-arg skipping** | [`infer_spine`](src/infer.rs), [`spine_arg`](src/infer.rs) | Stops spine unwinding at `uses >= 2` so shared partial applications are inferred once; passes `VAL_UNUSED` whenever `!body.reads_zero()`. |

### C. Reduction, Compiled Derived Rules & Conversion (`src/reduce.rs`, `src/derive.rs`, `src/conv.rs`, `src/bignat.rs`)

| Optimization | Where | Why It Works |
| --- | --- | --- |
| **Walk-first exact-`fact_mask` `unfold_plain`** | [`unfold_plain`](src/reduce.rs) | Peels leading `Lam`s *before* touching `tables.envs`: `Bound` bodies (`id`, `const`, typeclass/coercion wrappers) return the argument in O(1) with zero env allocation; closed bodies skip `push_env`; open bodies push only the exact `fact_mask(body)` live suffix (dropping type/proof params used only in intermediate lambda domains), boosting `tables.evals` sharing and cutting `fire_rule`/`unfold_step` instructions. |
| **1-byte `head_class` & `sort_class` O(1) dispatch** | [`head_class`](src/env.rs), [`sort_class`](src/env.rs), [`is_prop`](src/infer.rs), [`definitely_non_proof`](src/conv.rs) | Classifies constants into `HC_*` (WHNF dispatch) and `SC_* \| arity` (static Prop-stratification) so inert heads bypass unfolding and `is_prop` / `definitely_non_proof` resolve in 1 byte load without walking `d.ty` or calling `value_type`. |
| **WHNF alias preservation in iterative `reduce_nat_binop` & `proj_core`** | [`reduce_nat_binop`](src/reduce.rs), [`proj_core`](src/reduce.rs) | Preserves intermediate WHNF aliases (`nat_aliases`, `proj_aliases`) when pausing `whnf_loop` at uncached children so `HAdd.hAdd`/typeclass projections stay memoized in `store.whnf` (avoiding a `+9.4G Ir` re-reduction regression). |
| **Split `unfold_step_resolved<ALLOW_REC_JUMP>`** | [`unfold_step_resolved`](src/reduce.rs) | Fires derived rules eagerly in WHNF (`ALLOW_REC_JUMP = true`), but blocks derived-rule jumps directly into `HC_REC` during lazy delta-height conversion (`ALLOW_REC_JUMP = false`)—eliminating the `bv-lrat` `181.7s -> 21.7s` blowup where `BoolExpr.eval` bypassed `Bool.not` into unary `Nat.add`. |
| **Compiled `<=16B TemplateOp` DAG bytecode + TCO + `MaybeUninit` registers** | [`TemplateOp`](src/env.rs), [`fire_rule`](src/derive.rs) | Compiles hot recursive definitions into flat post-order DAG bytecode with `u8` registers (`MaybeUninit<u32>` avoiding 640B per-call `memset`), `self_head` tail-call loops (`'tco`, Grégoire & Leroy ICFP 2002), and nested `App(Proj)` blocker splitting (Maranget 2008). |
| **O(N) skip-checkpointed `reduce_succ` & `BigNat` slabs** | [`reduce_succ`](src/reduce.rs), [`BigNatArena`](src/value.rs), [`BigNat`](src/bignat.rs) | Iterative `Nat.succ` reduction with 32-step skip checkpoints, slab-allocated multi-limb `BigNat`s with O(1) limb-sampled hashing, power-of-2 `div`/`mod`, fused `shiftRight`+`land`/`mod` bitfield extraction, and `#[inline(never)] try_fold_u64_nat_op`. |
| **Union-Find E-graph congruence + O(1) `decl_epoch` negative verdicts** | [`def_eq`](src/conv.rs), [`def_eq_slow`](src/conv.rs), [`probe_same_head`](src/conv.rs) | Positive equalities merge in `Store::uf_parent` (including proven-equal lambdas) for O(α(n)) transitivity and zero-fuel `args_uf_congruent` / multi-arg `cached_whnf_congruent` hits; negative verdicts store `decl_epoch` keyed on canonical E-class roots so they expire in O(1) per declaration; distinct non-`Prop` canonical constructors reject in O(1) (Courant & Leroy POPL 2026) while `args_eq` keeps left-to-right dependent regularity (Carneiro TYPES 2025). |
| **SipHash-free `AlphaCache` with hit-rate circuit breaker** | [`AlphaCache`](src/env.rs), [`src/alpha.rs`](src/alpha.rs) | Flat open-addressing alpha-shape memoization activated only on high-step declarations (`> 2M` steps) and automatically disabled if its probe hit rate stays low. |

### D. Phase-1 NDJSON Parser & Bounded Memory (`src/reader.rs`, `src/ast.rs`, `src/env.rs`, `src/decl.rs`, `src/sys.rs`)

| Optimization | Where | Why It Works |
| --- | --- | --- |
| **Register-hoisted dense `fast_app_run` (`app` + `lam` + `forallE`) + Lemire SWAR** | [`fast_app_run`](src/reader.rs), [`fast_u32`](src/reader.rs) | `app` (~80%) + `lam` (~10%) + `forallE` (~6%) account for ~95% of all NDJSON lines. In Cold Batch dense sequential mode, `fast_app_run` hoists `nodes`/`fact_masks` pointers, `len`, `cap`, and `next_raw` into registers, uses SSE2 + masked `u64` delimiters + 3-multiply Lemire SWAR integers, and outlines cold fallbacks (`fast_ie_first` dropped `-95%`). |
| **`64 MiB` windowed parallel NDJSON parser (`-j N`)** | [`try_parse_parallel_ndjson`](src/reader.rs) | For `-j N` (`N > 1`, files `>= 16 MiB`), processes the `mmap`'d input in `64 MiB` windows: Parallel Pass 1 parses lines into per-thread chunks -> Sequential Pass 2 commits nodes/decls while L3-hot -> immediate `MADV_DONTNEED` evicts the window. Cuts Phase-1 wall time by **`-15.1% to -18.5%`** at `-j 2` while capping `mmap` RSS at `<= 64 MiB` (only `+4–28 MB` Peak RSS over `-j 1`). |
| **O(1) `is_certifiable_def_name` Phase-1 filter** | [`is_certifiable_def_name`](src/primitives.rs), [`check_constant_fast`](src/decl.rs) | Only swaps `with_scratch` tables for `Nat.<op>` and top-level `ite`, avoiding ~40,000 full 21-table swaps per Mathlib export. |
| **Packed 16B `Node` (`support_sat: u8`) & `IndexedNameTable`** | [`Node`](src/ast.rs), [`IndexedNameTable`](src/ast.rs) | Packs `uses` and saturating `support_sat: u8` into 16B `Node` (spilling only `>= 255` depth to `deep_supports`), and stores sparse metadata (`RecInfo`/`StructInfo`/`CtorMeta`) via 4B dense index tables, saving >100 MB on large proofs. |
| **Streaming `MADV_DONTNEED` + `free_phase1_maps()`** | [`parse_bytes_stream`](src/reader.rs), [`finish_parallel_checks`](src/decl.rs) | Evicts parsed `mmap` pages every `32 MiB` (`64 MiB` in parallel mode), unmaps the file before Phase 2, frees Phase-1 export ID maps before spawning workers, and uses drop-before-allocate `recycle_capped` / `Store::clear_and_cap` with `32 MiB`-capped Phase-2 `ThpAlloc`. |

### E. Multi-Thread Parallelism & Persistent Incrementality (`src/decl.rs`, `src/inc/`)

| Optimization | Where | Why It Works |
| --- | --- | --- |
| **Proof-carrying Forward Factoring + Reverse-Tail LPT** | [`finish_parallel_checks`](src/decl.rs), [`note_deferred_decl_boundary`](src/env.rs) | Workers share read-only `Arc<SharedEnv>` and pre-shared `LevelStore::clone_for_worker()`. Stage B warms library caches with forward Factoring (`(rem / (nthreads * 16)).clamp(1, 512)`); when Phase 1 proves `has_forward_const == false`, Stage A drains the final user-module tail in reverse (`chunk = 1`) with zero cache flushes, eliminating single-core stragglers while preserving exact file-order first-error reporting (`earliest_reject_seq`). |
| **Zero-overhead two-layer incremental split** | [`src/inc/mod.rs`](src/inc/mod.rs), [`src/inc/hash.rs`](src/inc/hash.rs) | Cold Batch Core runs with `expr_intern = None` (zero incremental overhead). `hyperlean::inc` adds content-addressed `ExprInterner`/`LitPool` slabs, pure-Rust BLAKE3-256 `sig_hash`/`body_hash` early cutoff, anti-cheat axiom auditing (`audit.rs`), symbol indexing (`index.rs`), `ForkSnapshot`/`DropSnapshot` handles, parallel candidate-branch checking (`check_branches_parallel`), and the `hyperlean-rpc` daemon (`27.5×` on 1-thm `ReloadDiff`, `9,935×–21,777×` on `CheckAppend`). |

---

## 4. Documented Negative Ablations (What We Tested & Rejected)

Every entry below was prototyped, measured, and reverted or redesigned because data proved it harmful or non-net-positive:

| Experiment | Measured Outcome | Root Cause |
| --- | --- | --- |
| **Excluding lambdas from Union-Find `uf_union_into` in `def_eq_slow`** | **`+349M Ir` (`+3.0%`)** on `init` (`11.605G -> 11.954G Ir`), `+300M Ir` in `def_eq_slow` | Proven-equal lambdas occur heavily inside higher-order proof terms; excluding them from E-graph merging forced repeated full-body lambda re-checks. Keeping `uf_union_into` for proven-equal lambdas while guarding only *negative* verdicts with `!is_lam` restored the full win. |
| **Whole-file (unwindowed) parallel NDJSON parser** | **`+265 to +452 MB` Peak RSS spike** on `init`/`std`/`con-leche` | Faulting the entire `mmap`'d file in Pass 1 before calling `MADV_DONTNEED` kept the full input resident alongside `nodes`. Switching to `64 MiB` windowed waves kept the full `-15–18.5%` Phase-1 speedup while cutting the RSS overhead to `+4–28 MB`. |
| **Dropping intermediate WHNF aliases during iterative `reduce_nat_binop`/`proj_core`** | **`+9.17G Ir` (`+76%`)** regression on `init` (`11.994G -> 21.164G Ir`) | Truncating `val_stack` when pausing `whnf_loop` at uncached children discarded `HAdd.hAdd`/typeclass projection aliases before they were written to `store.whnf`. Preserving `nat_aliases`/`proj_aliases` cut `init` back to `11.740G Ir` (`-44.5%`). |
| **Cold-Start Reverse LPT before Stage B (`tail_cursor` + flushes)** | `+0.36s` `init`, `+3.72s` `std`, `+1.39s` `reachability` (`-j 2`) | Checking top-level theorems first on cold caches duplicated library warmup and forced cache flushes on rewind. Flipping to Stage B first + flush-free Stage A fixed it. |
| **Chunk-parallel Phase-1 `ParsedRec` pre-parser (first prototype)** | `+3.4s` regression on `std -j 2` | Heavy cross-thread boxed `JsonVal` copying and serial ID replay caused cache-coherence traffic worse than single-pass SWAR parsing. Compact stack-value line parsing in `64 MiB` windows solved this cleanly. |
| **Bypassing `tables.insts` for `Const` telescopes** | Regressed `init` & `std` | Repeated partial prefixes (e.g., `Eq Nat`) rely on warm `tables.insts` hits; only first-visit cold telescopes should fuse via `follow_pis`. |
| **Outlining `follow_pis` (`#[inline(never)]`)** | `+55.9M Ir` on `init` (`9.767G -> 9.823G`) | Call/save/restore overhead on frequent multi-arg spines outweighed the `-31%` reduction in `infer_spine` code size. |
| **Incremental ASCII `ie` counter in `fast_app_run`** | `+95.0M Ir` on `init` (`+57M` carry + `+38M` loop spills) | Short runs of 2–5 `app` lines paid `encode_ascii_u32` setup division on every entry plus 4 extra live registers causing stack spills. |
| **Tightening `envs_cap` from `2/3` to `11/20` of `ret`** | `+1.30s sys` on `std -j 1`, `+1.06s sys` on `std -j 2` | `envs` hit its 75% grow threshold before `retained()` hit `ret`, causing 4× reallocs followed by `recycle_capped` `munmap`/`mmap` thrashing on every reset. |
| **`128 MiB` parallel THP hint (`THP_MAX_SIZE_PARALLEL`)** | `+0.7–1.2s sys` on 1 GB+ Mathlib exports | Large parallel allocations triggered synchronous Linux THP compaction stalls; capping at `32 MiB` keeps TLB wins without compaction spikes. |

---

## 5. Anti-Overfitting Validation Workflow

In addition to the 239-test Lean Kernel Arena suite and our 20-corpus local benchmark pool (`benchmarks/README.md`), [`scripts/sample-public-bench.py`](scripts/sample-public-bench.py) polls **random, unseen Lean 4 proofs** directly from public repositories (default: [`openai/math`](https://github.com/openai/math), 211,579 Lean files across 35 mathematical domains) via a blobless sparse clone, resolves local `OAI.*` closures, compiles against precompiled Mathlib `.olean` caches, exports `lean4export 3.1.0` NDJSON into a seed-stamped local snapshot directory (never committed to git), and benchmarks `hyperlean` (optionally alongside any reference external checker binary).

```bash
# 1. Poll a fresh random seed of unseen public Lean proofs and export a local snapshot
python3 scripts/sample-public-bench.py \
  --seed 20261218 \
  --count 4 \
  --max-mb 1400 \
  --snapshot-dir /path/to/local/snapshots/openai-math-seed20261218 \
  --lean4export /path/to/lean4export \
  --oai-ws /path/to/oai-ws \
  --jobs 1 2

# 2. Re-benchmark an existing snapshot after kernel changes (zero re-exporting)
python3 scripts/sample-public-bench.py \
  --bench-only \
  --snapshot-dir /path/to/local/snapshots/openai-math-seed20261217 \
  --hyperlean ./target/release/hyperlean \
  --jobs 1 2
```

### Reproducible Verification Checklist

```bash
# Always run quality/unit/differential checks FIRST (cargo test overwrites target/release/hyperlean!)
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test --release

# Rebuild the Init-only PGO native binary LAST before any benchmarking
PGO_CORPUS=/path/to/init.ndjson bash scripts/build-pgo.sh

# Verify native SIMD/BMI2 codegen is active
objdump -d --demangle target/release/hyperlean | grep -E "crc32|vpcmpeq|shrx" | head -n 5

# Measure exact deterministic single-thread Ir (zero VM jitter)
HYPERLEAN_RETENTION=30000000 valgrind --tool=callgrind target/release/hyperlean -j 1 /path/to/init.ndjson
valgrind --tool=callgrind target/release/hyperlean -j 1 /path/to/init.ndjson
```
