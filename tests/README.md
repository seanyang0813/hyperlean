# `hyperlean` Verification & Reusable Kernel Spec Test Suite

This directory contains `hyperlean`'s standalone correctness, specification, and differential fuzz suites. Every test emits valid `lean4export` (`3.1.0`) NDJSON programmatically with zero external dependencies and can be exported in standard Lean Kernel Arena `good/` + `bad/` directory layout for **any** external Lean 4 checker to reuse.

## Running & Reusing the Suite

```bash
# Run all 25 unit, kernel-spec, and differential fuzz tests in release mode
# (Run BEFORE scripts/build-pgo.sh so cargo test does not overwrite the PGO binary)
cargo test --release

# Run only the 15 spec-by-spec Lean 4 kernel tests (< 0.2s)
cargo test --test kernel_spec

# Export all 25 good/ + bad/ (17 good + 8 bad) NDJSON 3.1.0 spec test cases for ANY external Lean 4 checker:
HYPERLEAN_DUMP_SPEC_DIR=/tmp/lean4-kernel-spec cargo test --test kernel_spec
# Produces:
#   /tmp/lean4-kernel-spec/good/*.ndjson  (expected exit code 0)
#   /tmp/lean4-kernel-spec/bad/*.ndjson   (expected exit code 1)

# Run hyperlean (or any other checker via --bin / --no-jobs-flag) over exported spec vectors:
python3 scripts/run-arena-tests.py --good-bad-dir /tmp/lean4-kernel-spec --jobs 1 2 4

# Download and run all 238 official Lean Kernel Arena tests across -j 1, 2, 4:
python3 scripts/run-arena-tests.py --tarball-url https://arena.lean-lang.org/lean-arena-tests.tar.gz --jobs 1 2 4
```

---

## 1. Spec-by-Spec Lean 4 Kernel Suite ([`kernel_spec.rs`](kernel_spec.rs))

Designed to eliminate subtle blind spots that aggregate corpora miss — especially **rules that work in theorems/defs (`Phase 2`) but silently break inside inductive/quotient validation (`Phase 1` / scratch stores)**, and **fast-path optimization boundaries**:

| # | Test | Expected | Kernel Rule / Pitfall Caught |
| ---: | --- | :---: | --- |
| 1 | `spec_inductive_open_struct_eta` | accept (`0`) | Structure eta (`S.mk (S.0 x) == x`) on **open parameters inside `check_inductive`**. Catches scratch/inductive checkers that accidentally disable structure eta (the exact failure mode on Mathlib's `IntermediateField.Lifts`, `cslib`, `mathlib`, `navier-stokes-euler`). |
| 2 | `spec_inductive_open_recursor_major_struct_eta` | accept (`0`) | Single-constructor structure eta on an open recursor major premise (`BoxNat.rec ... b`) inside `check_inductive`. |
| 3 | `spec_inductive_open_k_reduction` | accept (`0`) | K-recursor reduction (`Eq.rec ... (reflProof n)`) on an open parameter inside `check_inductive`. |
| 4 | `spec_inductive_open_certified_nat_add_unfolding` | accept (`0`) | Certified `Nat.add` still unfolding symbolically (`Nat.add n 0 == n`) on open terms inside `check_inductive` instead of stalling at native-numeral checks. |
| 5 | `spec_fresh_var_does_not_collide_with_canonical_binder_local` | reject (`1`) | Free parameter variables allocated during inductive checking (`fresh_var`) must live in a disjoint namespace from canonical bound-variable indices (`0, 1, 2, ...`), or an inner binder can falsely unify with an outer parameter. |
| 6 | `spec_unfold_plain_bound_closed_trimmed_and_arity` | accept (`0`) | Fast delta-unfolding lambda-telescope peeling across `Bound` bodies, closed bodies, unused-parameter `fact_mask` trimming, and over-applied higher-order definitions (`mk_app1`/`mk_app2`). |
| 7 | `spec_universe_poly_prop_vs_type_proof_irrelevance` | accept (`0`) + reject (`1`) | Universe-polymorphic `Two.{u} : Sort u` MUST allow proof irrelevance at `u = 0` (`Prop`) and MUST reject `a == b` at `u = 1` (`Type 0`). Guards `non_prop` constructor metadata from misclassifying bare universe params `Sort u`. |
| 8 | `spec_quotient_lift_reduction_and_inside_inductive` | accept (`0`) | `Quot.lift f h (Quot.mk r a) == f a` reducing on open terms inside both `check_inductive` and Phase 2. |
| 9 | `spec_let_zeta_inside_inductive_and_ill_typed_let_reject` | accept (`0`) + reject (`1`) | Dependent `letE` zeta reduction inside `check_inductive`, plus rejection of ill-typed `let` bindings (`let x : Nat := Type 0 in ...`). |
| 10 | `spec_fun_eta_and_infer_spine_bound_codomain_bypass` | accept (`0`) + reject (`1`) | Function eta (`fun x => f x == f`) inside `check_inductive`, plus `infer_spine` `Bound(0)` / `Bound(k)` Pi-codomain bypass (both valid and ill-typed argument cases). |
| 11 | `spec_unit_like_struct_eta_vs_indexed_no_eta` | accept (`0`) + reject (`1`) | Unindexed 0-field structure eta (`MyUnit`) accepted inside `check_inductive`; indexed 0-field inductive (`IdxUnit : Nat -> Type 0`) MUST NOT allow unit-like eta. |
| 12 | `spec_prop_struct_proj_allowed_vs_nonprop_forbidden` | accept (`0`) + reject (`1`) | Projecting a `Prop` field from a `Prop` structure (`MyAnd.0`, with large-eliminating recursor) accepted; projecting a non-`Prop` (`Nat`) field from a `Prop` structure (`HasNat.0`) rejected. |
| 13 | `spec_mutual_inductive_even_odd_iota_and_corrupted_rec` | accept (`0`) + reject (`1`) | Mutual inductive block (`Even`/`Odd`) recursor validation and mutual iota reduction (`Even.rec` on `Even.succ (Odd.succ Even.zero)`), plus rejection of a corrupted mutual recursor rule. |
| 14 | `spec_reader_fast_app_run_dense_vs_sparse_and_mdata_equivalence` | accept (`0`) | Equivalence between dense sequential `fast_app_run` (`stride=1`), sparse `fast_app_run_fallback` (`stride=7`), and `mdata` annotations over a 64-deep `App` run. |
| 15 | `spec_universe_imax_max_normalization_and_undeclared_param_reject` | accept (`0`) + reject (`1`) | Universe normalization (`imax u 0 == 0`, `imax 0 u == u`, `max u (succ u) == succ u`) and rejection of undeclared universe parameters in `Sort`. |

---

## 2. Incremental & Differential Fuzz Suite ([`differential_inc.rs`](differential_inc.rs))

9 tests asserting `ReloadDiff(base, E) == CheckCold(E)` (exact Arena exit code, verified signatures, and transitive axioms) across:
- `Theorem`/`Opaque` proof-only edits (early cutoff with hot caches) vs. `Def`/`@[irreducible]` `Def` edits (mandatory downstream invalidation + `env_epoch` bump + cache flush).
- `CheckAppend` progressive proof loops with rollback on rejected attempts.
- `ForkSnapshot` / `switch_snapshot` / `DropSnapshot` isolation.
- Export-ID renumbering invariance (content-addressed interning).
- `Init.Prelude` structural `Nat` checks before enabling `NatLit` shortcuts.
- Deterministic file-order first-error reporting across `-j 1`, `-j 2`, and `-j 4`.
- Randomized mutation fuzzing (insertions, deletions, reorders, proof/def/sig edits, unsafe declarations) and differential replay of real Arena exports.

---

## 3. Additional Verification Layers

- **Lean Kernel Arena suite**: 239/239 downloadable Arena tests (`bugs`, `corner-cases`, `other`, `perf`, `tutorial`, `init-prelude`, `init`, `std`) verified across `-j 1`, `-j 2`, and `-j 4`.
- **Multi-domain Mathlib & real-world sweep**: [`benchmarks/README.md`](../benchmarks/README.md) documents our 21-workload catalog (`con-leche`, `reachability`, `lean-bench`, custom stress suites), multi-domain Mathlib sweeps (`FieldTheory`, `Galois`, `CategoryTheory.Limits`, `ModelTheory.Syntax`, `Topology.MetricSpace`, `RingTheory.Localization`, `Combinatorics.SimpleGraph`, `MeasureTheory`, `Analysis`, `LinearAlgebra`), and random unseen [`openai/math`](https://github.com/openai/math) snapshot polling (`scripts/sample-public-bench.py`).
