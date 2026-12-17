# Real-World Proof Workloads (Local Download & Export)

Large `.ndjson` exports (hundreds of MB to multi-GB) are **intentionally not committed** to this repository (`benchmarks/data/` and `*.ndjson` are gitignored). Instead, [`workloads.json`](workloads.json) tracks a diverse catalog of **21 representative real-world Lean 4 proof workloads** across independent ecosystems so `hyperlean` is continuously stress-tested without overfitting to synthetic tests or a single library.

## Workload Families

| Family | Representative Workloads | What Kernel Subsystems They Stress |
| --- | --- | --- |
| **`stdlib`** | `init`, `std`, `lake` (`leanprover/lean4`) | General NbE throughput, dependent typing regularity in `conv`, table scaling, monadic elaborations |
| **`kernel-stress`** | `kernel-reduce`, `big-proof`, `recursion-match` (`vjeux/lean-bench`) | `decide +kernel`, interval-arithmetic certificates, deep `let`-DAGs, nested `try_eta_struct`, 11M-node multi-GB proof trees, `brecOn`/`Acc.rec` |
| **`sat-bv`** | `bv-lrat`, `bv-sat` (`vjeux/lean-bench`), `lean-smt` (`ufmg-smite/lean-smt`) | `bv_decide` 64-bit bit-vectors, large LRAT/SMT certificates, lazy delta-height ordering in `def_eq_unfold` |
| **`algebra-structures`** | `structures` (`vjeux/lean-bench`) | Deep algebraic structure diamonds, typeclass projection cascades, structure eta, `Pi`-telescope fusion |
| **`tactics-automation`** | `grind`, `simp` (`vjeux/lean-bench`) | Congruence closure, ring/linear arithmetic, AC normalization, large equational rewrite chains |
| **`decide-kernel`** | `reachability` (`Arrow7000/reachability`) | Heavy `decide +kernel` graph BFS/shortest-walk proofs on Mathlib, compiled DAG-bytecode derived rules, `AlphaCache` |
| **`verified-systems`** | `con-leche`, `cedar`, `cslib` | Verified kernel consistency (`model_exists`), byte-level parser proofs, AWS Cedar semantics, CS formalizations |
| **`formal-math`** | `navier-stokes-euler`, `flt`, `prime-number-theorem`, `carleson`, `mathlib-relation` | PDE blowup analysis, Fermat's Last Theorem, analytic number theory, harmonic analysis, full Mathlib closures |

## Usage

```bash
# List all cataloged workloads
python3 scripts/fetch-workloads.py --list

# Export core + vjeux/lean-bench workloads locally into benchmarks/data/ (requires Lean v4.36.0 via elan)
python3 scripts/fetch-workloads.py --only init std lake kernel-reduce structures grind bv-lrat bv-sat simp recursion-match big-proof

# Export a specific Lake project workload (clones into benchmarks/data/_repos/ and exports via leanexport)
python3 scripts/fetch-workloads.py --only reachability con-leche

# Benchmark hyperlean across all exported corpora in benchmarks/data/ (at -j 1 and -j 2)
python3 scripts/bench-corpora.py --dir benchmarks/data --jobs 1 2

# Optional: include exact single-threaded callgrind instruction counts (Ir)
python3 scripts/bench-corpora.py --dir benchmarks/data --jobs 1 --callgrind --only init kernel-reduce

# Build our custom 5-program Lean 4 kernel stress suite into benchmarks/data/custom/
python3 scripts/build-suite.py --out benchmarks/data/custom

# Optional: multi-dimensional geometric-mean comparison against another NDJSON checker
python3 scripts/compare-bench.py --hyperlean target/release/hyperlean --slean /path/to/other-checker --dirs benchmarks/data --jobs 1 2
```

## Custom Local Benchmark Suite (`benchmarks/suite/`)

In addition to external corpora, [`benchmarks/suite/`](suite/) provides 5 standalone Lean 4 (`v4.36.0`) kernel stress programs compiled and exported via [`scripts/build-suite.py`](../scripts/build-suite.py):

| Program | Kernel Subsystems Stressed |
| --- | --- |
| [`BigNatBitOps.lean`](suite/BigNatBitOps.lean) | Multi-limb `BigNat` arithmetic (`add`, `mul`, `pow`, `div`, `mod`, `gcd`, `land`, `lor`, `xor`, `shiftLeft`/`shiftRight`) and fused bitfield extraction |
| [`DeepConversion.lean`](suite/DeepConversion.lean) | Deep `let`-DAG sharing, definitional conversion chains, and indexed inductive equality (`Vec8`) |
| [`DeepEtaDiamond.lean`](suite/DeepEtaDiamond.lean) | Nested structure-eta diamonds, function eta, and multi-field `Proj` reduction |
| [`MutualRecBrec.lean`](suite/MutualRecBrec.lean) | Mutual/nested structural recursion, `brecOn`/`Acc.rec`, and `Quot.lift`/`Quot.ind` |
| [`WideParallel.lean`](suite/WideParallel.lean) | Many independent heavy `bv_decide` / `decide +kernel` theorems testing multi-threaded scaling and fine-tail scheduling |

## Random Public Lean Snapshot Polling (Anti-Overfitting)

To continuously guard against benchmark overfitting, [`scripts/sample-public-bench.py`](../scripts/sample-public-bench.py) samples random, unseen Lean 4 proofs directly from public repositories (default: [`openai/math`](https://github.com/openai/math), 211,579 Lean files across 35 domains) using a blobless sparse clone, resolves local `OAI.*` closures, compiles against precompiled Mathlib `.olean` caches, exports `lean4export 3.1.0` NDJSON into a local seed-stamped snapshot directory (gitignored), and benchmarks `hyperlean` (optionally alongside an external reference checker):

```bash
# Sample and benchmark a fresh random seed of unseen public Lean proofs
python3 scripts/sample-public-bench.py \
  --seed 20261217 --count 5 --max-mb 1400 \
  --snapshot-dir /path/to/snapshots/openai-math-seed20261217 \
  --lean4export /path/to/lean4export --oai-ws /path/to/oai-ws \
  --jobs 1 2

# Re-benchmark an existing local snapshot without re-exporting
python3 scripts/sample-public-bench.py --bench-only \
  --snapshot-dir /path/to/snapshots/openai-math-seed20261217 \
  --hyperlean target/release/hyperlean --jobs 1 2
```

## Real Bugs & Bottlenecks Caught by Wild Workloads

- **`std`** caught dependent typing-regularity violation when comparing `args_eq` right-to-left (`Lean.Order.PredTrans.instLawfulMonad`) and mid-run hash-table rehashing.
- **`reachability`** caught `AlphaCache` SipHash/`malloc` dominance (15.5% `Ir`), recursive derived-rule template interpretation (20% `Ir`), and `SpineTable::grow` rehashing.
- **`bv-lrat`** (`vjeux/lean-bench`) caught derived-rule `HC_REC` jumps in `def_eq_unfold` (`BoolExpr.eval._f -> Bool.rec` bypassing `Bool.not` and triggering 1.5B unary `Nat.add._f` steps on 64-bit `BitVec` literals).
- **`big-proof`** (`vjeux/lean-bench`) caught single-threaded peak memory retention (`VALUE_RETENTION` reduced from `65M` to `30M`).
- **Unseen `openai/math` Mathlib snapshots** caught unconditional Phase-1 `with_scratch` 21-table swaps on ~40,000 non-primitive `Def`s (`is_certifiable_def_name` guard) and `128 MiB` parallel THP compaction stalls (`THP_MAX_SIZE_PARALLEL` capped at `32 MiB`).
