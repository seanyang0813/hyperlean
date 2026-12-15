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
```

## Real Bugs Already Caught by Wild Workloads

- **`std`** caught dependent typing-regularity violation when comparing `args_eq` right-to-left (`Lean.Order.PredTrans.instLawfulMonad`) and mid-run hash-table rehashing.
- **`reachability`** caught `AlphaCache` SipHash/`malloc` dominance (15.5% `Ir`), recursive derived-rule template interpretation (20% `Ir`), and `SpineTable::grow` rehashing.
- **`bv-lrat`** (`vjeux/lean-bench`) caught derived-rule `HC_REC` jumps in `def_eq_unfold` (`BoolExpr.eval._f -> Bool.rec` bypassing `Bool.not` and triggering 1.5B unary `Nat.add._f` steps on 64-bit `BitVec` literals).
- **`big-proof`** (`vjeux/lean-bench`) caught single-threaded peak memory retention (`VALUE_RETENTION` reduced from `65M` to `30M`).
