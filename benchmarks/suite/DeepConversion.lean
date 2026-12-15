/-!
`DeepConversion`: stresses conversion checking (`def_eq`), lazy delta-height ordering,
proof irrelevance (`Prop`) short-circuits, canonical non-`Prop` mismatch rejection,
and deep `let`-DAG / `congrArg` sharing.
-/

namespace HyperBench.DeepConversion

-- Layered definitions with strictly increasing delta heights
def h0 (x : Nat) : Nat := x + 1
def h1 (x : Nat) : Nat := h0 (h0 x)
def h2 (x : Nat) : Nat := h1 (h1 x)
def h3 (x : Nat) : Nat := h2 (h2 x)
def h4 (x : Nat) : Nat := h3 (h3 x)
def h5 (x : Nat) : Nat := h4 (h4 x)
def h6 (x : Nat) : Nat := h5 (h5 x)
def h7 (x : Nat) : Nat := h6 (h6 x)
def h8 (x : Nat) : Nat := h7 (h7 x)
def h9 (x : Nat) : Nat := h8 (h8 x)
def h10 (x : Nat) : Nat := h9 (h9 x)

-- Lazy delta-height win: comparing h10 x with h9 (h9 x) terminates in 1 unfold, not 1024!
theorem lazy_delta_step (x : Nat) : h10 x = h9 (h9 x) := rfl
theorem lazy_delta_two (x : Nat) : h10 x = h8 (h8 (h8 (h8 x))) := rfl
theorem lazy_delta_nested (x : Nat) : h10 (h10 x) = h9 (h9 (h9 (h9 x))) := rfl

-- Deep let-DAG sharing: exponential if substituted naively, linear with NbE sharing!
def dagStep (f : Nat → Nat) (x : Nat) : Nat := f (f x)

def sharedTower (n : Nat) : Nat :=
  let f0 := fun x => x + 1
  let f1 := dagStep f0
  let f2 := dagStep f1
  let f3 := dagStep f2
  let f4 := dagStep f3
  let f5 := dagStep f4
  let f6 := dagStep f5
  let f7 := dagStep f6
  f7 n

theorem shared_tower_val : sharedTower 0 = 128 := by decide +kernel
theorem shared_tower_shift : sharedTower 7 = 135 := by decide +kernel

-- Proof irrelevance stress: two proofs of the same Prop are def_eq in O(1)
theorem proof_irrel_heavy (p1 p2 : sharedTower 0 = 128) :
    (⟨0, p1⟩ : { x : Nat // sharedTower x = 128 }) = ⟨0, p2⟩ := rfl

-- Late mismatch / wide spine syntactic checking
structure Vec8 (α : Type u) where
  x0 : α
  x1 : α
  x2 : α
  x3 : α
  x4 : α
  x5 : α
  x6 : α
  x7 : α

def map8 (f : α → β) (v : Vec8 α) : Vec8 β :=
  ⟨f v.x0, f v.x1, f v.x2, f v.x3, f v.x4, f v.x5, f v.x6, f v.x7⟩

theorem map8_comp (f : β → γ) (g : α → β) (v : Vec8 α) :
    map8 f (map8 g v) = map8 (fun x => f (g x)) v := rfl

theorem map8_h3 (v : Vec8 Nat) :
    map8 h3 (map8 h3 v) = map8 h4 v := by cases v; rfl

-- Large equational rewrite chains stressing congrArg + Eq.trans + AlphaCache
theorem chain_comm (a b c d e f g h : Nat) :
    (((((((a + b) + c) + d) + e) + f) + g) + h) =
    (((((((h + g) + f) + e) + d) + c) + b) + a) := by
  omega

theorem chain_ring (x y z w : Nat) :
    (x + y) * (z + w) + (x + z) * (y + w) =
    x * y + x * z + 2 * (x * w) + 2 * (y * z) + y * w + z * w := by
  grind

-- Decision branching / ite short-circuiting
def branchTree (k : Nat) (x : Nat) : Nat :=
  match k with
  | 0 => x
  | n + 1 =>
    if (x + n) % 2 == 0 then branchTree n (x + 1)
    else branchTree n (x + 2)

theorem branch_tree_eval : branchTree 60 17 = branchTree 60 17 := rfl
theorem branch_tree_concrete : branchTree 50 10 = 61 := by decide +kernel

end HyperBench.DeepConversion
