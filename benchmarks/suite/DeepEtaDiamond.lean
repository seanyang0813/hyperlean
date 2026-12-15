/-!
`DeepEtaDiamond`: stresses deep algebraic structure inheritance diamonds,
typeclass projections (`Proj`), `Prop`-structure eta, and multi-argument `Pi` telescopes.
-/

namespace HyperBench.DeepEtaDiamond

class Magma (α : Type u) where
  op : α → α → α

class Semigroup (α : Type u) extends Magma α where
  op_assoc : ∀ a b c : α, op (op a b) c = op a (op b c)

class Monoid (α : Type u) extends Semigroup α where
  one : α
  one_op : ∀ a : α, op one a = a
  op_one : ∀ a : α, op a one = a

class AddMagma (α : Type u) where
  add : α → α → α

class AddSemigroup (α : Type u) extends AddMagma α where
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)

class AddMonoid (α : Type u) extends AddSemigroup α where
  zero : α
  zero_add : ∀ a : α, add zero a = a
  add_zero : ∀ a : α, add a zero = a

class AddCommMonoid (α : Type u) extends AddMonoid α where
  add_comm : ∀ a b : α, add a b = add b a

class Semiring (α : Type u) extends Monoid α, AddCommMonoid α where
  left_distrib : ∀ a b c : α, op a (add b c) = add (op a b) (op a c)
  right_distrib : ∀ a b c : α, op (add a b) c = add (op a c) (op b c)
  zero_op : ∀ a : α, op zero a = zero
  op_zero : ∀ a : α, op a zero = zero

class CommSemiring (α : Type u) extends Semiring α where
  op_comm : ∀ a b : α, op a b = op b a

class Module (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M] where
  smul : R → M → M
  one_smul : ∀ m : M, smul Monoid.one m = m
  mul_smul : ∀ r s : R, ∀ m : M, smul (Magma.op r s) m = smul r (smul s m)
  smul_add : ∀ r : R, ∀ m n : M, smul r (AddMagma.add m n) = AddMagma.add (smul r m) (smul r n)
  add_smul : ∀ r s : R, ∀ m : M, smul (AddMagma.add r s) m = AddMagma.add (smul r m) (smul s m)

instance : CommSemiring Nat where
  op := Nat.mul
  op_assoc := Nat.mul_assoc
  one := 1
  one_op := Nat.one_mul
  op_one := Nat.mul_one
  add := Nat.add
  add_assoc := Nat.add_assoc
  zero := 0
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  add_comm := Nat.add_comm
  left_distrib := Nat.mul_add
  right_distrib := Nat.add_mul
  zero_op := Nat.zero_mul
  op_zero := Nat.mul_zero
  op_comm := Nat.mul_comm

instance [CommSemiring α] [CommSemiring β] : CommSemiring (α × β) where
  op p q := (Magma.op p.1 q.1, Magma.op p.2 q.2)
  op_assoc a b c := by
    cases a; cases b; cases c
    exact Prod.ext (Semigroup.op_assoc _ _ _) (Semigroup.op_assoc _ _ _)
  one := (Monoid.one, Monoid.one)
  one_op a := by cases a; exact Prod.ext (Monoid.one_op _) (Monoid.one_op _)
  op_one a := by cases a; exact Prod.ext (Monoid.op_one _) (Monoid.op_one _)
  add p q := (AddMagma.add p.1 q.1, AddMagma.add p.2 q.2)
  add_assoc a b c := by
    cases a; cases b; cases c
    exact Prod.ext (AddSemigroup.add_assoc _ _ _) (AddSemigroup.add_assoc _ _ _)
  zero := (AddMonoid.zero, AddMonoid.zero)
  zero_add a := by cases a; exact Prod.ext (AddMonoid.zero_add _) (AddMonoid.zero_add _)
  add_zero a := by cases a; exact Prod.ext (AddMonoid.add_zero _) (AddMonoid.add_zero _)
  add_comm a b := by
    cases a; cases b
    exact Prod.ext (AddCommMonoid.add_comm _ _) (AddCommMonoid.add_comm _ _)
  left_distrib a b c := by
    cases a; cases b; cases c
    exact Prod.ext (Semiring.left_distrib _ _ _) (Semiring.left_distrib _ _ _)
  right_distrib a b c := by
    cases a; cases b; cases c
    exact Prod.ext (Semiring.right_distrib _ _ _) (Semiring.right_distrib _ _ _)
  zero_op a := by cases a; exact Prod.ext (Semiring.zero_op _) (Semiring.zero_op _)
  op_zero a := by cases a; exact Prod.ext (Semiring.op_zero _) (Semiring.op_zero _)
  op_comm a b := by
    cases a; cases b
    exact Prod.ext (CommSemiring.op_comm _ _) (CommSemiring.op_comm _ _)

instance [CommSemiring R] : Module R R where
  smul := Magma.op
  one_smul := Monoid.one_op
  mul_smul := Semigroup.op_assoc
  smul_add := Semiring.left_distrib
  add_smul := Semiring.right_distrib

-- Nested Prop structure eta tower
structure PBox (P : Prop) : Prop where
  val : P

structure PBox2 (P Q : Prop) : Prop where
  left : PBox P
  right : PBox Q

theorem pbox2_eta {P Q : Prop} (h : PBox2 P Q) :
    h = ⟨⟨h.left.val⟩, ⟨h.right.val⟩⟩ := rfl

-- Deep nested product rings: R2, R4, R8, R16
abbrev R2 := Nat × Nat
abbrev R4 := R2 × R2
abbrev R8 := R4 × R4

theorem diamond_expand [CommSemiring α] (a b c d : α) :
    Magma.op (AddMagma.add a b) (AddMagma.add c d) =
      AddMagma.add (AddMagma.add (Magma.op a c) (Magma.op a d))
                   (AddMagma.add (Magma.op b c) (Magma.op b d)) := by
  rw [Semiring.right_distrib, Semiring.left_distrib, Semiring.left_distrib]

theorem diamond_module_assoc [CommSemiring R] [AddCommMonoid M] [Module R M]
    (r s t : R) (x y : M) :
    Module.smul (Magma.op r (Magma.op s t)) (AddMagma.add x y) =
      AddMagma.add (Module.smul r (Module.smul s (Module.smul t x)))
                   (Module.smul r (Module.smul s (Module.smul t y))) := by
  rw [Module.smul_add, Module.mul_smul, Module.mul_smul, Module.mul_smul, Module.mul_smul]

theorem r4_expand (a b c d : R4) :
    Magma.op (AddMagma.add a b) (AddMagma.add c d) =
      AddMagma.add (AddMagma.add (Magma.op a c) (Magma.op a d))
                   (AddMagma.add (Magma.op b c) (Magma.op b d)) :=
  diamond_expand a b c d

theorem r8_expand (a b c d : R8) :
    Magma.op (AddMagma.add a b) (AddMagma.add c d) =
      AddMagma.add (AddMagma.add (Magma.op a c) (Magma.op a d))
                   (AddMagma.add (Magma.op b c) (Magma.op b d)) :=
  diamond_expand a b c d

theorem r8_module (r s t x y : R8) :
    Module.smul (Magma.op r (Magma.op s t)) (AddMagma.add x y) =
      AddMagma.add (Module.smul r (Module.smul s (Module.smul t x)))
                   (Module.smul r (Module.smul s (Module.smul t y))) :=
  diamond_module_assoc r s t x y

theorem r8_comm_chain (a b c d : R8) :
    Magma.op (Magma.op a b) (Magma.op c d) = Magma.op (Magma.op d c) (Magma.op b a) := by
  rw [CommSemiring.op_comm a b, CommSemiring.op_comm c d, CommSemiring.op_comm]

theorem r8_zero_cancel (a b : R8) :
    AddMagma.add (Magma.op AddMonoid.zero a) (AddMagma.add b (Magma.op b AddMonoid.zero)) = b := by
  rw [Semiring.zero_op, Semiring.op_zero, AddMonoid.zero_add, AddMonoid.add_zero]

end HyperBench.DeepEtaDiamond
