/-!
`MutualRecBrec`: stresses mutual & nested inductive types, structural recursion
(`brecOn` / `below`), well-founded recursion (`Acc.rec`), K-like `Eq.rec`,
and `Quot.lift` / `Quot.ind` quotient reduction.
-/

namespace HyperBench.MutualRecBrec

-- Mutual inductive expression language
mutual
  inductive Arith where
    | lit : Nat → Arith
    | add : Arith → Arith → Arith
    | mul : Arith → Arith → Arith
    | ite : Cond → Arith → Arith → Arith

  inductive Cond where
    | tt : Cond
    | ff : Cond
    | not : Cond → Cond
    | eq : Arith → Arith → Cond
    | and : Cond → Cond → Cond
end

mutual
  def evalA : Arith → Nat
    | .lit n => n
    | .add a b => evalA a + evalA b
    | .mul a b => evalA a * evalA b
    | .ite c t e => if evalC c then evalA t else evalA e

  def evalC : Cond → Bool
    | .tt => true
    | .ff => false
    | .not c => !(evalC c)
    | .eq a b => evalA a == evalA b
    | .and c1 c2 => evalC c1 && evalC c2
end

mutual
  def optA : Arith → Arith
    | .lit n => .lit n
    | .add a b =>
      match optA a, optA b with
      | .lit 0, y => y
      | x, .lit 0 => x
      | x, y => .add x y
    | .mul a b =>
      match optA a, optA b with
      | .lit 1, y => y
      | x, .lit 1 => x
      | .lit 0, _ => .lit 0
      | _, .lit 0 => .lit 0
      | x, y => .mul x y
    | .ite c t e => .ite (optC c) (optA t) (optA e)

  def optC : Cond → Cond
    | .tt => .tt
    | .ff => .ff
    | .not c =>
      match optC c with
      | .not c' => c'
      | c' => .not c'
    | .eq a b => .eq (optA a) (optA b)
    | .and c1 c2 => .and (optC c1) (optC c2)
end

-- Mutual structural induction proof of optimizer soundness
mutual
  theorem evalA_optA : ∀ a : Arith, evalA (optA a) = evalA a
    | .lit _ => rfl
    | .add a b => by
      have ha := evalA_optA a
      have hb := evalA_optA b
      simp only [optA, evalA] at *
      split <;> simp_all [evalA]
    | .mul a b => by
      have ha := evalA_optA a
      have hb := evalA_optA b
      simp only [optA, evalA] at *
      split <;> simp_all [evalA] <;> grind
    | .ite c t e => by
      simp [optA, evalA, evalC_optC c, evalA_optA t, evalA_optA e]

  theorem evalC_optC : ∀ c : Cond, evalC (optC c) = evalC c
    | .tt => rfl
    | .ff => rfl
    | .not c => by
      have hc := evalC_optC c
      simp only [optC, evalC] at *
      split <;> simp_all [evalC]
    | .eq a b => by
      simp [optC, evalC, evalA_optA a, evalA_optA b]
    | .and c1 c2 => by
      simp [optC, evalC, evalC_optC c1, evalC_optC c2]
end

-- Quotient construction (integers as pairs of Nats modulo equivalence)
def ZRel (p q : Nat × Nat) : Prop := p.1 + q.2 = q.1 + p.2

def ZInt := Quot ZRel

def zOf (a b : Nat) : ZInt := Quot.mk ZRel (a, b)

def zAdd : ZInt → ZInt → ZInt :=
  Quot.lift
    (fun p => Quot.lift (fun q => zOf (p.1 + q.1) (p.2 + q.2))
      (fun _q1 _q2 h => Quot.sound (by simp [ZRel] at h ⊢; omega)))
    (fun _p1 _p2 h => funext fun y => by
      induction y using Quot.ind with
      | _ q => exact Quot.sound (by simp [ZRel] at h ⊢; omega))

theorem zAdd_comm (x y : ZInt) : zAdd x y = zAdd y x := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q => exact Quot.sound (by simp [ZRel]; omega)

theorem zAdd_assoc (x y z : ZInt) : zAdd (zAdd x y) z = zAdd x (zAdd y z) := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      induction z using Quot.ind with
      | _ r => exact Quot.sound (by simp [ZRel]; omega)

-- Well-founded recursion (Euclidean GCD via Acc.rec)
def myGcd (a b : Nat) : Nat :=
  if h : b = 0 then a else myGcd b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

theorem myGcd_sample1 : myGcd 46368 28657 = 1 := by decide +kernel
theorem myGcd_sample2 : myGcd (123456 * 97) (789012 * 97) = 97 * 12 := by decide +kernel

-- K-like reduction on Eq.rec
theorem eq_rec_k {α : Type u} {a : α} {motive : α → Sort v} (h : a = a) (x : motive a) :
    Eq.rec (motive := fun b _ => motive b) x h = x := rfl

end HyperBench.MutualRecBrec
