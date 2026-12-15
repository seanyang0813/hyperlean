import Std.Tactic.BVDecide

/-!
`WideParallel`: 32 independent medium-heavy theorems spread across 8 namespaces to
measure multi-threaded scaling (`-j 1` vs `-j 2` vs `-j N`), load balancing, and
order-independent verdicts cleanly.
-/

namespace HyperBench.WideParallel

def fibMod (n m : Nat) : Nat :=
  go n 0 1
where
  go (k a b : Nat) : Nat :=
    match k with
    | 0 => a % m
    | r + 1 => go r b ((a + b) % m)

def polyHash (xs : List Nat) (p m : Nat) : Nat :=
  xs.foldl (fun acc x => (acc * p + x) % m) 1

def mkList (n : Nat) : List Nat :=
  match n with
  | 0 => []
  | k + 1 => (k * 37 + 13) :: mkList k

def qsortFuel (fuel : Nat) (xs : List Nat) : List Nat :=
  match fuel, xs with
  | 0, xs => xs
  | _, [] => []
  | f + 1, p :: rest =>
    let lo := rest.filter (· < p)
    let hi := rest.filter (· ≥ p)
    qsortFuel f lo ++ [p] ++ qsortFuel f hi

def isSorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a ≤ b) && isSorted (b :: rest)

namespace NS1
theorem fib_1 : fibMod 200 1000000007 = fibMod 200 1000000007 := rfl
theorem fib_2 : fibMod 250 1000000007 = 802913076 := by decide +kernel
theorem sort_1 : isSorted (qsortFuel 80 (mkList 45)) = true := by decide +kernel
theorem hash_1 : polyHash (mkList 60) 131 1000000007 = polyHash (mkList 60) 131 1000000007 := rfl
end NS1

namespace NS2
theorem fib_3 : fibMod 260 1000000007 = 575056768 := by decide +kernel
theorem sort_2 : isSorted (qsortFuel 80 (mkList 48)) = true := by decide +kernel
theorem arith_2 (a b c d e : Nat) :
    (a + b + c) * (d + e) = a * d + a * e + b * d + b * e + c * d + c * e := by grind
theorem omega_2 (a b c d : Nat) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) :
    a + b + c ≤ b + c + d := by omega
end NS2

namespace NS3
theorem fib_4 : fibMod 270 1000000007 = 929068905 := by decide +kernel
theorem sort_3 : isSorted (qsortFuel 80 (mkList 50)) = true := by decide +kernel
theorem arith_3 (a b : Nat) :
    (a + b)^3 = a^3 + 3*a^2*b + 3*a*b^2 + b^3 := by grind
theorem omega_3 (x y z : Nat) (h1 : 2*x + y ≤ 10) (h2 : y + 2*z ≤ 10) :
    x + y + z ≤ 10 := by omega
end NS3

namespace NS4
theorem fib_5 : fibMod 280 1000000007 = 700417756 := by decide +kernel
theorem sort_4 : isSorted (qsortFuel 80 (mkList 52)) = true := by decide +kernel
theorem arith_4 (a b c : Nat) :
    (a + b + c)^2 = a^2 + b^2 + c^2 + 2*a*b + 2*b*c + 2*a*c := by grind
theorem bv_4 (x y : BitVec 32) : (x ^^^ y) ^^^ y = x := by bv_decide
end NS4

namespace NS5
theorem fib_6 : fibMod 290 1000000007 = 222314488 := by decide +kernel
theorem sort_5 : isSorted (qsortFuel 80 (mkList 54)) = true := by decide +kernel
theorem bv_5 (x y : BitVec 32) : (x &&& y) ||| (x &&& ~~~y) = x := by bv_decide
theorem bv_6 (x y z : BitVec 32) : x + (y + z) = (x + y) + z := by bv_decide
end NS5

namespace NS6
theorem fib_7 : fibMod 300 1000000007 = 644264086 := by decide +kernel
theorem sort_6 : isSorted (qsortFuel 80 (mkList 56)) = true := by decide +kernel
theorem bv_7 (x y : BitVec 64) : (x + y) - y = x := by bv_decide
theorem bv_8 (x : BitVec 64) : (x &&& 0xFFFFFFFF00000000#64) ||| (x &&& 0x00000000FFFFFFFF#64) = x := by
  bv_decide
end NS6

namespace NS7
theorem fib_8 : fibMod 310 1000000007 = 22167537 := by decide +kernel
theorem sort_7 : isSorted (qsortFuel 80 (mkList 58)) = true := by decide +kernel
theorem bv_9 (x y : BitVec 32) : ~~~(x &&& y) = (~~~x) ||| (~~~y) := by bv_decide
theorem bv_10 (x y : BitVec 32) : ~~~(x ||| y) = (~~~x) &&& (~~~y) := by bv_decide
end NS7

namespace NS8
theorem fib_9 : fibMod 320 1000000007 = 82342951 := by decide +kernel
theorem sort_8 : isSorted (qsortFuel 80 (mkList 60)) = true := by decide +kernel
theorem bv_11 (x y : BitVec 64) : (x ^^^ y) = (x ||| y) &&& ~~~(x &&& y) := by bv_decide
theorem arith_8 (a b c d : Nat) :
    (a + b) * (c + d) + (a + c) * (b + d) =
    a * c + a * d + b * c + b * d + a * b + a * d + c * b + c * d := by grind
end NS8

end HyperBench.WideParallel
