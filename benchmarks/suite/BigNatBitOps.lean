/-!
`BigNatBitOps`: stresses arbitrary-precision `BigNat` operations (add, mul, div, mod,
gcd, pow, land, lor, xor, shiftLeft, shiftRight) and `decide +kernel` arithmetic certificates.
-/

namespace HyperBench.BigNatBitOps

def modPow (base exp m : Nat) : Nat :=
  go 260 base exp 1
where
  go (fuel b e acc : Nat) : Nat :=
    match fuel with
    | 0 => acc % m
    | f + 1 =>
      if e == 0 then acc % m
      else
        let acc' := if (e &&& 1) == 1 then (acc * b) % m else acc
        go f ((b * b) % m) (e >>> 1) acc'

def bitMix (x y : Nat) (rounds : Nat) : Nat :=
  match rounds with
  | 0 => x
  | r + 1 =>
    let a := ((x <<< 13) ^^^ (x >>> 7)) &&& ((1 <<< 256) - 1)
    let b := ((a + y) ||| (y >>> 11)) % ((1 <<< 256) - 189)
    bitMix b (x ^^^ y) r

-- 256-bit Fermat / modular exponentiation certificates (Mersenne & prime moduli)
def p127 : Nat := (1 <<< 127) - 1
def p25519 : Nat := (1 <<< 255) - 19

theorem fermat_p127_base3 : modPow 3 (p127 - 1) p127 = 1 := by decide +kernel
theorem fermat_p127_base5 : modPow 5 (p127 - 1) p127 = 1 := by decide +kernel
theorem fermat_p127_base7 : modPow 7 (p127 - 1) p127 = 1 := by decide +kernel
theorem fermat_p25519_base2 : modPow 2 (p25519 - 1) p25519 = 1 := by decide +kernel
theorem fermat_p25519_base5 : modPow 5 (p25519 - 1) p25519 = 1 := by decide +kernel

-- Large BigNat gcd, div/mod, and shift/mask identities
def bigA : Nat := (3 ^ 140) + (7 ^ 90) + 1234567890123456789
def bigB : Nat := (5 ^ 110) + (11 ^ 75) + 9876543210987654321

theorem bignat_div_mod_id : (bigA / bigB) * bigB + (bigA % bigB) = bigA := by decide +kernel
theorem bignat_mul_div_id : ((bigA * bigB) / bigA) = bigB := by decide +kernel
theorem bignat_gcd_comm : Nat.gcd bigA bigB = Nat.gcd bigB bigA := by decide +kernel
theorem bignat_gcd_coprime_check : Nat.gcd (bigA * 97) (bigB * 97) = 97 * Nat.gcd bigA bigB := by
  decide +kernel

theorem bitmix_roundtrip_16 :
    bitMix bigA bigB 16 = bitMix (bigA ^^^ 0) (bigB ||| 0) 16 := by decide +kernel

theorem bitmix_roundtrip_32 :
    bitMix bigB bigA 32 = bitMix (bigB &&& ((1 <<< 512) - 1)) bigA 32 := by decide +kernel

-- Fused shiftRight + land/mod extraction across wide bitfields
def extractSum (x : Nat) : Nat :=
  go x 0 64 0
where
  go (v i n acc : Nat) : Nat :=
    match n with
    | 0 => acc
    | k + 1 =>
      let byte := (v >>> (i * 8)) &&& 0xff
      go v (i + 1) k (acc + byte * (i + 1))

theorem extract_sum_bigA :
    extractSum (bigA * bigB) = extractSum (bigB * bigA) := by decide +kernel

-- Prime sieve certificate via kernel reduction
def isPrime (n : Nat) : Bool :=
  if n < 2 then false
  else go n 2
where
  go (fuel d : Nat) : Bool :=
    match fuel with
    | 0 => true
    | f + 1 =>
      if d * d > n then true
      else if n % d == 0 then false
      else go f (d + 1)

def countPrimes (limit : Nat) : Nat :=
  go (limit + 1) 2 0
where
  go (fuel i acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if i > limit then acc
      else go f (i + 1) (if isPrime i then acc + 1 else acc)

theorem primes_up_to_400 : countPrimes 400 = 78 := by decide +kernel
theorem primes_up_to_600 : countPrimes 600 = 109 := by decide +kernel

end HyperBench.BigNatBitOps
