/-
  Statement.lean — Pure specification for minimally non-cyclic Carmichael numbers.
  Zero external dependencies (Init-only), zero tactics, zero sorry, zero axioms.
  Proofs live in `MinimallyNonCyclicCarmichael.lean` and `ParityLock.lean`
  and are bound in `Verify.lean`.
-/

namespace MinimallyNonCyclicStatement

/-- Standard primality over `Nat`. -/
def NatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Product of `2 * d + 1` over a list `ds`. -/
def oddProd (ds : List Nat) : Nat :=
  (ds.map (fun d => 2 * d + 1)).prod

/-- Complete classification for `k = 3`: the only minimally non-cyclic
    3-factor Carmichael numbers are `561 = 3·11·17` (`d = (1, 5, 8)`)
    and `6601 = 7·23·41` (`d = (3, 11, 20)`). -/
def K3CarmichaelClassification : Prop :=
  ∀ (d1 d2 d3 : Nat),
    1 ≤ d1 → d1 < d2 → d2 < d3 →
    Nat.gcd d1 d2 = 1 → Nat.gcd d1 d3 = 1 → Nat.gcd d2 d3 = 1 →
    NatPrime (2 * d1 + 1) → NatPrime (2 * d2 + 1) → NatPrime (2 * d3 + 1) →
    2 * d1 * d2 * d3 ∣ (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) - 1 →
    (d1, d2, d3) = (1, 5, 8) ∨ (d1, d2, d3) = (3, 11, 20)

/-- Primality-free emptiness for `k = 4`: no pairwise-coprime positive integers
    `1 ≤ d1 < d2 < d3 < d4` satisfy the divisibility condition. -/
def K4PrimalityFreeEmpty : Prop :=
  ∀ (d1 d2 d3 d4 : Nat),
    1 ≤ d1 → d1 < d2 → d2 < d3 → d3 < d4 →
    Nat.gcd d1 d2 = 1 → Nat.gcd d1 d3 = 1 → Nat.gcd d1 d4 = 1 →
    Nat.gcd d2 d3 = 1 → Nat.gcd d2 d4 = 1 → Nat.gcd d3 d4 = 1 →
    2 * d1 * d2 * d3 * d4 ∣
      (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) - 1 →
    False

/-- Zero-search algebraic emptiness for `k = 4` (prime-factor Carmichael case). -/
def K4CarmichaelEmptyZeroSearch : Prop :=
  ∀ (d1 d2 d3 d4 : Nat),
    1 ≤ d1 → d1 < d2 → d2 < d3 → d3 < d4 →
    Nat.gcd d1 d2 = 1 → Nat.gcd d1 d3 = 1 → Nat.gcd d1 d4 = 1 →
    Nat.gcd d2 d3 = 1 → Nat.gcd d2 d4 = 1 → Nat.gcd d3 d4 = 1 →
    NatPrime (2 * d1 + 1) → NatPrime (2 * d2 + 1) →
    NatPrime (2 * d3 + 1) → NatPrime (2 * d4 + 1) →
    2 * d1 * d2 * d3 * d4 ∣
      (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) - 1 →
    False

/-- Mod-4 Parity Lock (primality-free): for any even `k`, every `d ∈ ds` is odd. -/
def EvenKAllOdd : Prop :=
  ∀ (ds : List Nat),
    ds.length % 2 = 0 →
    ds.Pairwise (fun a b => Nat.gcd a b = 1) →
    (2 * ds.prod) ∣ (oddProd ds - 1) →
    ∀ d ∈ ds, d % 2 = 1

/-- Mod-3 Parity Lock (primality-free): for any even `k`, no `d ∈ ds` is divisible by 3. -/
def EvenKNoMod3Zero : Prop :=
  ∀ (ds : List Nat),
    ds.length % 2 = 0 →
    ds.Pairwise (fun a b => Nat.gcd a b = 1) →
    (2 * ds.prod) ∣ (oddProd ds - 1) →
    ∀ d ∈ ds, d % 3 ≠ 0

/-- Combined Mod-6 Coprimality Lock (primality-free): for any even `k`, `gcd(d, 6) = 1`. -/
def EvenKGcdSixEqOne : Prop :=
  ∀ (ds : List Nat),
    ds.length % 2 = 0 →
    ds.Pairwise (fun a b => Nat.gcd a b = 1) →
    (2 * ds.prod) ∣ (oddProd ds - 1) →
    ∀ d ∈ ds, Nat.gcd d 6 = 1

/-- Quotient Parity (primality-free): for any even `k`, `m` is even. -/
def EvenKQuotientEven : Prop :=
  ∀ (ds : List Nat) (m : Nat),
    ds.length % 2 = 0 →
    ds.Pairwise (fun a b => Nat.gcd a b = 1) →
    oddProd ds - 1 = 2 * m * ds.prod →
    m % 2 = 0

/-- Prime-factor Mod-6 Lock: for any even `k` with `2*d + 1` prime, `d > 1 → d ≡ 5 (mod 6)`. -/
def EvenKPrimeMod6Five : Prop :=
  ∀ (ds : List Nat),
    ds.length % 2 = 0 →
    ds.Pairwise (fun a b => Nat.gcd a b = 1) →
    (∀ d ∈ ds, NatPrime (2 * d + 1)) →
    (2 * ds.prod) ∣ (oddProd ds - 1) →
    ∀ d ∈ ds, 1 < d → d % 6 = 5

/-- Quotient Mod-6 Lock (`d_1 > 1`): for even `k` with `2*d + 1` prime and all `d > 1`, `6 ∣ m`. -/
def EvenKQuotientMod6Gt1 : Prop :=
  ∀ (ds : List Nat) (m : Nat),
    ds.length % 2 = 0 →
    ds.Pairwise (fun a b => Nat.gcd a b = 1) →
    (∀ d ∈ ds, NatPrime (2 * d + 1)) →
    (∀ d ∈ ds, 1 < d) →
    oddProd ds - 1 = 2 * m * ds.prod →
    m % 6 = 0

/-- Quotient Mod-6 Lock (`d_1 = 1`): for even `k` with `ds = 1 :: rest` and `2*d + 1` prime, `m ≡ 2 (mod 6)`. -/
def EvenKQuotientMod6Eq1 : Prop :=
  ∀ (rest : List Nat) (m : Nat),
    (1 :: rest).length % 2 = 0 →
    (1 :: rest).Pairwise (fun a b => Nat.gcd a b = 1) →
    (∀ d ∈ (1 :: rest), NatPrime (2 * d + 1)) →
    (∀ d ∈ rest, 1 < d) →
    oddProd (1 :: rest) - 1 = 2 * m * (1 :: rest).prod →
    m % 6 = 2

def Witness561 : Prop :=
  NatPrime 3 ∧ NatPrime 11 ∧ NatPrime 17 ∧
  Nat.gcd 1 5 = 1 ∧ Nat.gcd 1 8 = 1 ∧ Nat.gcd 5 8 = 1 ∧
  (2 * 1 * 5 * 8) ∣ (3 * 11 * 17 - 1)

def Witness6601 : Prop :=
  NatPrime 7 ∧ NatPrime 23 ∧ NatPrime 41 ∧
  Nat.gcd 3 11 = 1 ∧ Nat.gcd 3 20 = 1 ∧ Nat.gcd 11 20 = 1 ∧
  (2 * 3 * 11 * 20) ∣ (7 * 23 * 41 - 1)

def WitnessLucas2015 : Prop :=
  NatPrime 5 ∧ NatPrime 13 ∧ NatPrime 31 ∧
  Nat.gcd 3 7 = 1 ∧ Nat.gcd 3 16 = 1 ∧ Nat.gcd 7 16 = 1 ∧
  (2 * 3 * 7 * 16) ∣ (5 * 13 * 31 + 1)

def WitnessLucas30222023 : Prop :=
  NatPrime 13 ∧ NatPrime 23 ∧ NatPrime 61 ∧ NatPrime 1657 ∧
  Nat.gcd 7 12 = 1 ∧ Nat.gcd 7 31 = 1 ∧ Nat.gcd 7 829 = 1 ∧
  Nat.gcd 12 31 = 1 ∧ Nat.gcd 12 829 = 1 ∧ Nat.gcd 31 829 = 1 ∧
  (2 * 7 * 12 * 31 * 829) ∣ (13 * 23 * 61 * 1657 + 1)

def WitnessLucas193849487 : Prop :=
  NatPrime 13 ∧ NatPrime 17 ∧ NatPrime 661 ∧ NatPrime 1327 ∧
  Nat.gcd 7 9 = 1 ∧ Nat.gcd 7 331 = 1 ∧ Nat.gcd 7 664 = 1 ∧
  Nat.gcd 9 331 = 1 ∧ Nat.gcd 9 664 = 1 ∧ Nat.gcd 331 664 = 1 ∧
  (2 * 7 * 9 * 331 * 664) ∣ (13 * 17 * 661 * 1327 + 1)

/-- Open Conjecture: for all `k ≥ 3`, `561` and `6601` are the only
    minimally non-cyclic Carmichael numbers. (Pure `Prop` definition; unproved.) -/
def OpenConjecture : Prop :=
  ∀ (ds : List Nat),
    3 ≤ ds.length →
    ds.Pairwise (· < ·) →
    ds.Pairwise (fun a b => Nat.gcd a b = 1) →
    (∀ d ∈ ds, 1 ≤ d ∧ NatPrime (2 * d + 1)) →
    (2 * ds.prod) ∣ ((ds.map (fun d => 2 * d + 1)).prod - 1) →
    ds = [1, 5, 8] ∨ ds = [3, 11, 20]

end MinimallyNonCyclicStatement
