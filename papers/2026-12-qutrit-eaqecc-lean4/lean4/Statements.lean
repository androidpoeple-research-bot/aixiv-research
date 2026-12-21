/-
  Statements.lean
  Pure mathematical definitions and theorem statements for qutrit EAQECCs
  constructed via Hermitian self-orthogonal codes over F_9 = F_3[w] / (w^2 + w + 2).

  This file contains NO certificate matrices, NO proof hacks, and NO `sorry`.
-/

namespace QutritEAQECC

/-- Elements of the finite field F_9 = F_3[w] / (w^2 + w + 2),
    where w is a primitive 8th root of unity (w^2 = 1 + 2w, w^4 = 2 = -1). -/
inductive F9 : Type where
  | z0  : F9  -- 0
  | z1  : F9  -- 1
  | z2  : F9  -- 2
  | w   : F9  -- w
  | w1  : F9  -- 1 + w
  | w2  : F9  -- 2 + w
  | tw  : F9  -- 2w
  | tw1 : F9  -- 1 + 2w
  | tw2 : F9  -- 2 + 2w
  deriving DecidableEq, Repr

namespace F9

/-- Exact decomposition into (a, b) in F_3 x F_3 representing a + b*w. -/
def toPair : F9 → Fin 3 × Fin 3
  | z0  => (0, 0)
  | z1  => (1, 0)
  | z2  => (2, 0)
  | w   => (0, 1)
  | w1  => (1, 1)
  | w2  => (2, 1)
  | tw  => (0, 2)
  | tw1 => (1, 2)
  | tw2 => (2, 2)

/-- Inverse of `toPair`. -/
def ofPair : Fin 3 × Fin 3 → F9
  | (0, 0) => z0
  | (1, 0) => z1
  | (2, 0) => z2
  | (0, 1) => w
  | (1, 1) => w1
  | (2, 1) => w2
  | (0, 2) => tw
  | (1, 2) => tw1
  | (2, 2) => tw2

/-- All 9 elements of F_9. -/
def all : List F9 := [z0, z1, z2, w, w1, w2, tw, tw1, tw2]

/-- Addition in F_9 (direct constructor table for fast kernel reduction). -/
def add : F9 → F9 → F9
  | z0,  y => y
  | x,  z0 => x
  | z1, z1 => z2  | z1, z2 => z0  | z1, w  => w1  | z1, w1 => w2  | z1, w2 => w   | z1, tw => tw1 | z1, tw1 => tw2 | z1, tw2 => tw
  | z2, z1 => z0  | z2, z2 => z1  | z2, w  => w2  | z2, w1 => w   | z2, w2 => w1  | z2, tw => tw2 | z2, tw1 => tw  | z2, tw2 => tw1
  | w,  z1 => w1  | w,  z2 => w2  | w,  w  => tw  | w,  w1 => tw1 | w,  w2 => tw2 | w,  tw => z0  | w,  tw1 => z1  | w,  tw2 => z2
  | w1, z1 => w2  | w1, z2 => w   | w1, w  => tw1 | w1, w1 => tw2 | w1, w2 => tw  | w1, tw => z1  | w1, tw1 => z2  | w1, tw2 => z0
  | w2, z1 => w   | w2, z2 => w1  | w2, w  => tw2 | w2, w1 => tw  | w2, w2 => tw1 | w2, tw => z2  | w2, tw1 => z0  | w2, tw2 => z1
  | tw, z1 => tw1 | tw, z2 => tw2 | tw, w  => z0  | tw, w1 => z1  | tw, w2 => z2  | tw, tw => w   | tw, tw1 => w1  | tw, tw2 => w2
  | tw1,z1 => tw2 | tw1,z2 => tw  | tw1,w  => z1  | tw1,w1 => z2  | tw1,w2 => z0  | tw1,tw => w1  | tw1,tw1 => w2  | tw1,tw2 => w
  | tw2,z1 => tw  | tw2,z2 => tw1 | tw2,w  => z2  | tw2,w1 => z0  | tw2,w2 => z1  | tw2,tw => w2  | tw2,tw1 => w   | tw2,tw2 => w1

/-- Additive inverse in F_9. -/
def neg : F9 → F9
  | z0  => z0
  | z1  => z2
  | z2  => z1
  | w   => tw
  | w1  => tw2
  | w2  => tw1
  | tw  => w
  | tw1 => w2
  | tw2 => w1

/-- Multiplication in F_9 = F_3[w] / (w^2 + w + 2), where w^2 = 1 + 2w. -/
def mul : F9 → F9 → F9
  | z0,  _   => z0
  | _,   z0  => z0
  | z1,  y   => y
  | x,   z1  => x
  | z2,  y   => neg y
  | x,   z2  => neg x
  | w  , w   => tw1 | w  , w1  => z1  | w  , w2  => w1  | w  , tw  => w2  | w  , tw1 => tw2 | w  , tw2 => z2 
  | w1 , w   => z1  | w1 , w1  => w2  | w1 , w2  => tw  | w1 , tw  => z2  | w1 , tw1 => w   | w1 , tw2 => tw1
  | w2 , w   => w1  | w2 , w1  => tw  | w2 , w2  => z2  | w2 , tw  => tw2 | w2 , tw1 => z1  | w2 , tw2 => w  
  | tw , w   => w2  | tw , w1  => z2  | tw , w2  => tw2 | tw , tw  => tw1 | tw , tw1 => w1  | tw , tw2 => z1 
  | tw1, w   => tw2 | tw1, w1  => w   | tw1, w2  => z1  | tw1, tw  => w1  | tw1, tw1 => z2  | tw1, tw2 => tw 
  | tw2, w   => z2  | tw2, w1  => tw1 | tw2, w2  => w   | tw2, tw  => z1  | tw2, tw1 => tw  | tw2, tw2 => w2 

/-- Multiplicative inverse in F_9 (with inv 0 = 0 by convention). -/
def inv : F9 → F9
  | z0  => z0
  | z1  => z1
  | z2  => z2
  | w   => w1
  | w1  => w
  | w2  => tw1
  | tw  => tw2
  | tw1 => w2
  | tw2 => tw

/-- Frobenius conjugation x ↦ x^3 over F_3. -/
def conj : F9 → F9
  | z0  => z0
  | z1  => z1
  | z2  => z2
  | w   => tw2
  | w1  => tw
  | w2  => tw1
  | tw  => w1
  | tw1 => w2
  | tw2 => w

/-- Statement of all F_9 field axioms, polynomial relation w^2 + w + 2 = 0,
    and Frobenius conjugation conj(x) = x^3. -/
def FieldAxioms : Prop :=
  (∀ x y : F9, add x y = add y x) ∧
  (∀ x y z : F9, add (add x y) z = add x (add y z)) ∧
  (∀ x : F9, add z0 x = x) ∧
  (∀ x : F9, add x (neg x) = z0) ∧
  (∀ x y : F9, mul x y = mul y x) ∧
  (∀ x y z : F9, mul (mul x y) z = mul x (mul y z)) ∧
  (∀ x : F9, mul z1 x = x) ∧
  (∀ x : F9, x ≠ z0 → mul x (inv x) = z1) ∧
  (∀ x y z : F9, mul x (add y z) = add (mul x y) (mul x z)) ∧
  (z1 ≠ z0) ∧
  (add (add (mul w w) w) z2 = z0) ∧
  (∀ x : F9, conj x = mul (mul x x) x)

end F9

/-- Vectors of length n over F_9. -/
abbrev VecF9 (n : Nat) : Type := Fin n → F9

/-- Matrices of size r × n over F_9. -/
abbrev MatrixF9 (r n : Nat) : Type := Fin r → Fin n → F9

/-- Finite sum over `Fin m` in F_9. -/
def sumFin : {m : Nat} → (Fin m → F9) → F9
  | 0,     _ => F9.z0
  | m + 1, f => F9.add (f ⟨0, Nat.zero_lt_succ m⟩) (sumFin (fun i => f i.succ))

/-- Vector-matrix product x * G for x ∈ F_9^r and G ∈ F_9^{r × n}. -/
def vecMatMul {r n : Nat} (x : VecF9 r) (G : MatrixF9 r n) : VecF9 n :=
  fun j => sumFin (fun i => F9.mul (x i) (G i j))

/-- Hermitian inner product ⟨u, v⟩_H = ∑_{j} u_j * conj(v_j) on F_9^n. -/
def hermitianDot {n : Nat} (u v : VecF9 n) : F9 :=
  sumFin (fun j => F9.mul (u j) (F9.conj (v j)))

/-- Exact Hamming weight of a vector v ∈ F_9^n. -/
def countFin : {m : Nat} → (Fin m → Bool) → Nat
  | 0,     _ => 0
  | m + 1, p => (if p ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) + countFin (fun i => p i.succ)

def HammingWeight {n : Nat} (v : VecF9 n) : Nat :=
  countFin (fun j => decide (v j ≠ F9.z0))

/-- Full row rank: the r rows of G are linearly independent over F_9. -/
def IsFullRank {r n : Nat} (G : MatrixF9 r n) : Prop :=
  ∀ x : VecF9 r, (∀ j : Fin n, vecMatMul x G j = F9.z0) → (∀ i : Fin r, x i = F9.z0)

/-- Exact Hermitian self-orthogonality: G * G^\dagger = 0. -/
def IsHermitianSelfOrthogonal {r n : Nat} (G : MatrixF9 r n) : Prop :=
  ∀ i₁ i₂ : Fin r, hermitianDot (G i₁) (G i₂) = F9.z0

/-- Exact minimum Hamming distance ≥ d over all nonzero codewords in rowspace(G). -/
def MinDistanceAtLeast {r n : Nat} (G : MatrixF9 r n) (d : Nat) : Prop :=
  ∀ x : VecF9 r, (∃ i : Fin r, x i ≠ F9.z0) → HammingWeight (vecMatMul x G) ≥ d

/--
  By the Hermitian EAQECC construction (Wilde–Brun; Galindo et al.; Lemma 1–2 of arXiv:2607.02170v1),
  if D = rowspace(G) is an [n, r, ≥ d]_9 Hermitian self-orthogonal code (G G^\dagger = 0, full rank r),
  then C = D^{\perp_H} has dimension m = n - r, Hull_H(C) = D of dimension h = r,
  c = rank(H H^\dagger) = m - h = n - 2r, κ = n - 2m + c = 0, and pure distance δ = d(D) ≥ d,
  yielding an [[n, 0, ≥ d; c]]_3 qutrit EAQECC.
-/
def ExistsPureZeroRateEAQECC (n r d c : Nat) : Prop :=
  c + 2 * r = n ∧
  ∃ G : MatrixF9 r n,
    IsFullRank G ∧
    IsHermitianSelfOrthogonal G ∧
    MinDistanceAtLeast G d

/-! ### Clean Record Specifications (14 Qutrit EAQECC Lower-Bound Improvements) -/

def Spec_11_0_9_7   : Prop := ExistsPureZeroRateEAQECC 11 2 9  7
def Spec_13_0_11_9  : Prop := ExistsPureZeroRateEAQECC 13 2 11 9
def Spec_11_0_8_5   : Prop := ExistsPureZeroRateEAQECC 11 3 8  5
def Spec_12_0_9_6   : Prop := ExistsPureZeroRateEAQECC 12 3 9  6
def Spec_14_0_11_8  : Prop := ExistsPureZeroRateEAQECC 14 3 11 8
def Spec_18_0_14_12 : Prop := ExistsPureZeroRateEAQECC 18 3 14 12
def Spec_12_0_8_4   : Prop := ExistsPureZeroRateEAQECC 12 4 8  4
def Spec_15_0_10_7  : Prop := ExistsPureZeroRateEAQECC 15 4 10 7
def Spec_16_0_11_8  : Prop := ExistsPureZeroRateEAQECC 16 4 11 8
def Spec_17_0_12_9  : Prop := ExistsPureZeroRateEAQECC 17 4 12 9
def Spec_18_0_13_10 : Prop := ExistsPureZeroRateEAQECC 18 4 13 10
def Spec_19_0_14_11 : Prop := ExistsPureZeroRateEAQECC 19 4 14 11
def Spec_21_0_15_13 : Prop := ExistsPureZeroRateEAQECC 21 4 15 13
def Spec_22_0_16_14 : Prop := ExistsPureZeroRateEAQECC 22 4 16 14

end QutritEAQECC
