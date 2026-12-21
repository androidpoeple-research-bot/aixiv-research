/-
  BootstrapSOS/Statements.lean
  Clean, human-auditable definitions for:
    1. Exact rationals Q and linearly ordered fields F (e.g. ℝ).
    2. 1D Quantum Mechanics moment states for H = p^2 + μ x^2 + g x^4
       satisfying the Han–Hartnoll–Kruthoff (HHK) recursion and Hankel positivity.
    3. 0D Hermitian One-Matrix Model large-N planar states for V(X) = 1/2 X^2 + (g/4) X^4
       satisfying the Schwinger–Dyson loop equations and Hankel positivity.
  Pure Lean 4 Init only — zero Mathlib, zero sorry, zero custom axioms.
-/

namespace BootstrapSOS

/-- Exact rational number represented as num / den with den > 0. -/
structure Q where
  num : Int
  den : Nat
  hden : 0 < den
deriving DecidableEq, Repr

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨Int.ofNat n, 1, Nat.zero_lt_one⟩

def rat (n : Int) (d : Nat) (h : 0 < d := by decide) : Q := ⟨n, d, h⟩

def reduce (q : Q) : Q :=
  let g := Nat.gcd q.num.natAbs q.den
  if hg : 0 < g then
    ⟨q.num / Int.ofNat g, q.den / g, Nat.div_pos (Nat.le_of_dvd q.hden (Nat.gcd_dvd_right _ _)) hg⟩
  else q

def add (a b : Q) : Q :=
  reduce ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.hden⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  reduce ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def inv (a : Q) (h : a.num ≠ 0) : Q :=
  if 0 < a.num then
    ⟨Int.ofNat a.den, a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else
    ⟨-Int.ofNat a.den, a.num.natAbs, Int.natAbs_pos.mpr h⟩

def divPos (a b : Q) (hb : 0 < b.num) : Q :=
  reduce ⟨a.num * Int.ofNat b.den, a.den * b.num.natAbs,
    Nat.mul_pos a.hden (Int.natAbs_pos.mpr (Int.ne_of_gt hb))⟩

def isPos (a : Q) : Bool := decide (0 < a.num)
def isNonneg (a : Q) : Bool := decide (0 ≤ a.num)
def eqQ (a b : Q) : Bool := decide (a.num * Int.ofNat b.den = b.num * Int.ofNat a.den)
def ltQ (a b : Q) : Bool := decide (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den)
def leQ (a b : Q) : Bool := decide (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den)

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Neg Q := ⟨neg⟩
instance : OfNat Q n := ⟨ofNat n⟩

end Q

/-- Standard axioms of a linearly ordered field (satisfied by ℝ and ℚ). -/
class OrderedField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  le : F → F → Prop
  lt : F → F → Prop
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  zero_lt_one : lt zero one
  le_refl : ∀ a : F, le a a
  le_trans : ∀ {a b c : F}, le a b → le b c → le a c
  le_total : ∀ a b : F, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : F, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ {a b : F}, le a b → ∀ c : F, le (add c a) (add c b)
  mul_nonneg : ∀ {a b : F}, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ {a b : F}, lt zero a → lt zero b → lt zero (mul a b)

section FieldOps

variable {F : Type} [OrderedField F]

def fAdd (a b : F) : F := OrderedField.add a b
def fNeg (a : F) : F := OrderedField.neg a
def fSub (a b : F) : F := fAdd a (fNeg b)
def fMul (a b : F) : F := OrderedField.mul a b
def fInv (a : F) : F := OrderedField.inv a
def fDiv (a b : F) : F := fMul a (fInv b)
def fZero : F := OrderedField.zero
def fOne : F := OrderedField.one
def fLe (a b : F) : Prop := OrderedField.le a b
def fLt (a b : F) : Prop := OrderedField.lt a b

def ofNatF : Nat → F
  | 0 => fZero
  | n + 1 => fAdd (ofNatF n) fOne

def ofIntF : Int → F
  | Int.ofNat n => ofNatF n
  | Int.negSucc n => fNeg (ofNatF (n + 1))

/-- Canonical embedding of exact rational Q into any OrderedField F. -/
def ofQ (q : Q) : F := fDiv (ofIntF q.num) (ofNatF q.den)

/-- Natural-number power in F. -/
def fPow (x : F) : Nat → F
  | 0 => fOne
  | n + 1 => fMul x (fPow x n)

/-- Inner sum for Hankel quadratic form. -/
def hankelRow (t : Nat → F) (off : Nat) (i : Nat) (vi : F) : Nat → List F → F
  | _, [] => fZero
  | j, vj :: rest => fAdd (fMul (fMul vi vj) (t (i + j + off))) (hankelRow t off i vi (j + 1) rest)

/-- Outer sum for Hankel quadratic form: ∑_{i,j} v_i v_j t(i + j + off). -/
def hankelQuadAux (t : Nat → F) (off : Nat) (allV : List F) : Nat → List F → F
  | _, [] => fZero
  | i, vi :: rest => fAdd (hankelRow t off i vi 0 allV) (hankelQuadAux t off allV (i + 1) rest)

def hankelQuad (t : Nat → F) (off : Nat) (v : List F) : F :=
  hankelQuadAux t off v 0 v

/-- Finite sum ∑_{k=0}^{n-1} f k in F. -/
def sumF (f : Nat → F) : Nat → F
  | 0 => fZero
  | n + 1 => fAdd (sumF f n) (f n)

end FieldOps

/--
  1D Quantum Mechanics eigenstate moment sequence for H = p^2 + μ x^2 + g x^4 (with g > 0).
  Here `t k` represents the even moment ⟨ψ | x^{2k} | ψ⟩ of a normalized eigenstate
  with energy `E : F` (an arbitrary element of the ordered field F, e.g. ℝ).
  - `norm`: ⟨1⟩ = 1.
  - `hhk`: Exact Han–Hartnoll–Kruthoff (2020) recursion for s = 2m - 1 (m ≥ 1):
      4 g (2m + 1) t(m + 1) = 4 (2m - 1) E t(m - 1)
                              + (2m - 1)(2m - 2)(2m - 3) t(m - 2)
                              - 4 μ (2m) t(m).
  - `hankel_even_psd`: ⟨(∑ v_i x^{2i})^2⟩ ≥ 0 for every polynomial vector v.
  - `hankel_odd_psd`:  ⟨(∑ v_i x^{2i+1})^2⟩ ≥ 0 for every polynomial vector v.
-/
structure QMMomentState (F : Type) [OrderedField F] (mu g : Q) (E : F) where
  t : Nat → F
  norm : t 0 = fOne
  hhk_one : fMul (fMul (ofNatF 12) (ofQ g)) (t 2) =
    fSub (fMul (ofNatF 4) (fMul E (t 0))) (fMul (fMul (ofNatF 8) (ofQ mu)) (t 1))
  hhk_step : ∀ m : Nat, m ≥ 2 →
    fMul (fMul (ofNatF (4 * (2 * m + 1))) (ofQ g)) (t (m + 1)) =
      fAdd
        (fSub
          (fMul (ofNatF (4 * (2 * m - 1))) (fMul E (t (m - 1))))
          (fMul (fMul (ofNatF (4 * (2 * m))) (ofQ mu)) (t m)))
        (fMul (ofNatF ((2 * m - 1) * (2 * m - 2) * (2 * m - 3))) (t (m - 2)))
  hankel_even_psd : ∀ v : List F, fLe fZero (hankelQuad t 0 v)
  hankel_odd_psd : ∀ v : List F, fLe fZero (hankelQuad t 1 v)

/--
  0D Hermitian One-Matrix Model large-N planar moment sequence for V(X) = (1/2) X^2 + (g/4) X^4 (g > 0)
  in the Z_2-symmetric phase (odd moments vanish).
  Here `t k` represents t_{2k} = lim_{N → ∞} ⟨(1/N) Tr X^{2k}⟩.
  - `norm`: t_0 = 1.
  - `loop_eq`: Exact planar Schwinger–Dyson (loop) equation for m ≥ 1:
      t_m + g * t_{m+1} = ∑_{k=0}^{m-1} t_k * t_{m - 1 - k}.
  - `hankel_even_psd` / `hankel_odd_psd`: positivity of the planar Hankel moment matrix.
-/
structure MatrixModelPlanarState (F : Type) [OrderedField F] (g : Q) where
  t : Nat → F
  norm : t 0 = fOne
  loop_eq : ∀ m : Nat, m ≥ 1 →
    fAdd (t m) (fMul (ofQ g) (t (m + 1))) = sumF (fun k => fMul (t k) (t (m - 1 - k))) m
  hankel_even_psd : ∀ v : List F, fLe fZero (hankelQuad t 0 v)
  hankel_odd_psd : ∀ v : List F, fLe fZero (hankelQuad t 1 v)

end BootstrapSOS
