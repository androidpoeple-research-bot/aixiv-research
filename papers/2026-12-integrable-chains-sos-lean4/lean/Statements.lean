/-
  Statements.lean
  Clean, human-auditable mathematical specifications for:
    - Theorem 1: 3-Particle Periodic Toda Lattice Lax integrability,
                 spectral curve, Casimir invariance, and Liouville involution.
    - Theorem 2: Non-integrable quartic Toda deformation obstruction and
                 sharp if-and-only-if Toda-FPUT SOS stability threshold.
    - Theorem 3: Spin-1 Lai-Sutherland and fused Takhtajan-Babujian
                 spectral-parameter Yang-Baxter equations and Temperley-Lieb algebra.
    - Theorem 4: Exact rational LDL^T SOS thermodynamic ground-state bounds
                 across integrable and non-integrable points of the spin-1 BLBQ chain.
  Pure Lean 4 Init only (zero Mathlib, zero sorry, zero native_decide).
-/

namespace NlinSi

/-- Exact rational number represented as num / den with den > 0. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace Q

def ofInt (z : Int) : Q := ⟨z, 1, by omega⟩
def zero : Q := ofInt 0
def one : Q := ofInt 1

def frac (p : Int) (q : Nat) (hq : 0 < q := by omega) : Q := ⟨p, q, hq⟩

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Neg Q := ⟨neg⟩
instance : OfNat Q n := ⟨ofInt (Int.ofNat n)⟩

/-- Exact mathematical equality of rationals: a.num * b.den = b.num * a.den. -/
def eq (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Exact mathematical ordering of rationals: a.num * b.den ≤ b.num * a.den. -/
def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Strict mathematical ordering of rationals. -/
def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

def eqb (a b : Q) : Bool := decide (a.num * (b.den : Int) = b.num * (a.den : Int))
def leb (a b : Q) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

theorem eq_of_eqb {a b : Q} (h : eqb a b = true) : eq a b := by unfold eq; exact of_decide_eq_true h
theorem le_of_leb {a b : Q} (h : leb a b = true) : le a b := by unfold le; exact of_decide_eq_true h

def sumFin {n : Nat} (f : Fin n → Q) : Q :=
  let rec go (k : Nat) (hk : k ≤ n) (acc : Q) : Q :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (by omega) (acc + f ⟨k', by omega⟩)
  go n (Nat.le_refl n) zero

end Q

-- ============================================================
-- Pillar I: 3-Particle Periodic Toda Lattice & Toda-FPUT
-- ============================================================

/-- Flaschka-Moerbeke 3x3 Lax matrix L(lam) multiplied by lam to clear lam^{-1}:
    L_scaled(a,b,lam) = lam * L(lam). -/
def todaLScaled (a1 a2 a3 b1 b2 b3 lam : Q) : Fin 3 → Fin 3 → Q
  | ⟨0, _⟩, ⟨0, _⟩ => lam * b1
  | ⟨0, _⟩, ⟨1, _⟩ => lam * a1
  | ⟨0, _⟩, ⟨2, _⟩ => a3
  | ⟨1, _⟩, ⟨0, _⟩ => lam * a1
  | ⟨1, _⟩, ⟨1, _⟩ => lam * b2
  | ⟨1, _⟩, ⟨2, _⟩ => lam * a2
  | ⟨2, _⟩, ⟨0, _⟩ => lam * lam * a3
  | ⟨2, _⟩, ⟨1, _⟩ => lam * a2
  | ⟨2, _⟩, ⟨2, _⟩ => lam * b3

/-- Companion matrix B(lam) multiplied by 2*lam: B_scaled = 2 * lam * B(lam). -/
def todaBScaled (a1 a2 a3 lam : Q) : Fin 3 → Fin 3 → Q
  | ⟨0, _⟩, ⟨0, _⟩ => Q.zero
  | ⟨0, _⟩, ⟨1, _⟩ => lam * a1
  | ⟨0, _⟩, ⟨2, _⟩ => -a3
  | ⟨1, _⟩, ⟨0, _⟩ => -(lam * a1)
  | ⟨1, _⟩, ⟨1, _⟩ => Q.zero
  | ⟨1, _⟩, ⟨2, _⟩ => lam * a2
  | ⟨2, _⟩, ⟨0, _⟩ => lam * lam * a3
  | ⟨2, _⟩, ⟨1, _⟩ => -(lam * a2)
  | ⟨2, _⟩, ⟨2, _⟩ => Q.zero

/-- Time derivative of L(lam) multiplied by 2 * lam^2 (matching [L_scaled, B_scaled]). -/
def todaLdotScaled (a1 a2 a3 b1 b2 b3 lam : Q) : Fin 3 → Fin 3 → Q :=
  let da1 := a1 * (b1 - b2) -- 2 * da1/dt
  let da2 := a2 * (b2 - b3) -- 2 * da2/dt
  let da3 := a3 * (b3 - b1) -- 2 * da3/dt
  let db1 := (Q.ofInt 2) * (a3 * a3 - a1 * a1) -- 2 * db1/dt
  let db2 := (Q.ofInt 2) * (a1 * a1 - a2 * a2) -- 2 * db2/dt
  let db3 := (Q.ofInt 2) * (a2 * a2 - a3 * a3) -- 2 * db3/dt
  fun i j => match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => lam * lam * db1
  | ⟨0, _⟩, ⟨1, _⟩ => lam * lam * da1
  | ⟨0, _⟩, ⟨2, _⟩ => lam * da3
  | ⟨1, _⟩, ⟨0, _⟩ => lam * lam * da1
  | ⟨1, _⟩, ⟨1, _⟩ => lam * lam * db2
  | ⟨1, _⟩, ⟨2, _⟩ => lam * lam * da2
  | ⟨2, _⟩, ⟨0, _⟩ => lam * lam * lam * da3
  | ⟨2, _⟩, ⟨1, _⟩ => lam * lam * da2
  | ⟨2, _⟩, ⟨2, _⟩ => lam * lam * db3

def matMul3 (A B : Fin 3 → Fin 3 → Q) (i j : Fin 3) : Q :=
  A i ⟨0, by omega⟩ * B ⟨0, by omega⟩ j +
  A i ⟨1, by omega⟩ * B ⟨1, by omega⟩ j +
  A i ⟨2, by omega⟩ * B ⟨2, by omega⟩ j

def comm3 (A B : Fin 3 → Fin 3 → Q) (i j : Fin 3) : Q :=
  matMul3 A B i j - matMul3 B A i j

/-- Conserved integrals of the 3-particle periodic Toda lattice. -/
def todaC (a1 a2 a3 : Q) : Q := a1 * a2 * a3
def todaI1 (b1 b2 b3 : Q) : Q := b1 + b2 + b3
def todaI2 (a1 a2 a3 b1 b2 b3 : Q) : Q :=
  Q.frac 1 2 * (b1 * b1 + b2 * b2 + b3 * b3) + (a1 * a1 + a2 * a2 + a3 * a3)
def todaI3 (a1 a2 a3 b1 b2 b3 : Q) : Q :=
  Q.frac 1 3 * (b1 * b1 * b1 + b2 * b2 * b2 + b3 * b3 * b3) +
  a1 * a1 * (b1 + b2) + a2 * a2 * (b2 + b3) + a3 * a3 * (b3 + b1)

/-- Canonical Flaschka Poisson bracket {f, g} given partial derivatives
    (dfa1, dfa2, dfa3, dfb1, dfb2, dfb3) and (dga1, ..., dgb3). -/
def flaschkaPB (a1 a2 a3 : Q)
    (dfa1 dfa2 dfa3 dfb1 dfb2 dfb3 : Q)
    (dga1 dga2 dga3 dgb1 dgb2 dgb3 : Q) : Q :=
  Q.frac 1 2 * (
    a1 * ((dfa1 * dgb1 - dfb1 * dga1) - (dfa1 * dgb2 - dfb2 * dga1)) +
    a2 * ((dfa2 * dgb2 - dfb2 * dga2) - (dfa2 * dgb3 - dfb3 * dga2)) +
    a3 * ((dfa3 * dgb3 - dfb3 * dga3) - (dfa3 * dgb1 - dfb1 * dga3))
  )

/-- Determinant of a 3x3 matrix over Q. -/
def det3 (M : Fin 3 → Fin 3 → Q) : Q :=
  M ⟨0, by omega⟩ ⟨0, by omega⟩ * (M ⟨1, by omega⟩ ⟨1, by omega⟩ * M ⟨2, by omega⟩ ⟨2, by omega⟩ - M ⟨1, by omega⟩ ⟨2, by omega⟩ * M ⟨2, by omega⟩ ⟨1, by omega⟩) -
  M ⟨0, by omega⟩ ⟨1, by omega⟩ * (M ⟨1, by omega⟩ ⟨0, by omega⟩ * M ⟨2, by omega⟩ ⟨2, by omega⟩ - M ⟨1, by omega⟩ ⟨2, by omega⟩ * M ⟨2, by omega⟩ ⟨0, by omega⟩) +
  M ⟨0, by omega⟩ ⟨2, by omega⟩ * (M ⟨1, by omega⟩ ⟨0, by omega⟩ * M ⟨2, by omega⟩ ⟨1, by omega⟩ - M ⟨1, by omega⟩ ⟨1, by omega⟩ * M ⟨2, by omega⟩ ⟨0, by omega⟩)

/-- 3-particle Toda-FPUT (alpha, beta) potential V_{alpha,beta}(r1, r2, r3). -/
def todaFputV (alpha beta r1 r2 r3 : Q) : Q :=
  let term (r : Q) : Q :=
    Q.frac 1 2 * (r * r) + Q.frac 1 3 * alpha * (r * r * r) + Q.frac 1 4 * beta * (r * r * r * r)
  term r1 + term r2 + term r3

-- ============================================================
-- Pillar II: Spin-1 BLBQ Yang-Baxter, Temperley-Lieb & SOS
-- ============================================================

/-- Spin-1 bilinear interaction S_1 . S_2 on C^3 x C^3 (basis |+1>, |0>, |-1>). -/
def sdotsInt (i j : Fin 9) : Int :=
  let a := i.val / 3; let b := i.val % 3
  let c := j.val / 3; let d := j.val % 3
  let sz (x : Nat) : Int := if x == 0 then 1 else if x == 2 then -1 else 0
  let diag : Int := if a == c && b == d then sz a * sz b else 0
  let pm : Int := if c == a + 1 && b == d + 1 then 1 else 0
  let mp : Int := if a == c + 1 && d == b + 1 then 1 else 0
  diag + pm + mp

def sdots2Int (i j : Fin 9) : Int :=
  (List.finRange 9).foldl (fun acc k => acc + sdotsInt i k * sdotsInt k j) 0

def eye9Int (i j : Fin 9) : Int := if i == j then 1 else 0

/-- 6 * P2, 6 * P1, 6 * P0 (exact integers, clearing denominators 6, 2, 3). -/
def sixP0Int (i j : Fin 9) : Int := 2 * (sdots2Int i j - eye9Int i j)
def sixP1Int (i j : Fin 9) : Int := -3 * (sdots2Int i j + sdotsInt i j - 2 * eye9Int i j)
def sixP2Int (i j : Fin 9) : Int := sdots2Int i j + 3 * sdotsInt i j + 2 * eye9Int i j

/-- Permutation operator P = P2 - P1 + P0 = (S1.S2)^2 + (S1.S2) - I. -/
def pSwapInt (i j : Fin 9) : Int := sdots2Int i j + sdotsInt i j - eye9Int i j

/-- Exact rational projectors P0, P1, P2 on C^3 x C^3. -/
def P0 (i j : Fin 9) : Q := Q.frac (sixP0Int i j) 6
def P1 (i j : Fin 9) : Q := Q.frac (sixP1Int i j) 6
def P2 (i j : Fin 9) : Q := Q.frac (sixP2Int i j) 6
def Pswap (i j : Fin 9) : Q := Q.ofInt (pSwapInt i j)

/-- Lai-Sutherland SU(3) R-matrix: R_LS(u) = u * I + P. -/
def R_LS (u : Q) (i j : Fin 9) : Q :=
  (if i == j then u else Q.zero) + Pswap i j

/-- Fused Spin-1 Takhtajan-Babujian R-matrix:
    R_TB(u) = (u+1)(u+2) P2 + (u+1)(u-2) P1 + (u-1)(u-2) P0. -/
def R_TB (u : Q) (i j : Fin 9) : Q :=
  (u + Q.one) * (u + Q.ofInt 2) * P2 i j +
  (u + Q.one) * (u - Q.ofInt 2) * P1 i j +
  (u - Q.one) * (u - Q.ofInt 2) * P0 i j

/-- Embeddings of 9x9 operators into 27x27 on sites (1,2), (2,3), (1,3). -/
def embed12 (M : Fin 9 → Fin 9 → Q) (i j : Fin 27) : Q :=
  let a := i.val / 3; let c := i.val % 3
  let b := j.val / 3; let d := j.val % 3
  if c == d then M ⟨a, by omega⟩ ⟨b, by omega⟩ else Q.zero

def embed23 (M : Fin 9 → Fin 9 → Q) (i j : Fin 27) : Q :=
  let a := i.val / 9; let c := i.val % 9
  let b := j.val / 9; let d := j.val % 9
  if a == b then M ⟨c, by omega⟩ ⟨d, by omega⟩ else Q.zero

def embed13 (M : Fin 9 → Fin 9 → Q) (i j : Fin 27) : Q :=
  let i1 := i.val / 9; let i2 := (i.val / 3) % 3; let i3 := i.val % 3
  let j1 := j.val / 9; let j2 := (j.val / 3) % 3; let j3 := j.val % 3
  if i2 == j2 then M ⟨i1 * 3 + i3, by omega⟩ ⟨j1 * 3 + j3, by omega⟩ else Q.zero

def matMul27 (A B : Fin 27 → Fin 27 → Q) (i j : Fin 27) : Q :=
  Q.sumFin (fun k : Fin 27 => A i k * B k j)

/-- Spin-1 Temperley-Lieb generators e1 = 3 P0_{12}, e2 = 3 P0_{23}. -/
def eTL (i j : Fin 9) : Q := Q.ofInt (sdots2Int i j - eye9Int i j)
def eTL1 : Fin 27 → Fin 27 → Q := embed12 eTL
def eTL2 : Fin 27 → Fin 27 → Q := embed23 eTL

/-- 3-site Spin-1 BLBQ cluster Hamiltonian H^(3)(J1, J2) = h_{12} + h_{23}. -/
def hPair (j1 j2 : Q) (i j : Fin 9) : Q :=
  j1 * Q.ofInt (sdotsInt i j) + j2 * Q.ofInt (sdots2Int i j)

def H3 (j1 j2 : Q) (i j : Fin 27) : Q :=
  embed12 (hPair j1 j2) i j + embed23 (hPair j1 j2) i j

/-- Shifted 3-site cluster operator H^(3)(J1, J2) - 2 * e_LB * I_27. -/
def H3Shifted (j1 j2 elb : Q) (i j : Fin 27) : Q :=
  H3 j1 j2 i j - (if i == j then Q.ofInt 2 * elb else Q.zero)

/-- Quadratic form x^T M x on Q^27. -/
def quadForm27 (M : Fin 27 → Fin 27 → Q) (x : Fin 27 → Q) : Q :=
  Q.sumFin (fun i : Fin 27 => Q.sumFin (fun j : Fin 27 => x i * M i j * x j))

/-- SU(3) antisymmetric 3-site singlet vector |Psi_sing> in Q^27. -/
def psiSinglet (i : Fin 27) : Q :=
  match i.val with
  | 5  => Q.one         -- |0,1,2>
  | 7  => Q.ofInt (-1)  -- |0,2,1>
  | 11 => Q.ofInt (-1)  -- |1,0,2>
  | 15 => Q.one         -- |1,2,0>
  | 19 => Q.one         -- |2,0,1>
  | 21 => Q.ofInt (-1)  -- |2,1,0>
  | _  => Q.zero

end NlinSi
