/-!
# Statements: 2D Centered-Square Antiferromagnetic Heisenberg Model

Clean, human-readable mathematical definitions and main theorem statements for the
2D classical Heisenberg model on the centered-square lattice
(Paul & Refael 2026, arXiv:2605.06784v2, Sec. III.1).

This file contains ZERO certificate data, ZERO proof tactics, and ZERO weakened hypotheses.
All bounds hold universally over any linearly ordered commutative ring `R` (including ℝ and ℚ),
for every periodic `Lx × Ly` torus (`Lx, Ly ≥ 1`), and every valid unit-vector spin configuration.
-/

namespace CenteredSquare

/-- A linearly ordered commutative ring with a canonical order-preserving `Int` embedding.
    Instantiated by ℝ, ℚ, ℤ, and any ordered field. -/
class OrderedCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  ofInt : Int → R
  add_comm : ∀ a b : R, add a b = add b a
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_neg_cancel : ∀ a : R, add a (neg a) = zero
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  ofInt_zero : ofInt 0 = zero
  ofInt_one : ofInt 1 = one
  ofInt_add : ∀ m n : Int, ofInt (m + n) = add (ofInt m) (ofInt n)
  ofInt_neg : ∀ n : Int, ofInt (-n) = neg (ofInt n)
  ofInt_mul : ∀ m n : Int, ofInt (m * n) = mul (ofInt m) (ofInt n)
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  le_total : ∀ a b : R, le a b ∨ le b a
  add_le_add_left : ∀ a b c : R, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : R, le zero a → le zero b → le zero (mul a b)
  ofInt_nonneg : ∀ n : Int, 0 ≤ n → le zero (ofInt n)
  le_of_mul_pos : ∀ (k : Int), 0 < k → ∀ a b : R,
    le (mul (ofInt k) a) (mul (ofInt k) b) → le a b

/-- An ordered field extends `OrderedCommRing` with multiplicative inverses of nonzero elements. -/
class OrderedField (R : Type) extends OrderedCommRing R where
  inv : R → R
  mul_inv_cancel : ∀ a : R, a ≠ zero → mul a (inv a) = one
  ofInt_ne_zero : ∀ n : Int, n ≠ 0 → ofInt n ≠ zero

/-- Three-dimensional classical spin vector over `R`. -/
structure Vec3 (R : Type) where
  x : R
  y : R
  z : R

namespace Vec3

variable {R : Type} [OrderedCommRing R]

def dot (u v : Vec3 R) : R :=
  OrderedCommRing.add
    (OrderedCommRing.add
      (OrderedCommRing.mul u.x v.x)
      (OrderedCommRing.mul u.y v.y))
    (OrderedCommRing.mul u.z v.z)

def normSq (u : Vec3 R) : R :=
  dot u u

/-- Unit-sphere constraint `‖S‖² = 1` (i.e. `S ∈ S²`). -/
def IsUnitSpin (u : Vec3 R) : Prop :=
  normSq u = OrderedCommRing.one

end Vec3

/-- Periodic spin configuration on an `Lx × Ly` centered-square torus (`n_s = 2` sites per cell):
    `A x y` is the corner spin (coordination 8) and `B x y` is the center spin (coordination 4). -/
structure CenteredSquareConfig (R : Type) (Lx Ly : Nat) where
  A : Fin Lx → Fin Ly → Vec3 R
  B : Fin Lx → Fin Ly → Vec3 R

/-- Every spin on the `Lx × Ly` torus lies on the unit sphere `S²` (`‖S_i‖² = 1`). -/
def IsValidConfig {R : Type} [OrderedCommRing R] {Lx Ly : Nat}
    (cfg : CenteredSquareConfig R Lx Ly) : Prop :=
  (∀ (x : Fin Lx) (y : Fin Ly), Vec3.IsUnitSpin (cfg.A x y)) ∧
  (∀ (x : Fin Lx) (y : Fin Ly), Vec3.IsUnitSpin (cfg.B x y))

/-- Finite sum `∑_{i=0}^{n-1} f(i)` over `R`. -/
def sumNat {R : Type} [OrderedCommRing R] : Nat → (Nat → R) → R
  | 0, _ => OrderedCommRing.zero
  | n + 1, f => OrderedCommRing.add (sumNat n f) (f n)

/-- Periodic torus index wrapper `i ↦ i mod L`. -/
def wrapFin (L : Nat) (hL : 0 < L) (i : Nat) : Fin L :=
  ⟨i % L, Nat.mod_lt i hL⟩

/-- Local per-unit-cell Hamiltonian contribution scaled by `j1Den * j2Den`:
    `j1Num * j2Den * (A_{x,y}·A_{x+1,y} + A_{x,y}·A_{x,y+1})
     + j2Num * j1Den * B_{x,y}·(A_{x,y} + A_{x+1,y} + A_{x,y+1} + A_{x+1,y+1})`.
    Dividing by `2 * j1Den * j2Den` gives the exact per-site energy density `ℰ_{x,y}` (since `n_s = 2`). -/
def cellEnergyScaled {R : Type} [OrderedCommRing R] {Lx Ly : Nat}
    (hLx : 0 < Lx) (hLy : 0 < Ly)
    (j1Num j1Den j2Num j2Den : Int)
    (cfg : CenteredSquareConfig R Lx Ly) (x y : Nat) : R :=
  let ix  := wrapFin Lx hLx x
  let ixp := wrapFin Lx hLx (x + 1)
  let iy  := wrapFin Ly hLy y
  let iyp := wrapFin Ly hLy (y + 1)
  let a00 := cfg.A ix iy
  let a10 := cfg.A ixp iy
  let a01 := cfg.A ix iyp
  let a11 := cfg.A ixp iyp
  let b00 := cfg.B ix iy
  let t1 := OrderedCommRing.mul (OrderedCommRing.ofInt (j1Num * j2Den))
    (OrderedCommRing.add (Vec3.dot a00 a10) (Vec3.dot a00 a01))
  let t2 := OrderedCommRing.mul (OrderedCommRing.ofInt (j2Num * j1Den))
    (OrderedCommRing.add
      (OrderedCommRing.add (Vec3.dot b00 a00) (Vec3.dot b00 a10))
      (OrderedCommRing.add (Vec3.dot b00 a01) (Vec3.dot b00 a11)))
  OrderedCommRing.add t1 t2

/-- Total scaled Hamiltonian energy summed over all `Lx * Ly` unit cells on the periodic torus. -/
def totalEnergyScaled {R : Type} [OrderedCommRing R] {Lx Ly : Nat}
    (hLx : 0 < Lx) (hLy : 0 < Ly)
    (j1Num j1Den j2Num j2Den : Int)
    (cfg : CenteredSquareConfig R Lx Ly) : R :=
  sumNat Lx (fun x => sumNat Ly (fun y =>
    cellEnergyScaled hLx hLy j1Num j1Den j2Num j2Den cfg x y))

/-- Exact denominator-cleared statement of the thermodynamic-limit per-site energy density
    lower bound `ℰ(cfg) ≥ lamNum / lamDen`:
      `lamDen * totalEnergyScaled(cfg) ≥ (2 * j1Den * j2Den * lamNum) * (Lx * Ly)`. -/
def EnergyDensityLowerBound
    (j1Num j1Den j2Num j2Den lamNum lamDen : Int) : Prop :=
  ∀ {R : Type} [OrderedCommRing R] {Lx Ly : Nat} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (cfg : CenteredSquareConfig R Lx Ly),
    IsValidConfig cfg →
    OrderedCommRing.le
      (OrderedCommRing.ofInt (2 * j1Den * j2Den * lamNum * Int.ofNat (Lx * Ly)))
      (OrderedCommRing.mul (OrderedCommRing.ofInt lamDen)
        (totalEnergyScaled hLx hLy j1Num j1Den j2Num j2Den cfg))

/-- Exact denominator-cleared statement of a thermodynamic-limit variational upper bound
    attained by an explicit valid `2 × 2`-periodic unit-vector spin configuration over any
    ordered field `R` (hence valid in ℝ and ℚ, and tiled to any `(2m) × (2n)` torus). -/
def EnergyDensityUpperBoundAttained
    (j1Num j1Den j2Num j2Den lamNum lamDen : Int) : Prop :=
  ∀ {R : Type} [OrderedField R],
    ∃ (cfg : CenteredSquareConfig R 2 2),
      IsValidConfig cfg ∧
      OrderedCommRing.mul (OrderedCommRing.ofInt lamDen)
        (totalEnergyScaled (by decide : 0 < 2) (by decide : 0 < 2)
          j1Num j1Den j2Num j2Den cfg) =
      OrderedCommRing.ofInt (2 * j1Den * j2Den * lamNum * 4)

-- ============================================================================
-- Main Theorem Statements (clean, certificate-free)
-- ============================================================================

/-- J1 = 1, J2 = 1/2 (frustrated canted phase; LT = -2.0 fails): exact bound e ≥ -9/8. -/
def stmt_J2_1_2_lower : Prop := EnergyDensityLowerBound 1 1 1 2 (-9) 8

/-- J1 = 1, J2 = 1 (frustrated 120°-canted phase; LT = -2.0 fails): exact bound e ≥ -3/2. -/
def stmt_J2_1_lower : Prop := EnergyDensityLowerBound 1 1 1 1 (-3) 2

/-- J1 = 1, J2 = 6/5 (Pythagorean 3-4-5 canted phase; LT = -2.0 fails): exact bound e ≥ -43/25. -/
def stmt_J2_6_5_lower : Prop := EnergyDensityLowerBound 1 1 6 5 (-43) 25

/-- J1 = 1, J2 = 6/5: exact variational upper bound e = -43/25 attained by a valid S² config. -/
def stmt_J2_6_5_upper : Prop := EnergyDensityUpperBoundAttained 1 1 6 5 (-43) 25

/-- J1 = 1, J2 = 3/2 (frustrated canted phase; LT = -2.1623 fails): exact bound e ≥ -17/8. -/
def stmt_J2_3_2_lower : Prop := EnergyDensityLowerBound 1 1 3 2 (-17) 8

/-- J1 = 1, J2 = 8/5 (Pythagorean 4-3-5 canted phase; LT = -2.3526 fails): exact bound e ≥ -57/25. -/
def stmt_J2_8_5_lower : Prop := EnergyDensityLowerBound 1 1 8 5 (-57) 25

/-- J1 = 1, J2 = 8/5: exact variational upper bound e = -57/25 attained by a valid S² config. -/
def stmt_J2_8_5_upper : Prop := EnergyDensityUpperBoundAttained 1 1 8 5 (-57) 25

/-- J1 = 1, J2 = 5/2 (collinear ferrimagnetic phase; LT = -4.0990 fails): exact bound e ≥ -4. -/
def stmt_J2_5_2_lower : Prop := EnergyDensityLowerBound 1 1 5 2 (-4) 1

/-- J1 = 1, J2 = 5/2: exact variational upper bound e = -4 attained by a valid S² config. -/
def stmt_J2_5_2_upper : Prop := EnergyDensityUpperBoundAttained 1 1 5 2 (-4) 1

end CenteredSquare
