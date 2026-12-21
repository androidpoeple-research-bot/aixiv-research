/-!
# Statements: 2D Triangular Bilinear-Biquadratic (BBQ) Heisenberg Model

Clean, certificate-free mathematical specification of the 2D classical frustrated
triangular bilinear-biquadratic Heisenberg model (Paul & Refael 2026,
arXiv:2605.06784v2, Sec. III.2, Eq. 23):

  H = ∑_{⟨ij⟩} [ J · (S_i · S_j) + K · (S_i · S_j)² ],   ‖S_i‖² = 1,

over any linearly ordered commutative ring `R` (e.g. `ℝ`, `ℚ`) and any periodic
`Lx × Ly` triangular torus (`Lx, Ly ≥ 1`). Every undirected nearest-neighbor bond
of the triangular lattice belongs to a unique up-triangle
`Δ(x, y) = {(x, y), (x+1, y), (x, y+1)}`, so summing `h_Δ` over all `Lx * Ly`
up-triangles yields the exact total energy.
-/

namespace TriangularBBQ

/-- Minimal linearly ordered commutative ring axioms (satisfied by `ℝ`, `ℚ`, etc.)
    with zero external dependencies. -/
class OrderedCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg_cancel : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  le_total : ∀ a b : R, le a b ∨ le b a
  add_le_add_left : ∀ a b c : R, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : R, le zero a → le zero b → le zero (mul a b)
  ofInt : Int → R
  ofInt_zero : ofInt 0 = zero
  ofInt_one : ofInt 1 = one
  ofInt_add : ∀ m n : Int, ofInt (m + n) = add (ofInt m) (ofInt n)
  ofInt_neg : ∀ m : Int, ofInt (-m) = neg (ofInt m)
  ofInt_mul : ∀ m n : Int, ofInt (m * n) = mul (ofInt m) (ofInt n)
  ofInt_nonneg : ∀ m : Int, 0 ≤ m → le zero (ofInt m)
  le_of_mul_pos : ∀ (m : Int), 0 < m → ∀ a b : R, le (mul (ofInt m) a) (mul (ofInt m) b) → le a b

/-- Linearly ordered field axioms (for constructing exact rational spin configurations on `S²`). -/
class OrderedField (R : Type) extends OrderedCommRing R where
  inv : R → R
  mul_inv_cancel : ∀ a : R, a ≠ zero → mul a (inv a) = one
  ofInt_ne_zero : ∀ m : Int, m ≠ 0 → ofInt m ≠ zero

/-- Classical 3-component spin vector `S = (x, y, z) ∈ R³`. -/
structure Vec3 (R : Type) where
  x : R
  y : R
  z : R

namespace Vec3

variable {R : Type} [OrderedCommRing R]

/-- Euclidean dot product `u · v = u_x v_x + u_y v_y + u_z v_z`. -/
def dot (u v : Vec3 R) : R :=
  OrderedCommRing.add
    (OrderedCommRing.add (OrderedCommRing.mul u.x v.x) (OrderedCommRing.mul u.y v.y))
    (OrderedCommRing.mul u.z v.z)

/-- Squared Euclidean norm `‖u‖² = u · u`. -/
def normSq (u : Vec3 R) : R := dot u u

/-- Unit-sphere constraint `‖u‖² = 1` (`u ∈ S²`). -/
def IsUnitSpin (u : Vec3 R) : Prop := normSq u = OrderedCommRing.one

end Vec3

/-- Periodic coordinate wrap `(i % L)` as `Fin L`. -/
def wrapFin (L : Nat) (hL : 0 < L) (i : Nat) : Fin L :=
  ⟨i % L, Nat.mod_lt i hL⟩

/-- Finite sum `∑_{i=0}^{n-1} f i` in `OrderedCommRing R`. -/
def sumNat {R : Type} [OrderedCommRing R] : Nat → (Nat → R) → R
  | 0, _ => OrderedCommRing.zero
  | n + 1, f => OrderedCommRing.add (sumNat n f) (f n)

/-- Spin configuration on a periodic `Lx × Ly` 2D triangular lattice (`n_s = 1` site/unit cell). -/
structure TriangularConfig (R : Type) (Lx Ly : Nat) where
  S : Fin Lx → Fin Ly → Vec3 R

/-- Validity predicate: every spin on the periodic `Lx × Ly` triangular torus lies on `S²`. -/
def IsValidConfig {R : Type} [OrderedCommRing R] {Lx Ly : Nat}
    (cfg : TriangularConfig R Lx Ly) : Prop :=
  ∀ x y, Vec3.IsUnitSpin (cfg.S x y)

/-- Exact up-triangle bilinear-biquadratic local energy at cell `(x, y)`, cleared of
    coupling denominators `(jDen, kDen)`:
      `h_scaled(x, y) = (jNum * kDen) * (g01 + g12 + g20) + (kNum * jDen) * (g01² + g12² + g20²)`
    where `g01 = S(x,y)·S(x+1,y)`, `g12 = S(x+1,y)·S(x,y+1)`, `g20 = S(x,y+1)·S(x,y)`. -/
def triangleEnergyScaled {R : Type} [OrderedCommRing R] {Lx Ly : Nat}
    (hLx : 0 < Lx) (hLy : 0 < Ly)
    (jNum jDen kNum kDen : Int)
    (cfg : TriangularConfig R Lx Ly) (x y : Nat) : R :=
  let s0 := cfg.S (wrapFin Lx hLx x) (wrapFin Ly hLy y)
  let s1 := cfg.S (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y)
  let s2 := cfg.S (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1))
  let g01 := Vec3.dot s0 s1
  let g12 := Vec3.dot s1 s2
  let g20 := Vec3.dot s2 s0
  let sq := fun t => OrderedCommRing.mul t t
  let linSum := OrderedCommRing.add (OrderedCommRing.add g01 g12) g20
  let quadSum := OrderedCommRing.add (OrderedCommRing.add (sq g01) (sq g12)) (sq g20)
  OrderedCommRing.add
    (OrderedCommRing.mul (OrderedCommRing.ofInt (jNum * kDen)) linSum)
    (OrderedCommRing.mul (OrderedCommRing.ofInt (kNum * jDen)) quadSum)

/-- Total scaled bilinear-biquadratic Hamiltonian summed over all `Lx * Ly` up-triangles
    (equivalently, all `3 * Lx * Ly` undirected nearest-neighbor bonds of the periodic torus). -/
def totalEnergyScaled {R : Type} [OrderedCommRing R] {Lx Ly : Nat}
    (hLx : 0 < Lx) (hLy : 0 < Ly)
    (jNum jDen kNum kDen : Int)
    (cfg : TriangularConfig R Lx Ly) : R :=
  sumNat Lx (fun x =>
    sumNat Ly (fun y => triangleEnergyScaled hLx hLy jNum jDen kNum kDen cfg x y))

/-- **Thermodynamic-limit energy density lower bound statement** for couplings
    `J = jNum / jDen`, `K = kNum / kDen` and exact rational lower bound `λ = lamNum / lamDen`:
    for EVERY linearly ordered commutative ring `R`, EVERY periodic `Lx × Ly` triangular torus
    (`Lx, Ly ≥ 1`), and EVERY valid unit-vector spin configuration `cfg`,
      `E(cfg) / (Lx * Ly) ≥ lamNum / lamDen`
    (equivalently, cleared of positive denominators `jDen, kDen, lamDen > 0`,
      `lamDen * totalEnergyScaled(cfg) ≥ jDen * kDen * lamNum * (Lx * Ly)`). -/
def BBQEnergyLowerBound (jNum jDen kNum kDen lamNum lamDen : Int) : Prop :=
  ∀ {R : Type} [OrderedCommRing R] {Lx Ly : Nat} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (cfg : TriangularConfig R Lx Ly),
    IsValidConfig cfg →
    OrderedCommRing.le
      (OrderedCommRing.ofInt (jDen * kDen * lamNum * Int.ofNat (Lx * Ly)))
      (OrderedCommRing.mul (OrderedCommRing.ofInt lamDen)
        (totalEnergyScaled hLx hLy jNum jDen kNum kDen cfg))

/-- **Exact thermodynamic-limit upper bound attainment statement**:
    over EVERY linearly ordered field `R`, there exists a valid unit-vector spin configuration
    on a periodic `Lx × Ly` triangular torus whose exact per-site energy density equals `λ`. -/
def BBQEnergyUpperBoundAttained (jNum jDen kNum kDen lamNum lamDen : Int) : Prop :=
  ∀ {R : Type} [OrderedField R],
    ∃ (Lx Ly : Nat) (hLx : 0 < Lx) (hLy : 0 < Ly) (cfg : TriangularConfig R Lx Ly),
      IsValidConfig cfg ∧
      OrderedCommRing.mul (OrderedCommRing.ofInt lamDen)
        (totalEnergyScaled hLx hLy jNum jDen kNum kDen cfg) =
      OrderedCommRing.ofInt (jDen * kDen * lamNum * Int.ofNat (Lx * Ly))

-- ============================================================================
-- Main Theorem Statements Across the Phase Diagram of arXiv:2605.06784v2 Sec. III.2
-- ============================================================================

/-- `θ ≈ 0.2048π`: `(J, K) = (4/5, 3/5)` (120° AFM phase), `e* ≥ -3/4 = -0.75`. -/
abbrev stmt_bbq_120_lower     : Prop := BBQEnergyLowerBound 4 5 3 5 (-3) 4

/-- `θ ≈ 0.2866π`: `(J, K) = (96, 121)` (frustrated non-coplanar AFM umbrella), `e* = -6912/121`. -/
abbrev stmt_bbq_afm_umb_lower : Prop := BBQEnergyLowerBound 96 1 121 1 (-6912) 121
abbrev stmt_bbq_afm_umb_upper : Prop := BBQEnergyUpperBoundAttained 96 1 121 1 (-6912) 121

/-- `θ ≈ 0.2952π`: `(J, K) = (3/5, 4/5)` (frustrated non-coplanar phase), `e* ≥ -27/80 = -0.3375`. -/
abbrev stmt_bbq_frust_afm_lower : Prop := BBQEnergyLowerBound 3 5 4 5 (-27) 80

/-- `θ = 0.5000π`: `(J, K) = (0, 1)` (extensively degenerate orthogonal phase), `e* = 0`. -/
abbrev stmt_bbq_orth_lower    : Prop := BBQEnergyLowerBound 0 1 1 1 0 1
abbrev stmt_bbq_orth_upper    : Prop := BBQEnergyUpperBoundAttained 0 1 1 1 0 1

/-- `θ ≈ 0.7952π`: `(J, K) = (-4/5, 3/5)` (frustrated non-coplanar phase), `e* ≥ -4/5 = -0.80`. -/
abbrev stmt_bbq_frust_fm_lower : Prop := BBQEnergyLowerBound (-4) 5 3 5 (-4) 5

/-- `θ ≈ 0.8369π`: `(J, K) = (-16, 9)` (frustrated non-coplanar FM umbrella), `e* = -64/3`. -/
abbrev stmt_bbq_fm_umb_lower  : Prop := BBQEnergyLowerBound (-16) 1 9 1 (-64) 3
abbrev stmt_bbq_fm_umb_upper  : Prop := BBQEnergyUpperBoundAttained (-16) 1 9 1 (-64) 3

/-- `θ ≈ 0.8743π`: `(J, K) = (-12/13, 5/13)` (ferromagnetic phase), `e* = -21/13`. -/
abbrev stmt_bbq_ferro_lower   : Prop := BBQEnergyLowerBound (-12) 13 5 13 (-21) 13
abbrev stmt_bbq_ferro_upper   : Prop := BBQEnergyUpperBoundAttained (-12) 13 5 13 (-21) 13

end TriangularBBQ
