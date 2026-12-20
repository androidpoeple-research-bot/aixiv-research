import CenteredSquare.Statements
import CenteredSquare.Certificates

/-!
# Proofs: Pure-Kernel Soundness Bridge & Machine-Checked Theorems

Proves:
1. `ldlt_sos_nonneg`: Exact rational/integer `LDLᵀ` with `D_k ≥ 0` implies
   `vᵀ Q v = ∑_k D_k ‖(Lᵀ v)_k‖² ≥ 0` for every spin vector `v : Fin 5 → Vec3 R`
   in any linearly ordered commutative ring `R`.
2. `sumNat_shift_mod`: Exact periodic torus translation invariance for arbitrary `Lx, Ly ≥ 1`.
3. `sos_certificate_sound`: Pure-kernel boolean checker `checkSOSCert c = true` implies
   `EnergyDensityLowerBound` for EVERY valid unit-vector spin configuration on EVERY
   periodic `Lx × Ly` torus.
4. `canted_upper_bound_sound`: Explicit valid `2 × 2`-periodic unit-vector spin configuration
   on `S²` attaining the exact thermodynamic ground-state energy density over any `OrderedField R`.
5. All 6 lower-bound theorems (via `by decide` ONLY) and 3 exact rational upper-bound theorems.
6. `#print axioms` audit on every main theorem (zero `native_decide`, zero `sorry`, zero custom axioms).
-/

namespace CenteredSquare

section RingHelpers

variable {R : Type} [inst : OrderedCommRing R]

local notation "Z" => OrderedCommRing.zero
local notation "O" => OrderedCommRing.one
local infixl:65 " +ᵣ " => OrderedCommRing.add
local prefix:75 "-ᵣ" => OrderedCommRing.neg
local infixl:70 " *ᵣ " => OrderedCommRing.mul
local infix:50 " ≼ " => OrderedCommRing.le
local notation "ι" => OrderedCommRing.ofInt

local instance : Std.Associative (OrderedCommRing.add (R := R)) :=
  ⟨OrderedCommRing.add_assoc⟩
local instance : Std.Commutative (OrderedCommRing.add (R := R)) :=
  ⟨OrderedCommRing.add_comm⟩
local instance : Std.Associative (OrderedCommRing.mul (R := R)) :=
  ⟨OrderedCommRing.mul_assoc⟩
local instance : Std.Commutative (OrderedCommRing.mul (R := R)) :=
  ⟨OrderedCommRing.mul_comm⟩

private theorem add_zero (a : R) : a +ᵣ Z = a := by
  rw [OrderedCommRing.add_comm, OrderedCommRing.zero_add]

private theorem neg_add_cancel (a : R) : (-ᵣa) +ᵣ a = Z := by
  rw [OrderedCommRing.add_comm, OrderedCommRing.add_neg_cancel]

private theorem mul_one (a : R) : a *ᵣ O = a := by
  rw [OrderedCommRing.mul_comm, OrderedCommRing.one_mul]

private theorem right_distrib (a b c : R) : (a +ᵣ b) *ᵣ c = (a *ᵣ c) +ᵣ (b *ᵣ c) := by
  rw [OrderedCommRing.mul_comm, OrderedCommRing.left_distrib,
      OrderedCommRing.mul_comm c a, OrderedCommRing.mul_comm c b]

private theorem add_left_cancel {a b c : R} (h : c +ᵣ a = c +ᵣ b) : a = b := by
  have h1 := congrArg (fun x => (-ᵣc) +ᵣ x) h
  rw [← OrderedCommRing.add_assoc, ← OrderedCommRing.add_assoc,
      neg_add_cancel, OrderedCommRing.zero_add, OrderedCommRing.zero_add] at h1
  exact h1

private theorem mul_zero (a : R) : a *ᵣ Z = Z := by
  have h : (a *ᵣ Z) +ᵣ (a *ᵣ Z) = (a *ᵣ Z) +ᵣ Z := by
    rw [← OrderedCommRing.left_distrib, OrderedCommRing.zero_add, add_zero]
  exact add_left_cancel h

private theorem zero_mul (a : R) : Z *ᵣ a = Z := by
  rw [OrderedCommRing.mul_comm, mul_zero]

private theorem mul_neg (a b : R) : a *ᵣ (-ᵣb) = -ᵣ(a *ᵣ b) := by
  have h : (a *ᵣ b) +ᵣ (a *ᵣ (-ᵣb)) = (a *ᵣ b) +ᵣ (-ᵣ(a *ᵣ b)) := by
    rw [← OrderedCommRing.left_distrib, OrderedCommRing.add_neg_cancel, mul_zero,
        OrderedCommRing.add_neg_cancel]
  exact add_left_cancel h

private theorem neg_mul (a b : R) : (-ᵣa) *ᵣ b = -ᵣ(a *ᵣ b) := by
  rw [OrderedCommRing.mul_comm, mul_neg, OrderedCommRing.mul_comm]

private theorem neg_neg (a : R) : -ᵣ(-ᵣa) = a := by
  have h : (-ᵣa) +ᵣ (-ᵣ(-ᵣa)) = (-ᵣa) +ᵣ a := by
    rw [OrderedCommRing.add_neg_cancel, neg_add_cancel]
  exact add_left_cancel h

private theorem neg_mul_neg (a b : R) : (-ᵣa) *ᵣ (-ᵣb) = a *ᵣ b := by
  rw [neg_mul, mul_neg, neg_neg]

private theorem add_le_add_right {a b : R} (c : R) (h : a ≼ b) : (a +ᵣ c) ≼ (b +ᵣ c) := by
  rw [OrderedCommRing.add_comm a c, OrderedCommRing.add_comm b c]
  exact OrderedCommRing.add_le_add_left a b c h

private theorem add_le_add {a b c d : R} (h1 : a ≼ b) (h2 : c ≼ d) : (a +ᵣ c) ≼ (b +ᵣ d) :=
  OrderedCommRing.le_trans _ (b +ᵣ c) _ (add_le_add_right c h1)
    (OrderedCommRing.add_le_add_left c d b h2)

private theorem add_nonneg {a b : R} (ha : Z ≼ a) (hb : Z ≼ b) : Z ≼ (a +ᵣ b) := by
  have h := add_le_add ha hb
  rw [OrderedCommRing.zero_add] at h
  exact h

private theorem neg_nonneg_of_nonpos {a : R} (h : a ≼ Z) : Z ≼ (-ᵣa) := by
  have h1 := OrderedCommRing.add_le_add_left a Z (-ᵣa) h
  rw [neg_add_cancel, add_zero] at h1
  exact h1

private theorem sq_nonneg (a : R) : Z ≼ (a *ᵣ a) := by
  rcases OrderedCommRing.le_total Z a with h | h
  · exact OrderedCommRing.mul_nonneg a a h h
  · have hn : Z ≼ (-ᵣa) := neg_nonneg_of_nonpos h
    have hsq := OrderedCommRing.mul_nonneg (-ᵣa) (-ᵣa) hn hn
    rw [neg_mul_neg] at hsq
    exact hsq

private theorem le_of_neg_add_nonneg {a b : R} (h : Z ≼ ((-ᵣa) +ᵣ b)) : a ≼ b := by
  have h1 := OrderedCommRing.add_le_add_left Z ((-ᵣa) +ᵣ b) a h
  rw [add_zero, ← OrderedCommRing.add_assoc, OrderedCommRing.add_neg_cancel,
      OrderedCommRing.zero_add] at h1
  exact h1

private theorem vec3_normSq_nonneg (u : Vec3 R) : Z ≼ Vec3.normSq u := by
  unfold Vec3.normSq Vec3.dot
  exact add_nonneg (add_nonneg (sq_nonneg u.x) (sq_nonneg u.y)) (sq_nonneg u.z)

private theorem vec3_dot_comm (u v : Vec3 R) : Vec3.dot u v = Vec3.dot v u := by
  unfold Vec3.dot
  rw [OrderedCommRing.mul_comm u.x v.x, OrderedCommRing.mul_comm u.y v.y,
      OrderedCommRing.mul_comm u.z v.z]

private theorem add_ac_swap (a b c d : R) :
    (a +ᵣ b) +ᵣ (c +ᵣ d) = (a +ᵣ c) +ᵣ (b +ᵣ d) := by
  ac_rfl

/-- Scalar multiplication of a 3D spin vector by a ring element. -/
private def smulVec (s : R) (u : Vec3 R) : Vec3 R :=
  ⟨s *ᵣ u.x, s *ᵣ u.y, s *ᵣ u.z⟩

/-- Componentwise addition of 3D spin vectors. -/
private def addVec (u v : Vec3 R) : Vec3 R :=
  ⟨u.x +ᵣ v.x, u.y +ᵣ v.y, u.z +ᵣ v.z⟩

private theorem dot_add_left (u v w : Vec3 R) :
    Vec3.dot (addVec u v) w = Vec3.dot u w +ᵣ Vec3.dot v w := by
  unfold Vec3.dot addVec
  simp only
  rw [right_distrib, right_distrib, right_distrib]
  ac_rfl

private theorem dot_smul_left (s : R) (u v : Vec3 R) :
    Vec3.dot (smulVec s u) v = s *ᵣ Vec3.dot u v := by
  unfold Vec3.dot smulVec
  simp only
  rw [OrderedCommRing.left_distrib, OrderedCommRing.left_distrib,
      OrderedCommRing.mul_assoc, OrderedCommRing.mul_assoc, OrderedCommRing.mul_assoc]

-- ============================================================================
-- Finite sum (`sumNat`) algebra & periodic torus shift invariance
-- ============================================================================

private theorem sumNat_congr (n : Nat) (f g : Nat → R) (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumNat
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem sumNat_add (n : Nat) (f g : Nat → R) :
    sumNat n (fun i => f i +ᵣ g i) = sumNat n f +ᵣ sumNat n g := by
  induction n with
  | zero =>
    unfold sumNat
    rw [OrderedCommRing.zero_add]
  | succ k ih =>
    unfold sumNat
    dsimp only
    rw [ih]
    ac_rfl

private theorem sumNat_mul_left (n : Nat) (c : R) (f : Nat → R) :
    sumNat n (fun i => c *ᵣ f i) = c *ᵣ sumNat n f := by
  induction n with
  | zero =>
    unfold sumNat
    rw [mul_zero]
  | succ k ih =>
    unfold sumNat
    rw [ih, OrderedCommRing.left_distrib]

private theorem sumNat_nonneg (n : Nat) (f : Nat → R) (h : ∀ i, i < n → Z ≼ f i) :
    Z ≼ sumNat n f := by
  induction n with
  | zero => exact OrderedCommRing.le_refl Z
  | succ k ih =>
    unfold sumNat
    exact add_nonneg (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

private theorem sumNat_const (n : Nat) (c : R) :
    sumNat n (fun _ => c) = ι (Int.ofNat n) *ᵣ c := by
  induction n with
  | zero =>
    unfold sumNat
    change Z = ι 0 *ᵣ c
    rw [OrderedCommRing.ofInt_zero, zero_mul]
  | succ k ih =>
    unfold sumNat
    rw [ih]
    have hnat : Int.ofNat (k + 1) = Int.ofNat k + 1 := Int.natCast_succ k
    rw [hnat, OrderedCommRing.ofInt_add, OrderedCommRing.ofInt_one, right_distrib,
        OrderedCommRing.one_mul]

private theorem sumNat_succ_shift (n : Nat) (f : Nat → R) :
    sumNat (n + 1) f = f 0 +ᵣ sumNat n (fun i => f (i + 1)) := by
  induction n with
  | zero =>
    dsimp [sumNat]
    rw [OrderedCommRing.zero_add, add_zero]
  | succ k ih =>
    change sumNat (k + 1) f +ᵣ f (k + 1) = f 0 +ᵣ (sumNat k (fun i => f (i + 1)) +ᵣ f (k + 1))
    rw [ih, OrderedCommRing.add_assoc]

/-- Exact 1D periodic shift invariance: `∑_{i=0}^{L-1} f((i+1) mod L) = ∑_{i=0}^{L-1} f(i mod L)`. -/
theorem sumNat_shift_mod (L : Nat) (hL : 0 < L) (f : Fin L → R) :
    sumNat L (fun i => f (wrapFin L hL (i + 1))) =
    sumNat L (fun i => f (wrapFin L hL i)) := by
  cases L with
  | zero => exact absurd hL (Nat.lt_irrefl 0)
  | succ k =>
    have hlhs : sumNat (k + 1) (fun i => f (wrapFin (k + 1) hL (i + 1))) =
        sumNat k (fun i => f (wrapFin (k + 1) hL (i + 1))) +ᵣ
        f (wrapFin (k + 1) hL (k + 1)) := rfl
    have hmod0 : wrapFin (k + 1) hL (k + 1) = wrapFin (k + 1) hL 0 := by
      unfold wrapFin
      congr 1
      simp [Nat.mod_self]
    rw [hlhs, hmod0, OrderedCommRing.add_comm]
    exact (sumNat_succ_shift k (fun i => f (wrapFin (k + 1) hL i))).symm

/-- 2D periodic torus shift invariance in `x`. -/
private theorem sumTorus_shift_x {Lx Ly : Nat} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (g : Fin Lx → Fin Ly → R) :
    sumNat Lx (fun x => sumNat Ly (fun y => g (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y))) =
    sumNat Lx (fun x => sumNat Ly (fun y => g (wrapFin Lx hLx x) (wrapFin Ly hLy y))) :=
  sumNat_shift_mod Lx hLx (fun ix => sumNat Ly (fun y => g ix (wrapFin Ly hLy y)))

/-- 2D periodic torus shift invariance in `y`. -/
private theorem sumTorus_shift_y {Lx Ly : Nat} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (g : Fin Lx → Fin Ly → R) :
    sumNat Lx (fun x => sumNat Ly (fun y => g (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1)))) =
    sumNat Lx (fun x => sumNat Ly (fun y => g (wrapFin Lx hLx x) (wrapFin Ly hLy y))) := by
  apply sumNat_congr
  intro x _
  exact sumNat_shift_mod Ly hLy (fun iy => g (wrapFin Lx hLx x) iy)

-- ============================================================================
-- Part (i) of Soundness Bridge: Exact LDLᵀ with D_k ≥ 0 ⟹ SOS ≥ 0
-- ============================================================================

/-- Exact integer entry `Q_{i,j} = ∑_{k=0}^4 D_k * L_{i,k} * L_{j,k}`. -/
def qEntry (c : SOSCertificate) (i j : Fin 5) : Int :=
  c.dVec 0 * c.lMat i 0 * c.lMat j 0 +
  c.dVec 1 * c.lMat i 1 * c.lMat j 1 +
  c.dVec 2 * c.lMat i 2 * c.lMat j 2 +
  c.dVec 3 * c.lMat i 3 * c.lMat j 3 +
  c.dVec 4 * c.lMat i 4 * c.lMat j 4

/-- Linear combination of 5 spin vectors `∑_{i=0}^4 c_i * v_i`. -/
private def linComb5 (coeff : Fin 5 → Int) (v : Fin 5 → Vec3 R) : Vec3 R :=
  addVec (addVec (addVec (addVec
    (smulVec (ι (coeff 0)) (v 0))
    (smulVec (ι (coeff 1)) (v 1)))
    (smulVec (ι (coeff 2)) (v 2)))
    (smulVec (ι (coeff 3)) (v 3)))
    (smulVec (ι (coeff 4)) (v 4))

/-- Sum over `Fin 5`. -/
private def sum5 (f : Fin 5 → R) : R :=
  (((f 0 +ᵣ f 1) +ᵣ f 2) +ᵣ f 3) +ᵣ f 4

private theorem sum5_mul_left (c : R) (f : Fin 5 → R) :
    sum5 (fun i => c *ᵣ f i) = c *ᵣ sum5 f := by
  unfold sum5
  dsimp only
  rw [OrderedCommRing.left_distrib, OrderedCommRing.left_distrib,
      OrderedCommRing.left_distrib, OrderedCommRing.left_distrib]

private theorem sum5_nonneg (f : Fin 5 → R) (h : ∀ i : Fin 5, Z ≼ f i) : Z ≼ sum5 f := by
  unfold sum5
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (h 0) (h 1)) (h 2)) (h 3)) (h 4)

private theorem sum5_comm (f : Fin 5 → Fin 5 → R) :
    sum5 (fun i => sum5 (fun j => f i j)) = sum5 (fun j => sum5 (fun i => f i j)) := by
  unfold sum5
  dsimp only
  ac_rfl

/-- Exact expansion of `‖∑_{i=0}^4 c_i v_i‖² = ∑_{i=0}^4 ∑_{j=0}^4 (c_i c_j) (v_i · v_j)`. -/
private theorem normSq_linComb5 (coeff : Fin 5 → Int) (v : Fin 5 → Vec3 R) :
    Vec3.normSq (linComb5 coeff v) =
    sum5 (fun i => sum5 (fun j =>
      (ι (coeff i * coeff j)) *ᵣ Vec3.dot (v i) (v j))) := by
  have hleft : ∀ (w : Vec3 R),
      Vec3.dot (linComb5 coeff v) w =
      sum5 (fun i => (ι (coeff i)) *ᵣ Vec3.dot (v i) w) := by
    intro w
    unfold linComb5 sum5
    dsimp only
    rw [dot_add_left, dot_add_left, dot_add_left, dot_add_left,
        dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left]
  have hright : ∀ (u : Vec3 R),
      Vec3.dot u (linComb5 coeff v) =
      sum5 (fun j => (ι (coeff j)) *ᵣ Vec3.dot u (v j)) := by
    intro u
    rw [vec3_dot_comm, hleft]
    unfold sum5
    dsimp only
    rw [vec3_dot_comm (v 0) u, vec3_dot_comm (v 1) u, vec3_dot_comm (v 2) u,
        vec3_dot_comm (v 3) u, vec3_dot_comm (v 4) u]
  unfold Vec3.normSq
  rw [hleft]
  have hterm : ∀ i : Fin 5,
      ι (coeff i) *ᵣ Vec3.dot (v i) (linComb5 coeff v) =
      sum5 (fun j => ι (coeff i * coeff j) *ᵣ Vec3.dot (v i) (v j)) := by
    intro i
    rw [hright, ← sum5_mul_left]
    congr 1
    funext j
    rw [← OrderedCommRing.mul_assoc, ← OrderedCommRing.ofInt_mul]
  unfold sum5 at *
  dsimp only at *
  rw [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4]

/-- Quadratic form `vᵀ Q v = ∑_{i,j} Q_{i,j} (v_i · v_j)`. -/
def quadForm (c : SOSCertificate) (v : Fin 5 → Vec3 R) : R :=
  sum5 (fun i => sum5 (fun j => ι (qEntry c i j) *ᵣ Vec3.dot (v i) (v j)))

/-- Explicit Sum-of-Squares form `∑_{k=0}^4 D_k ‖∑_i L_{i,k} v_i‖²`. -/
def sosForm (c : SOSCertificate) (v : Fin 5 → Vec3 R) : R :=
  sum5 (fun k => ι (c.dVec k) *ᵣ Vec3.normSq (linComb5 (fun i => c.lMat i k) v))

/-- Exact algebraic equivalence `vᵀ Q v = ∑_k D_k ‖(Lᵀ v)_k‖²` for every 5-spin vector `v`. -/
theorem quadForm_eq_sosForm (c : SOSCertificate) (v : Fin 5 → Vec3 R) :
    quadForm c v = sosForm c v := by
  have hinner : ∀ k : Fin 5,
      ι (c.dVec k) *ᵣ Vec3.normSq (linComb5 (fun i => c.lMat i k) v) =
      sum5 (fun i => sum5 (fun j =>
        ι (c.dVec k * c.lMat i k * c.lMat j k) *ᵣ Vec3.dot (v i) (v j))) := by
    intro k
    rw [normSq_linComb5, ← sum5_mul_left]
    congr 1; funext i
    rw [← sum5_mul_left]
    congr 1; funext j
    rw [← OrderedCommRing.mul_assoc, ← OrderedCommRing.ofInt_mul, Int.mul_assoc]
  unfold sosForm
  have hsos : sum5 (fun k => ι (c.dVec k) *ᵣ Vec3.normSq (linComb5 (fun i => c.lMat i k) v)) =
      sum5 (fun k => sum5 (fun i => sum5 (fun j =>
        ι (c.dVec k * c.lMat i k * c.lMat j k) *ᵣ Vec3.dot (v i) (v j)))) := by
    congr 1; funext k; exact hinner k
  rw [hsos, sum5_comm]
  unfold quadForm
  congr 1; funext i
  rw [sum5_comm]
  congr 1; funext j
  unfold qEntry sum5
  dsimp only
  rw [OrderedCommRing.ofInt_add, OrderedCommRing.ofInt_add,
      OrderedCommRing.ofInt_add, OrderedCommRing.ofInt_add,
      right_distrib, right_distrib, right_distrib, right_distrib]

/-- **Soundness Bridge (i):** If `∀ k, 0 ≤ D_k`, then `vᵀ Q v ≥ 0` for every spin vector `v`. -/
theorem ldlt_sos_nonneg (c : SOSCertificate) (hD : ∀ k : Fin 5, 0 ≤ c.dVec k)
    (v : Fin 5 → Vec3 R) : Z ≼ quadForm c v := by
  rw [quadForm_eq_sosForm]
  unfold sosForm
  apply sum5_nonneg
  intro k
  exact OrderedCommRing.mul_nonneg _ _
    (OrderedCommRing.ofInt_nonneg (c.dVec k) (hD k))
    (vec3_normSq_nonneg _)

-- ============================================================================
-- Part (ii) of Soundness Bridge: Pure-Kernel Polynomial Identity Checker
-- ============================================================================

/-- Pure-kernel exact integer checker for an `SOSCertificate`.
    Evaluated strictly by Lean 4 kernel reduction (`by decide`). -/
def checkSOSCert (c : SOSCertificate) : Bool :=
  let q := qEntry c
  let posDens := (0 < c.j1Den) && (0 < c.j2Den) && (0 < c.lamDen) && (0 < c.scaleDen)
  let nonnegD := (0 ≤ c.dVec 0) && (0 ≤ c.dVec 1) && (0 ≤ c.dVec 2) &&
                 (0 ≤ c.dVec 3) && (0 ≤ c.dVec 4)
  let horizAA := (q 0 1 + q 1 0) + (q 2 3 + q 3 2)
  let vertAA  := (q 0 2 + q 2 0) + (q 1 3 + q 3 1)
  let diag03  := q 0 3 + q 3 0
  let diag12  := q 1 2 + q 2 1
  let ab0     := q 0 4 + q 4 0
  let ab1     := q 1 4 + q 4 1
  let ab2     := q 2 4 + q 4 2
  let ab3     := q 3 4 + q 4 3
  let traceQ  := q 0 0 + q 1 1 + q 2 2 + q 3 3 + q 4 4
  posDens && nonnegD &&
  (horizAA * (2 * c.j1Den) == c.j1Num * c.scaleDen) &&
  (vertAA  * (2 * c.j1Den) == c.j1Num * c.scaleDen) &&
  (diag03 == 0) && (diag12 == 0) &&
  (ab0 * (2 * c.j2Den) == c.j2Num * c.scaleDen) &&
  (ab1 * (2 * c.j2Den) == c.j2Num * c.scaleDen) &&
  (ab2 * (2 * c.j2Den) == c.j2Num * c.scaleDen) &&
  (ab3 * (2 * c.j2Den) == c.j2Num * c.scaleDen) &&
  (traceQ * c.lamDen == (-c.lamNum) * c.scaleDen)

/-- Plaquette 5-spin vector at unit cell `(x, y)`. -/
private def plaquette {Lx Ly : Nat} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (cfg : CenteredSquareConfig R Lx Ly) (x y : Nat) : Fin 5 → Vec3 R
  | ⟨0, _⟩ => cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy y)
  | ⟨1, _⟩ => cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y)
  | ⟨2, _⟩ => cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1))
  | ⟨3, _⟩ => cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy (y + 1))
  | ⟨4, _⟩ => cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y)

private theorem combine_int_mul (m n : Int) (x : R) :
    (ι m *ᵣ x) +ᵣ (ι n *ᵣ x) = ι (m + n) *ᵣ x := by
  rw [OrderedCommRing.ofInt_add, right_distrib]

/-- Exact torus summation of `quadForm c (plaquette x y)` telescopes to the 6 Hamiltonian
    bond sums + 5 unit-norm self-terms (with both corner-corner diagonals cancelling to 0). -/
private theorem sumTorus_quadForm {Lx Ly : Nat} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (c : SOSCertificate) (cfg : CenteredSquareConfig R Lx Ly)
    (hvalid : IsValidConfig cfg)
    (hdiag03 : qEntry c 0 3 + qEntry c 3 0 = 0)
    (hdiag12 : qEntry c 1 2 + qEntry c 2 1 = 0) :
    let q := qEntry c
    let S_h := sumNat Lx (fun x => sumNat Ly (fun y =>
      Vec3.dot (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy y))
               (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y))))
    let S_v := sumNat Lx (fun x => sumNat Ly (fun y =>
      Vec3.dot (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy y))
               (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1)))))
    let S_b0 := sumNat Lx (fun x => sumNat Ly (fun y =>
      Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
               (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy y))))
    let S_b1 := sumNat Lx (fun x => sumNat Ly (fun y =>
      Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
               (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y))))
    let S_b2 := sumNat Lx (fun x => sumNat Ly (fun y =>
      Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
               (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1)))))
    let S_b3 := sumNat Lx (fun x => sumNat Ly (fun y =>
      Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
               (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy (y + 1)))))
    sumNat Lx (fun x => sumNat Ly (fun y => quadForm c (plaquette hLx hLy cfg x y))) =
    (ι ((q 0 0 + q 1 1 + q 2 2 + q 3 3 + q 4 4) * Int.ofNat (Lx * Ly))) +ᵣ
    ((ι ((q 0 1 + q 1 0) + (q 2 3 + q 3 2)) *ᵣ S_h) +ᵣ
     (ι ((q 0 2 + q 2 0) + (q 1 3 + q 3 1)) *ᵣ S_v)) +ᵣ
    (((ι (q 0 4 + q 4 0) *ᵣ S_b0) +ᵣ (ι (q 1 4 + q 4 1) *ᵣ S_b1)) +ᵣ
     ((ι (q 2 4 + q 4 2) *ᵣ S_b2) +ᵣ (ι (q 3 4 + q 4 3) *ᵣ S_b3))) := by
  intro q S_h S_v S_b0 S_b1 S_b2 S_b3
  let T : Fin 5 → Fin 5 → R := fun i j =>
    sumNat Lx (fun x => sumNat Ly (fun y =>
      ι (q i j) *ᵣ Vec3.dot (plaquette hLx hLy cfg x y i) (plaquette hLx hLy cfg x y j)))
  have hpull_clean : ∀ (F : Fin 5 → Nat → Nat → R),
      sumNat Lx (fun x => sumNat Ly (fun y => sum5 (fun i => F i x y))) =
      sum5 (fun i => sumNat Lx (fun x => sumNat Ly (fun y => F i x y))) := by
    intro F
    unfold sum5
    have h1 : ∀ x, sumNat Ly (fun y => (((F 0 x y +ᵣ F 1 x y) +ᵣ F 2 x y) +ᵣ F 3 x y) +ᵣ F 4 x y) =
        (((sumNat Ly (fun y => F 0 x y) +ᵣ sumNat Ly (fun y => F 1 x y)) +ᵣ
          sumNat Ly (fun y => F 2 x y)) +ᵣ sumNat Ly (fun y => F 3 x y)) +ᵣ
        sumNat Ly (fun y => F 4 x y) := by
      intro x
      rw [sumNat_add, sumNat_add, sumNat_add, sumNat_add]
    rw [sumNat_congr Lx _ _ (fun x _ => h1 x), sumNat_add, sumNat_add, sumNat_add, sumNat_add]
  have hpull2 : sumNat Lx (fun x => sumNat Ly (fun y => quadForm c (plaquette hLx hLy cfg x y))) =
      sum5 (fun i => sum5 (fun j => T i j)) := by
    unfold quadForm
    rw [hpull_clean]
    congr 1; funext i
    exact hpull_clean (fun j x y => OrderedCommRing.ofInt (R := R) (q i j) *ᵣ Vec3.dot (plaquette hLx hLy cfg x y i) (plaquette hLx hLy cfg x y j))
  rw [hpull2]
  have hconst_torus : ∀ (m : Int),
      sumNat Lx (fun _ => sumNat Ly (fun _ => (ι m : R))) = ι (m * Int.ofNat (Lx * Ly)) := by
    intro m
    have h1 : ∀ (_ : Nat), sumNat Ly (fun _ => (ι m : R)) = ι (Int.ofNat Ly) *ᵣ ι m := fun _ => sumNat_const Ly (ι m)
    rw [sumNat_congr Lx _ _ (fun x _ => h1 x), sumNat_const,
        ← OrderedCommRing.mul_assoc, ← OrderedCommRing.ofInt_mul, ← OrderedCommRing.ofInt_mul]
    congr 1
    have hmul : Int.ofNat Lx * Int.ofNat Ly = Int.ofNat (Lx * Ly) := rfl
    rw [hmul, Int.mul_comm]
  have hT_diag : ∀ (i : Fin 5), T i i = ι (q i i * Int.ofNat (Lx * Ly)) := by
    intro i
    have hunit : ∀ x y, Vec3.dot (plaquette hLx hLy cfg x y i) (plaquette hLx hLy cfg x y i) = O := by
      intro x y
      match i with
      | ⟨0, _⟩ => exact hvalid.1 _ _
      | ⟨1, _⟩ => exact hvalid.1 _ _
      | ⟨2, _⟩ => exact hvalid.1 _ _
      | ⟨3, _⟩ => exact hvalid.1 _ _
      | ⟨4, _⟩ => exact hvalid.2 _ _
    have hstep : T i i = sumNat Lx (fun _ => sumNat Ly (fun _ => ι (q i i))) := by
      unfold T
      apply sumNat_congr; intro x _
      apply sumNat_congr; intro y _
      rw [hunit x y, mul_one]
    rw [hstep, hconst_torus]
  have hT_scale : ∀ (i j : Fin 5),
      T i j = ι (q i j) *ᵣ sumNat Lx (fun x => sumNat Ly (fun y =>
        Vec3.dot (plaquette hLx hLy cfg x y i) (plaquette hLx hLy cfg x y j))) := by
    intro i j
    unfold T
    have h1 : ∀ x, sumNat Ly (fun y => ι (q i j) *ᵣ Vec3.dot (plaquette hLx hLy cfg x y i) (plaquette hLx hLy cfg x y j)) =
        ι (q i j) *ᵣ sumNat Ly (fun y => Vec3.dot (plaquette hLx hLy cfg x y i) (plaquette hLx hLy cfg x y j)) :=
      fun x => sumNat_mul_left Ly (ι (q i j)) _
    rw [sumNat_congr Lx _ _ (fun x _ => h1 x), sumNat_mul_left]
  have hwrap_x : ∀ x, wrapFin Lx hLx ((wrapFin Lx hLx x).val + 1) = wrapFin Lx hLx (x + 1) := by
    intro x; unfold wrapFin; congr 1; simp [Nat.add_mod]
  have hwrap_y : ∀ y, wrapFin Ly hLy ((wrapFin Ly hLy y).val + 1) = wrapFin Ly hLy (y + 1) := by
    intro y; unfold wrapFin; congr 1; simp [Nat.add_mod]
  -- Horizontal A-A bonds
  have h01 : T 0 1 = ι (q 0 1) *ᵣ S_h := hT_scale 0 1
  have h10 : T 1 0 = ι (q 1 0) *ᵣ S_h := by
    rw [hT_scale 1 0]; congr 1
    apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; exact vec3_dot_comm _ _
  have h23 : T 2 3 = ι (q 2 3) *ᵣ S_h := by
    rw [hT_scale 2 3]; congr 1
    have hpre : sumNat Lx (fun x => sumNat Ly (fun y =>
        Vec3.dot (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1)))
                 (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy (y + 1))))) =
      sumNat Lx (fun x => sumNat Ly (fun y =>
        Vec3.dot (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1)))
                 (cfg.A (wrapFin Lx hLx ((wrapFin Lx hLx x).val + 1)) (wrapFin Ly hLy (y + 1))))) := by
      apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; rw [hwrap_x]
    dsimp only [plaquette]
    rw [hpre, sumTorus_shift_y hLx hLy (fun ix iy =>
      Vec3.dot (cfg.A ix iy) (cfg.A (wrapFin Lx hLx (ix.val + 1)) iy))]
    apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; rw [hwrap_x]
  have h32 : T 3 2 = ι (q 3 2) *ᵣ S_h := by
    rw [hT_scale 3 2]; congr 1
    have hcomm : sumNat Lx (fun x => sumNat Ly (fun y =>
        Vec3.dot (plaquette hLx hLy cfg x y 3) (plaquette hLx hLy cfg x y 2))) =
      sumNat Lx (fun x => sumNat Ly (fun y =>
        Vec3.dot (plaquette hLx hLy cfg x y 2) (plaquette hLx hLy cfg x y 3))) := by
      apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; exact vec3_dot_comm _ _
    rw [hcomm]
    have hpre : sumNat Lx (fun x => sumNat Ly (fun y =>
        Vec3.dot (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1)))
                 (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy (y + 1))))) =
      sumNat Lx (fun x => sumNat Ly (fun y =>
        Vec3.dot (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1)))
                 (cfg.A (wrapFin Lx hLx ((wrapFin Lx hLx x).val + 1)) (wrapFin Ly hLy (y + 1))))) := by
      apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; rw [hwrap_x]
    dsimp only [plaquette]
    rw [hpre, sumTorus_shift_y hLx hLy (fun ix iy =>
      Vec3.dot (cfg.A ix iy) (cfg.A (wrapFin Lx hLx (ix.val + 1)) iy))]
    apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; rw [hwrap_x]
  -- Vertical A-A bonds
  have h02 : T 0 2 = ι (q 0 2) *ᵣ S_v := hT_scale 0 2
  have h20 : T 2 0 = ι (q 2 0) *ᵣ S_v := by
    rw [hT_scale 2 0]; congr 1
    apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; exact vec3_dot_comm _ _
  have h13 : T 1 3 = ι (q 1 3) *ᵣ S_v := by
    rw [hT_scale 1 3]; congr 1
    have hpre : sumNat Lx (fun x => sumNat Ly (fun y =>
        Vec3.dot (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y))
                 (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy (y + 1))))) =
      sumNat Lx (fun x => sumNat Ly (fun y =>
        Vec3.dot (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y))
                 (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy ((wrapFin Ly hLy y).val + 1))))) := by
      apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; rw [hwrap_y]
    dsimp only [plaquette]
    rw [hpre, sumTorus_shift_x hLx hLy (fun ix iy =>
      Vec3.dot (cfg.A ix iy) (cfg.A ix (wrapFin Ly hLy (iy.val + 1))))]
    apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; rw [hwrap_y]
  have h31 : T 3 1 = ι (q 3 1) *ᵣ S_v := by
    rw [hT_scale 3 1]; congr 1
    have hcomm : sumNat Lx (fun x => sumNat Ly (fun y =>
        Vec3.dot (plaquette hLx hLy cfg x y 3) (plaquette hLx hLy cfg x y 1))) =
      sumNat Lx (fun x => sumNat Ly (fun y =>
        Vec3.dot (plaquette hLx hLy cfg x y 1) (plaquette hLx hLy cfg x y 3))) := by
      apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; exact vec3_dot_comm _ _
    rw [hcomm]
    have hpre : sumNat Lx (fun x => sumNat Ly (fun y =>
        Vec3.dot (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y))
                 (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy (y + 1))))) =
      sumNat Lx (fun x => sumNat Ly (fun y =>
        Vec3.dot (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y))
                 (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy ((wrapFin Ly hLy y).val + 1))))) := by
      apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; rw [hwrap_y]
    dsimp only [plaquette]
    rw [hpre, sumTorus_shift_x hLx hLy (fun ix iy =>
      Vec3.dot (cfg.A ix iy) (cfg.A ix (wrapFin Ly hLy (iy.val + 1))))]
    apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; rw [hwrap_y]
  -- Corner-corner diagonal cancellations
  have h03_30 : T 0 3 +ᵣ T 3 0 = Z := by
    rw [hT_scale 0 3, hT_scale 3 0]
    have hcomm : sumNat Lx (fun x => sumNat Ly (fun y =>
        Vec3.dot (plaquette hLx hLy cfg x y 3) (plaquette hLx hLy cfg x y 0))) =
      sumNat Lx (fun x => sumNat Ly (fun y =>
        Vec3.dot (plaquette hLx hLy cfg x y 0) (plaquette hLx hLy cfg x y 3))) := by
      apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; exact vec3_dot_comm _ _
    rw [hcomm, combine_int_mul, hdiag03, OrderedCommRing.ofInt_zero, zero_mul]
  have h12_21 : T 1 2 +ᵣ T 2 1 = Z := by
    rw [hT_scale 1 2, hT_scale 2 1]
    have hcomm : sumNat Lx (fun x => sumNat Ly (fun y =>
        Vec3.dot (plaquette hLx hLy cfg x y 2) (plaquette hLx hLy cfg x y 1))) =
      sumNat Lx (fun x => sumNat Ly (fun y =>
        Vec3.dot (plaquette hLx hLy cfg x y 1) (plaquette hLx hLy cfg x y 2))) := by
      apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; exact vec3_dot_comm _ _
    rw [hcomm, combine_int_mul, hdiag12, OrderedCommRing.ofInt_zero, zero_mul]
  -- A-B bonds
  have h40 : T 4 0 = ι (q 4 0) *ᵣ S_b0 := hT_scale 4 0
  have h04 : T 0 4 = ι (q 0 4) *ᵣ S_b0 := by
    rw [hT_scale 0 4]; congr 1
    apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; exact vec3_dot_comm _ _
  have h41 : T 4 1 = ι (q 4 1) *ᵣ S_b1 := hT_scale 4 1
  have h14 : T 1 4 = ι (q 1 4) *ᵣ S_b1 := by
    rw [hT_scale 1 4]; congr 1
    apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; exact vec3_dot_comm _ _
  have h42 : T 4 2 = ι (q 4 2) *ᵣ S_b2 := hT_scale 4 2
  have h24 : T 2 4 = ι (q 2 4) *ᵣ S_b2 := by
    rw [hT_scale 2 4]; congr 1
    apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; exact vec3_dot_comm _ _
  have h43 : T 4 3 = ι (q 4 3) *ᵣ S_b3 := hT_scale 4 3
  have h34 : T 3 4 = ι (q 3 4) *ᵣ S_b3 := by
    rw [hT_scale 3 4]; congr 1
    apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; exact vec3_dot_comm _ _
  -- Pure AC rearrangement of all 25 summands via Lean kernel `ac_rfl`!
  have hregroup :
      sum5 (fun i => sum5 (fun j => T i j)) =
      ((((T 0 0 +ᵣ T 1 1) +ᵣ T 2 2) +ᵣ T 3 3) +ᵣ T 4 4) +ᵣ
      ((((T 0 1 +ᵣ T 1 0) +ᵣ (T 2 3 +ᵣ T 3 2)) +ᵣ
        ((T 0 2 +ᵣ T 2 0) +ᵣ (T 1 3 +ᵣ T 3 1))) +ᵣ
       ((T 0 3 +ᵣ T 3 0) +ᵣ (T 1 2 +ᵣ T 2 1))) +ᵣ
      (((T 0 4 +ᵣ T 4 0) +ᵣ (T 1 4 +ᵣ T 4 1)) +ᵣ
       ((T 2 4 +ᵣ T 4 2) +ᵣ (T 3 4 +ᵣ T 4 3))) := by
    unfold sum5
    dsimp only
    ac_rfl
  rw [hregroup, h03_30, h12_21, OrderedCommRing.zero_add, add_zero]
  rw [hT_diag 0, hT_diag 1, hT_diag 2, hT_diag 3, hT_diag 4]
  rw [h01, h10, h23, h32, h02, h20, h13, h31, h04, h40, h14, h41, h24, h42, h34, h43]
  rw [combine_int_mul, combine_int_mul, combine_int_mul,
      combine_int_mul, combine_int_mul, combine_int_mul,
      combine_int_mul, combine_int_mul, combine_int_mul, combine_int_mul]
  congr 1
  congr 1
  rw [← OrderedCommRing.ofInt_add, ← OrderedCommRing.ofInt_add,
      ← OrderedCommRing.ofInt_add, ← OrderedCommRing.ofInt_add]
  congr 1
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]

/-- Expand `totalEnergyScaled` into the same 6 torus bond sums. -/
private theorem totalEnergyScaled_expand {Lx Ly : Nat} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (j1Num j1Den j2Num j2Den : Int) (cfg : CenteredSquareConfig R Lx Ly) :
    let S_h := sumNat Lx (fun x => sumNat Ly (fun y =>
      Vec3.dot (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy y))
               (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y))))
    let S_v := sumNat Lx (fun x => sumNat Ly (fun y =>
      Vec3.dot (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy y))
               (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1)))))
    let S_b0 := sumNat Lx (fun x => sumNat Ly (fun y =>
      Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
               (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy y))))
    let S_b1 := sumNat Lx (fun x => sumNat Ly (fun y =>
      Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
               (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y))))
    let S_b2 := sumNat Lx (fun x => sumNat Ly (fun y =>
      Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
               (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1)))))
    let S_b3 := sumNat Lx (fun x => sumNat Ly (fun y =>
      Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
               (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy (y + 1)))))
    totalEnergyScaled hLx hLy j1Num j1Den j2Num j2Den cfg =
    (ι (j1Num * j2Den) *ᵣ (S_h +ᵣ S_v)) +ᵣ
    (ι (j2Num * j1Den) *ᵣ ((S_b0 +ᵣ S_b1) +ᵣ (S_b2 +ᵣ S_b3))) := by
  intro S_h S_v S_b0 S_b1 S_b2 S_b3
  unfold totalEnergyScaled cellEnergyScaled
  have hinner : ∀ x,
      sumNat Ly (fun y =>
        (ι (j1Num * j2Den) *ᵣ (Vec3.dot (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                                        (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y)) +ᵣ
                              Vec3.dot (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                                        (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1))))) +ᵣ
        (ι (j2Num * j1Den) *ᵣ ((Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                                         (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy y)) +ᵣ
                               Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                                         (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y))) +ᵣ
                              (Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                                         (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1))) +ᵣ
                               Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                                         (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy (y + 1))))))) =
      (ι (j1Num * j2Den) *ᵣ (sumNat Ly (fun y => Vec3.dot (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                                                         (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y))) +ᵣ
                            sumNat Ly (fun y => Vec3.dot (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                                                         (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1)))))) +ᵣ
      (ι (j2Num * j1Den) *ᵣ ((sumNat Ly (fun y => Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                                                          (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy y))) +ᵣ
                             sumNat Ly (fun y => Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                                                          (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y)))) +ᵣ
                            (sumNat Ly (fun y => Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                                                          (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1)))) +ᵣ
                             sumNat Ly (fun y => Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                                                          (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy (y + 1))))))) := by
    intro x
    rw [sumNat_add, sumNat_mul_left, sumNat_mul_left, sumNat_add, sumNat_add, sumNat_add, sumNat_add]
  rw [sumNat_congr Lx _ _ (fun x _ => hinner x)]
  rw [sumNat_add, sumNat_mul_left, sumNat_mul_left, sumNat_add, sumNat_add, sumNat_add, sumNat_add]

/-- **Main Soundness Theorem:** If `checkSOSCert c = true`, then for EVERY linearly ordered
    commutative ring `R`, EVERY periodic `Lx × Ly` torus (`Lx, Ly ≥ 1`), and EVERY valid
    unit-vector spin configuration `cfg`, the exact thermodynamic-limit lower bound holds. -/
theorem sos_certificate_sound (c : SOSCertificate) (hcheck : checkSOSCert c = true) :
    EnergyDensityLowerBound c.j1Num c.j1Den c.j2Num c.j2Den c.lamNum c.lamDen := by
  -- Unpack all boolean checks from `checkSOSCert c = true`
  unfold checkSOSCert at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  rcases hcheck with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hj1d, hj2d⟩, hlamd⟩, hsd⟩, ⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩, hd4⟩⟩,
      hH⟩, hV⟩, hD03⟩, hD12⟩, hAB0⟩, hAB1⟩, hAB2⟩, hAB3⟩, hTr⟩
  intro R inst Lx Ly hLx hLy cfg hvalid
  have hD : ∀ k : Fin 5, 0 ≤ c.dVec k := by
    intro k
    match k with
    | ⟨0, _⟩ => exact hd0
    | ⟨1, _⟩ => exact hd1
    | ⟨2, _⟩ => exact hd2
    | ⟨3, _⟩ => exact hd3
    | ⟨4, _⟩ => exact hd4
  -- Step 1: By `ldlt_sos_nonneg`, the torus sum of `quadForm` is ≥ 0.
  have hsum_nonneg : OrderedCommRing.le OrderedCommRing.zero
      (sumNat Lx (fun x => sumNat Ly (fun y => quadForm c (plaquette hLx hLy cfg x y)))) := by
    apply sumNat_nonneg; intro x _
    apply sumNat_nonneg; intro y _
    exact ldlt_sos_nonneg c hD _
  -- Step 2: Multiply by the strictly positive integer `K = 2 * j1Den * j2Den * lamDen > 0`.
  let K : Int := 2 * c.j1Den * c.j2Den * c.lamDen
  have hK_nonneg : 0 ≤ K := by
    have h1 : 0 < 2 * c.j1Den := by omega
    have h2 : 0 < 2 * c.j1Den * c.j2Den := Int.mul_pos h1 hj2d
    have h3 : 0 < K := Int.mul_pos h2 hlamd
    omega
  have hK_mul_nonneg : OrderedCommRing.le OrderedCommRing.zero
      (OrderedCommRing.mul (OrderedCommRing.ofInt K)
        (sumNat Lx (fun x => sumNat Ly (fun y => quadForm c (plaquette hLx hLy cfg x y))))) :=
    OrderedCommRing.mul_nonneg _ _ (OrderedCommRing.ofInt_nonneg K hK_nonneg) hsum_nonneg
  -- Step 3: Substitute exact torus telescoping + exact integer identities from `checkSOSCert`.
  rw [sumTorus_quadForm hLx hLy c cfg hvalid hD03 hD12] at hK_mul_nonneg
  -- Expand K * (traceTerm + (hTerm + vTerm) + ((b0 + b1) + (b2 + b3)))
  -- and show it equals:
  --   ofInt c.scaleDen * (-(ofInt (2*j1Den*j2Den*lamNum*(Lx*Ly))) + ofInt lamDen * totalEnergyScaled)
  have hident :
      OrderedCommRing.mul (OrderedCommRing.ofInt K)
        ((OrderedCommRing.ofInt ((qEntry c 0 0 + qEntry c 1 1 + qEntry c 2 2 + qEntry c 3 3 + qEntry c 4 4) * Int.ofNat (Lx * Ly))) +ᵣ
         ((OrderedCommRing.ofInt ((qEntry c 0 1 + qEntry c 1 0) + (qEntry c 2 3 + qEntry c 3 2)) *ᵣ
            sumNat Lx (fun x => sumNat Ly (fun y =>
              Vec3.dot (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                       (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y))))) +ᵣ
          (OrderedCommRing.ofInt ((qEntry c 0 2 + qEntry c 2 0) + (qEntry c 1 3 + qEntry c 3 1)) *ᵣ
            sumNat Lx (fun x => sumNat Ly (fun y =>
              Vec3.dot (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                       (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1))))))) +ᵣ
         (((OrderedCommRing.ofInt (qEntry c 0 4 + qEntry c 4 0) *ᵣ
             sumNat Lx (fun x => sumNat Ly (fun y =>
               Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                        (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy y))))) +ᵣ
           (OrderedCommRing.ofInt (qEntry c 1 4 + qEntry c 4 1) *ᵣ
             sumNat Lx (fun x => sumNat Ly (fun y =>
               Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                        (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y)))))) +ᵣ
          ((OrderedCommRing.ofInt (qEntry c 2 4 + qEntry c 4 2) *ᵣ
             sumNat Lx (fun x => sumNat Ly (fun y =>
               Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                        (cfg.A (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1)))))) +ᵣ
           (OrderedCommRing.ofInt (qEntry c 3 4 + qEntry c 4 3) *ᵣ
             sumNat Lx (fun x => sumNat Ly (fun y =>
               Vec3.dot (cfg.B (wrapFin Lx hLx x) (wrapFin Ly hLy y))
                        (cfg.A (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy (y + 1))))))))) =
      OrderedCommRing.mul (OrderedCommRing.ofInt c.scaleDen)
        ((-ᵣOrderedCommRing.ofInt (2 * c.j1Den * c.j2Den * c.lamNum * Int.ofNat (Lx * Ly))) +ᵣ
         (OrderedCommRing.ofInt c.lamDen *ᵣ
          totalEnergyScaled hLx hLy c.j1Num c.j1Den c.j2Num c.j2Den cfg)) := by
    rw [totalEnergyScaled_expand]
    -- Distribute K on LHS and scaleDen on RHS, then match each of the 7 integer coefficients!
    have hK_tr : K * ((qEntry c 0 0 + qEntry c 1 1 + qEntry c 2 2 + qEntry c 3 3 + qEntry c 4 4) * Int.ofNat (Lx * Ly)) =
        c.scaleDen * (-(2 * c.j1Den * c.j2Den * c.lamNum * Int.ofNat (Lx * Ly))) := by
      dsimp only [K]
      have : (2 * c.j1Den * c.j2Den * c.lamDen) *
          ((qEntry c 0 0 + qEntry c 1 1 + qEntry c 2 2 + qEntry c 3 3 + qEntry c 4 4) * Int.ofNat (Lx * Ly)) =
          (2 * c.j1Den * c.j2Den) * (((qEntry c 0 0 + qEntry c 1 1 + qEntry c 2 2 + qEntry c 3 3 + qEntry c 4 4) * c.lamDen) * Int.ofNat (Lx * Ly)) := by
        ac_rfl
      rw [this, hTr]
      have hneg : (-c.lamNum) * c.scaleDen = -(c.lamNum * c.scaleDen) := Int.neg_mul _ _
      rw [hneg]
      simp only [Int.mul_neg, Int.neg_mul]
      congr 1; ac_rfl
    have hK_h : K * ((qEntry c 0 1 + qEntry c 1 0) + (qEntry c 2 3 + qEntry c 3 2)) =
        c.scaleDen * (c.lamDen * (c.j1Num * c.j2Den)) := by
      dsimp only [K]
      have : (2 * c.j1Den * c.j2Den * c.lamDen) * ((qEntry c 0 1 + qEntry c 1 0) + (qEntry c 2 3 + qEntry c 3 2)) =
          (((qEntry c 0 1 + qEntry c 1 0) + (qEntry c 2 3 + qEntry c 3 2)) * (2 * c.j1Den)) * (c.j2Den * c.lamDen) := by
        ac_rfl
      rw [this, hH]; ac_rfl
    have hK_v : K * ((qEntry c 0 2 + qEntry c 2 0) + (qEntry c 1 3 + qEntry c 3 1)) =
        c.scaleDen * (c.lamDen * (c.j1Num * c.j2Den)) := by
      dsimp only [K]
      have : (2 * c.j1Den * c.j2Den * c.lamDen) * ((qEntry c 0 2 + qEntry c 2 0) + (qEntry c 1 3 + qEntry c 3 1)) =
          (((qEntry c 0 2 + qEntry c 2 0) + (qEntry c 1 3 + qEntry c 3 1)) * (2 * c.j1Den)) * (c.j2Den * c.lamDen) := by
        ac_rfl
      rw [this, hV]; ac_rfl
    have hK_ab : ∀ (x : Int), x * (2 * c.j2Den) = c.j2Num * c.scaleDen →
        K * x = c.scaleDen * (c.lamDen * (c.j2Num * c.j1Den)) := by
      intro x hx
      dsimp only [K]
      have : (2 * c.j1Den * c.j2Den * c.lamDen) * x = (x * (2 * c.j2Den)) * (c.j1Den * c.lamDen) := by
        ac_rfl
      rw [this, hx]; ac_rfl
    have hK_b0 := hK_ab _ hAB0
    have hK_b1 := hK_ab _ hAB1
    have hK_b2 := hK_ab _ hAB2
    have hK_b3 := hK_ab _ hAB3
    -- Now distribute both sides cleanly using `left_distrib`, `ofInt_mul`, `ofInt_neg`!
    repeat rw [OrderedCommRing.left_distrib]
    repeat rw [← OrderedCommRing.mul_assoc]
    rw [← OrderedCommRing.ofInt_neg]
    repeat rw [← OrderedCommRing.ofInt_mul]
    rw [hK_tr, hK_h, hK_v, hK_b0, hK_b1, hK_b2, hK_b3]
    -- Match remaining `ofInt (a * b * c)` associativity on RHS
    simp only [Int.mul_assoc]
    ac_rfl
  rw [hident] at hK_mul_nonneg
  -- Step 4: Cancel `c.scaleDen > 0` using `le_of_mul_pos`!
  have hzero_mul : OrderedCommRing.mul (OrderedCommRing.ofInt (R := R) c.scaleDen) OrderedCommRing.zero =
      OrderedCommRing.zero := mul_zero _
  rw [← hzero_mul] at hK_mul_nonneg
  have hdiff_nonneg := OrderedCommRing.le_of_mul_pos c.scaleDen hsd _ _ hK_mul_nonneg
  exact le_of_neg_add_nonneg hdiff_nonneg

-- ============================================================================
-- Exact Rational Variational Upper Bounds (Pythagorean Canted & Ferrimagnetic)
-- ============================================================================

/-- Construct a `2 × 2`-periodic canted spin configuration over any `OrderedField R`:
    `A(x,y) = ((-1)^(x+y) * s/d, 0, c/d)`, `B(x,y) = (0, 0, -1)`.
    Whenever `d ≠ 0` and `s² + c² = d²`, this is a valid unit-vector spin configuration on `S²`,
    and its exact energy density is `(j1*(c² - s²) - 2*j2*c*d) / d²`! -/
theorem canted_upper_bound_sound
    (j1Num j1Den j2Num j2Den lamNum lamDen s c d : Int)
    (hd : d ≠ 0)
    (hpyth : s * s + c * c = d * d)
    (henergy :
      lamDen * (4 * (j1Num * j2Den * (2 * (c * c - s * s)) + j2Num * j1Den * (4 * (-(c * d))))) =
      (2 * j1Den * j2Den * lamNum * 4) * (d * d)) :
    EnergyDensityUpperBoundAttained j1Num j1Den j2Num j2Den lamNum lamDen := by
  intro R instF
  let invD : R := OrderedField.inv (R := R) (OrderedCommRing.ofInt d)
  have hd_ne : OrderedCommRing.ofInt d ≠ (OrderedCommRing.zero : R) :=
    OrderedField.ofInt_ne_zero (R := R) d hd
  have hd_inv : OrderedCommRing.mul (OrderedCommRing.ofInt d) invD = OrderedCommRing.one :=
    OrderedField.mul_inv_cancel _ hd_ne
  let sd : R := OrderedCommRing.mul (OrderedCommRing.ofInt s) invD
  let cd : R := OrderedCommRing.mul (OrderedCommRing.ofInt c) invD
  let spinPlus  : Vec3 R := ⟨sd, OrderedCommRing.zero, cd⟩
  let spinMinus : Vec3 R := ⟨OrderedCommRing.neg sd, OrderedCommRing.zero, cd⟩
  let spinB     : Vec3 R := ⟨OrderedCommRing.zero, OrderedCommRing.zero, OrderedCommRing.neg OrderedCommRing.one⟩
  let cfg : CenteredSquareConfig R 2 2 :=
    { A := fun x y => if (x.val + y.val) % 2 == 0 then spinPlus else spinMinus
      B := fun _ _ => spinB }
  -- Helper: `(invD * invD) * ofInt (d * d) = 1`
  have hd2_inv : OrderedCommRing.mul (OrderedCommRing.ofInt (d * d))
      (OrderedCommRing.mul invD invD) = OrderedCommRing.one := by
    rw [OrderedCommRing.ofInt_mul]
    have : OrderedCommRing.mul (OrderedCommRing.mul (OrderedCommRing.ofInt d) (OrderedCommRing.ofInt d))
            (OrderedCommRing.mul invD invD) =
           OrderedCommRing.mul (OrderedCommRing.mul (OrderedCommRing.ofInt d) invD)
            (OrderedCommRing.mul (OrderedCommRing.ofInt d) invD) := by
      ac_rfl
    rw [this, hd_inv, OrderedCommRing.one_mul]
  -- Unit-sphere proofs
  have hunit_plus : Vec3.IsUnitSpin spinPlus := by
    unfold Vec3.IsUnitSpin Vec3.normSq Vec3.dot
    dsimp only [spinPlus, sd, cd]
    rw [mul_zero, add_zero]
    have h1 : OrderedCommRing.mul (OrderedCommRing.mul (OrderedCommRing.ofInt s) invD)
                (OrderedCommRing.mul (OrderedCommRing.ofInt s) invD) =
              OrderedCommRing.mul (OrderedCommRing.ofInt (s * s)) (OrderedCommRing.mul invD invD) := by
      rw [OrderedCommRing.ofInt_mul]; ac_rfl
    have h2 : OrderedCommRing.mul (OrderedCommRing.mul (OrderedCommRing.ofInt c) invD)
                (OrderedCommRing.mul (OrderedCommRing.ofInt c) invD) =
              OrderedCommRing.mul (OrderedCommRing.ofInt (c * c)) (OrderedCommRing.mul invD invD) := by
      rw [OrderedCommRing.ofInt_mul]; ac_rfl
    rw [h1, h2, ← right_distrib, ← OrderedCommRing.ofInt_add, hpyth, hd2_inv]
  have hunit_minus : Vec3.IsUnitSpin spinMinus := by
    unfold Vec3.IsUnitSpin Vec3.normSq Vec3.dot
    dsimp only [spinMinus]
    rw [neg_mul_neg]
    exact hunit_plus
  have hunit_B : Vec3.IsUnitSpin spinB := by
    unfold Vec3.IsUnitSpin Vec3.normSq Vec3.dot
    dsimp only [spinB]
    rw [mul_zero, OrderedCommRing.zero_add, OrderedCommRing.zero_add, neg_mul_neg, OrderedCommRing.one_mul]
  -- Exact dot products
  have hdot_pm : Vec3.dot spinPlus spinMinus =
      OrderedCommRing.mul (OrderedCommRing.ofInt (c * c - s * s)) (OrderedCommRing.mul invD invD) := by
    unfold Vec3.dot; dsimp only [spinPlus, spinMinus, sd, cd]
    rw [mul_zero, add_zero, mul_neg]
    have h1 : OrderedCommRing.mul (OrderedCommRing.mul (OrderedCommRing.ofInt s) invD)
                (OrderedCommRing.mul (OrderedCommRing.ofInt s) invD) =
              OrderedCommRing.mul (OrderedCommRing.ofInt (s * s)) (OrderedCommRing.mul invD invD) := by
      rw [OrderedCommRing.ofInt_mul]; ac_rfl
    have h2 : OrderedCommRing.mul (OrderedCommRing.mul (OrderedCommRing.ofInt c) invD)
                (OrderedCommRing.mul (OrderedCommRing.ofInt c) invD) =
              OrderedCommRing.mul (OrderedCommRing.ofInt (c * c)) (OrderedCommRing.mul invD invD) := by
      rw [OrderedCommRing.ofInt_mul]; ac_rfl
    rw [h1, h2, ← neg_mul, ← OrderedCommRing.ofInt_neg, OrderedCommRing.add_comm,
        ← right_distrib, ← OrderedCommRing.ofInt_add]
    have hsub : c * c + -(s * s) = c * c - s * s := by omega
    rw [hsub]
  have hdot_mp : Vec3.dot spinMinus spinPlus =
      OrderedCommRing.mul (OrderedCommRing.ofInt (c * c - s * s)) (OrderedCommRing.mul invD invD) := by
    rw [vec3_dot_comm, hdot_pm]
  have hdot_bp : Vec3.dot spinB spinPlus =
      OrderedCommRing.mul (OrderedCommRing.ofInt (-(c * d))) (OrderedCommRing.mul invD invD) := by
    unfold Vec3.dot; dsimp only [spinB, spinPlus, cd]
    rw [zero_mul, zero_mul, OrderedCommRing.zero_add, OrderedCommRing.zero_add,
        neg_mul, OrderedCommRing.one_mul]
    have : OrderedCommRing.mul (OrderedCommRing.ofInt (-(c * d))) (OrderedCommRing.mul invD invD) =
        OrderedCommRing.neg (OrderedCommRing.mul (OrderedCommRing.ofInt c)
          (OrderedCommRing.mul invD (OrderedCommRing.mul (OrderedCommRing.ofInt d) invD))) := by
      rw [OrderedCommRing.ofInt_neg, OrderedCommRing.ofInt_mul, neg_mul]
      congr 1; ac_rfl
    rw [this, hd_inv, mul_one]
  have hdot_bm : Vec3.dot spinB spinMinus =
      OrderedCommRing.mul (OrderedCommRing.ofInt (-(c * d))) (OrderedCommRing.mul invD invD) := by
    unfold Vec3.dot; dsimp only [spinB, spinMinus, cd]
    rw [zero_mul, zero_mul, OrderedCommRing.zero_add, OrderedCommRing.zero_add,
        neg_mul, OrderedCommRing.one_mul]
    have : OrderedCommRing.mul (OrderedCommRing.ofInt (-(c * d))) (OrderedCommRing.mul invD invD) =
        OrderedCommRing.neg (OrderedCommRing.mul (OrderedCommRing.ofInt c)
          (OrderedCommRing.mul invD (OrderedCommRing.mul (OrderedCommRing.ofInt d) invD))) := by
      rw [OrderedCommRing.ofInt_neg, OrderedCommRing.ofInt_mul, neg_mul]
      congr 1; ac_rfl
    rw [this, hd_inv, mul_one]
  refine ⟨cfg, ?_, ?_⟩
  · constructor
    · intro x y; dsimp only [cfg]
      split
      · exact hunit_plus
      · exact hunit_minus
    · intro x y; exact hunit_B
  · -- Evaluate totalEnergyScaled on the 2x2 torus explicitly (4 cells, each identical!)
    simp [totalEnergyScaled, sumNat, cellEnergyScaled, wrapFin, cfg]
    rw [OrderedCommRing.zero_add, OrderedCommRing.zero_add, OrderedCommRing.zero_add]
    rw [hdot_pm, hdot_mp, hdot_bp, hdot_bm]
    -- Every cell evaluates to the exact same scalar times (invD * invD)
    let eCell : Int := j1Num * j2Den * (2 * (c * c - s * s)) + j2Num * j1Den * (4 * (-(c * d)))
    have hcell :
        OrderedCommRing.add
          (OrderedCommRing.mul (OrderedCommRing.ofInt (j1Num * j2Den))
            (OrderedCommRing.add
              (OrderedCommRing.mul (OrderedCommRing.ofInt (c * c - s * s)) (OrderedCommRing.mul invD invD))
              (OrderedCommRing.mul (OrderedCommRing.ofInt (c * c - s * s)) (OrderedCommRing.mul invD invD))))
          (OrderedCommRing.mul (OrderedCommRing.ofInt (j2Num * j1Den))
            (OrderedCommRing.add
              (OrderedCommRing.add
                (OrderedCommRing.mul (OrderedCommRing.ofInt (-(c * d))) (OrderedCommRing.mul invD invD))
                (OrderedCommRing.mul (OrderedCommRing.ofInt (-(c * d))) (OrderedCommRing.mul invD invD)))
              (OrderedCommRing.add
                (OrderedCommRing.mul (OrderedCommRing.ofInt (-(c * d))) (OrderedCommRing.mul invD invD))
                (OrderedCommRing.mul (OrderedCommRing.ofInt (-(c * d))) (OrderedCommRing.mul invD invD))))) =
        OrderedCommRing.mul (OrderedCommRing.ofInt eCell) (OrderedCommRing.mul invD invD) := by
      have h2x : ∀ (m : Int),
          OrderedCommRing.add
            (OrderedCommRing.mul (OrderedCommRing.ofInt m) (OrderedCommRing.mul invD invD))
            (OrderedCommRing.mul (OrderedCommRing.ofInt m) (OrderedCommRing.mul invD invD)) =
          OrderedCommRing.mul (OrderedCommRing.ofInt (2 * m)) (OrderedCommRing.mul invD invD) := by
        intro m
        rw [combine_int_mul]; congr 1; congr 1; omega
      have h4x : ∀ (m : Int),
          OrderedCommRing.add
            (OrderedCommRing.mul (OrderedCommRing.ofInt (2 * m)) (OrderedCommRing.mul invD invD))
            (OrderedCommRing.mul (OrderedCommRing.ofInt (2 * m)) (OrderedCommRing.mul invD invD)) =
          OrderedCommRing.mul (OrderedCommRing.ofInt (4 * m)) (OrderedCommRing.mul invD invD) := by
        intro m
        rw [combine_int_mul]; congr 1; congr 1; omega
      rw [h2x, h2x, h4x]
      rw [← OrderedCommRing.mul_assoc (OrderedCommRing.ofInt (j1Num * j2Den)),
          ← OrderedCommRing.mul_assoc (OrderedCommRing.ofInt (j2Num * j1Den)),
          ← OrderedCommRing.ofInt_mul, ← OrderedCommRing.ofInt_mul, combine_int_mul]
    rw [hcell]
    have h4cells :
        OrderedCommRing.add
          (OrderedCommRing.add
            (OrderedCommRing.mul (OrderedCommRing.ofInt eCell) (OrderedCommRing.mul invD invD))
            (OrderedCommRing.mul (OrderedCommRing.ofInt eCell) (OrderedCommRing.mul invD invD)))
          (OrderedCommRing.add
            (OrderedCommRing.mul (OrderedCommRing.ofInt eCell) (OrderedCommRing.mul invD invD))
            (OrderedCommRing.mul (OrderedCommRing.ofInt eCell) (OrderedCommRing.mul invD invD))) =
        OrderedCommRing.mul (OrderedCommRing.ofInt (4 * eCell)) (OrderedCommRing.mul invD invD) := by
      rw [combine_int_mul, combine_int_mul]
      have h4e : (eCell + eCell) + (eCell + eCell) = 4 * eCell := by omega
      rw [h4e]
    rw [h4cells, ← OrderedCommRing.mul_assoc, ← OrderedCommRing.ofInt_mul]
    dsimp only [eCell]
    rw [henergy, OrderedCommRing.ofInt_mul, OrderedCommRing.mul_assoc, hd2_inv, mul_one]

-- ============================================================================
-- Main Certified Theorems (PURE KERNEL `by decide`, ZERO `native_decide`, ZERO `sorry`)
-- ============================================================================

theorem thm_J2_1_2_lower : stmt_J2_1_2_lower :=
  sos_certificate_sound cert_J2_1_2 (by decide)

theorem thm_J2_1_lower : stmt_J2_1_lower :=
  sos_certificate_sound cert_J2_1 (by decide)

theorem thm_J2_6_5_lower : stmt_J2_6_5_lower :=
  sos_certificate_sound cert_J2_6_5 (by decide)

theorem thm_J2_6_5_upper : stmt_J2_6_5_upper :=
  canted_upper_bound_sound 1 1 6 5 (-43) 25 4 3 5 (by decide) (by decide) (by decide)

theorem thm_J2_3_2_lower : stmt_J2_3_2_lower :=
  sos_certificate_sound cert_J2_3_2 (by decide)

theorem thm_J2_8_5_lower : stmt_J2_8_5_lower :=
  sos_certificate_sound cert_J2_8_5 (by decide)

theorem thm_J2_8_5_upper : stmt_J2_8_5_upper :=
  canted_upper_bound_sound 1 1 8 5 (-57) 25 3 4 5 (by decide) (by decide) (by decide)

theorem thm_J2_5_2_lower : stmt_J2_5_2_lower :=
  sos_certificate_sound cert_J2_5_2 (by decide)

theorem thm_J2_5_2_upper : stmt_J2_5_2_upper :=
  canted_upper_bound_sound 1 1 5 2 (-4) 1 0 1 1 (by decide) (by decide) (by decide)

-- ============================================================================
-- Mandatory Axiom Audit (`#print axioms`)
-- ============================================================================

#print axioms thm_J2_1_2_lower
#print axioms thm_J2_1_lower
#print axioms thm_J2_6_5_lower
#print axioms thm_J2_6_5_upper
#print axioms thm_J2_3_2_lower
#print axioms thm_J2_8_5_lower
#print axioms thm_J2_8_5_upper
#print axioms thm_J2_5_2_lower
#print axioms thm_J2_5_2_upper

end RingHelpers
end CenteredSquare
