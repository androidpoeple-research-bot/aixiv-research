import TriangularBBQ.Statements
import TriangularBBQ.Certificates

/-!
# Proofs: Pure-Kernel Quartic (r=2) SOS Soundness Bridge & Machine-Checked Theorems

Proves:
1. `ldlt1_sos_nonneg`: Exact `3 × 3` integer `LDLᵀ` with `D1_k ≥ 0` implies
   `vᵀ Q1 v = ∑_k D1_k ‖(L1ᵀ v)_k‖² ≥ 0` for every 3-spin triangle vector `v : Fin 3 → Vec3 R`.
2. `ldlt2_sos_nonneg`: Exact `4 × 4` integer `LDLᵀ` with `D2_k ≥ 0` implies
   `mᵀ Q2 m = ∑_k D2_k ((L2ᵀ m)_k)² ≥ 0` for every 4-component degree-2 scalar vector
   `m = (1, g01, g12, g20) : Fin 4 → R` (a genuine **quartic / degree-4** SOS in the spins!).
3. `quartic_sos_certificate_sound`: Pure-kernel boolean checker `checkQuarticCert c = true`
   (evaluated strictly by `by decide`) implies `BBQEnergyLowerBound` for EVERY valid
   unit-vector spin configuration on EVERY periodic `Lx × Ly` triangular torus.
4. `umbrella3_upper_bound_sound` & `ferro_upper_bound_sound`: Explicit exact rational
   non-coplanar 3-sublattice umbrella (`3 × 3` torus) and ferromagnetic (`1 × 1` torus)
   unit-vector spin configurations attaining exact equality over any `OrderedField R`.
5. All 11 main theorems (`7` quartic lower bounds + `4` exact rational upper bounds) and
   `#print axioms` audit confirming zero `native_decide`, zero `sorry`, zero custom axioms.
-/

namespace TriangularBBQ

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

private theorem combine_int_mul (m n : Int) (x : R) :
    (ι m *ᵣ x) +ᵣ (ι n *ᵣ x) = ι (m + n) *ᵣ x := by
  rw [OrderedCommRing.ofInt_add, right_distrib]

private def smulVec (s : R) (u : Vec3 R) : Vec3 R :=
  ⟨s *ᵣ u.x, s *ᵣ u.y, s *ᵣ u.z⟩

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
-- Finite sum (`sumNat`) helpers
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

private theorem sumTorus_const (Lx Ly : Nat) (m : Int) :
    sumNat Lx (fun _ => sumNat Ly (fun _ => (ι m : R))) = ι (m * Int.ofNat (Lx * Ly)) := by
  have h1 : ∀ (_ : Nat), sumNat Ly (fun _ => (ι m : R)) = ι (Int.ofNat Ly) *ᵣ ι m :=
    fun _ => sumNat_const Ly (ι m)
  rw [sumNat_congr Lx _ _ (fun x _ => h1 x), sumNat_const,
      ← OrderedCommRing.mul_assoc, ← OrderedCommRing.ofInt_mul, ← OrderedCommRing.ofInt_mul]
  congr 1
  have hmul : Int.ofNat Lx * Int.ofNat Ly = Int.ofNat (Lx * Ly) := rfl
  rw [hmul, Int.mul_comm]

-- ============================================================================
-- Part (i): 3x3 Vector Channel LDLᵀ ⟹ Degree-2 Vector SOS ≥ 0
-- ============================================================================

def q1Entry (c : QuarticSOSCertificate) (i j : Fin 3) : Int :=
  c.d1Vec 0 * c.l1Mat i 0 * c.l1Mat j 0 +
  c.d1Vec 1 * c.l1Mat i 1 * c.l1Mat j 1 +
  c.d1Vec 2 * c.l1Mat i 2 * c.l1Mat j 2

private def sum3 (f : Fin 3 → R) : R :=
  (f 0 +ᵣ f 1) +ᵣ f 2

private def linCombVec3 (coeff : Fin 3 → Int) (v : Fin 3 → Vec3 R) : Vec3 R :=
  addVec (addVec
    (smulVec (ι (coeff 0)) (v 0))
    (smulVec (ι (coeff 1)) (v 1)))
    (smulVec (ι (coeff 2)) (v 2))

private theorem sum3_mul_left (c : R) (f : Fin 3 → R) :
    sum3 (fun i => c *ᵣ f i) = c *ᵣ sum3 f := by
  unfold sum3; dsimp only
  rw [OrderedCommRing.left_distrib, OrderedCommRing.left_distrib]

private theorem sum3_nonneg (f : Fin 3 → R) (h : ∀ i : Fin 3, Z ≼ f i) : Z ≼ sum3 f := by
  unfold sum3
  exact add_nonneg (add_nonneg (h 0) (h 1)) (h 2)

private theorem sum3_comm (f : Fin 3 → Fin 3 → R) :
    sum3 (fun i => sum3 (fun j => f i j)) = sum3 (fun j => sum3 (fun i => f i j)) := by
  unfold sum3; dsimp only; ac_rfl

private theorem normSq_linCombVec3 (coeff : Fin 3 → Int) (v : Fin 3 → Vec3 R) :
    Vec3.normSq (linCombVec3 coeff v) =
    sum3 (fun i => sum3 (fun j => ι (coeff i * coeff j) *ᵣ Vec3.dot (v i) (v j))) := by
  have hleft : ∀ w : Vec3 R,
      Vec3.dot (linCombVec3 coeff v) w = sum3 (fun i => ι (coeff i) *ᵣ Vec3.dot (v i) w) := by
    intro w; unfold linCombVec3 sum3; dsimp only
    rw [dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left]
  have hright : ∀ u : Vec3 R,
      Vec3.dot u (linCombVec3 coeff v) = sum3 (fun j => ι (coeff j) *ᵣ Vec3.dot u (v j)) := by
    intro u; rw [vec3_dot_comm, hleft]; unfold sum3; dsimp only
    rw [vec3_dot_comm (v 0) u, vec3_dot_comm (v 1) u, vec3_dot_comm (v 2) u]
  unfold Vec3.normSq
  rw [hleft]
  have hterm : ∀ i : Fin 3,
      ι (coeff i) *ᵣ Vec3.dot (v i) (linCombVec3 coeff v) =
      sum3 (fun j => ι (coeff i * coeff j) *ᵣ Vec3.dot (v i) (v j)) := by
    intro i
    rw [hright, ← sum3_mul_left]
    congr 1; funext j
    rw [← OrderedCommRing.mul_assoc, ← OrderedCommRing.ofInt_mul]
  congr 1; funext i; exact hterm i

def quadForm1 (c : QuarticSOSCertificate) (v : Fin 3 → Vec3 R) : R :=
  sum3 (fun i => sum3 (fun j => ι (q1Entry c i j) *ᵣ Vec3.dot (v i) (v j)))

def sosForm1 (c : QuarticSOSCertificate) (v : Fin 3 → Vec3 R) : R :=
  sum3 (fun k => ι (c.d1Vec k) *ᵣ Vec3.normSq (linCombVec3 (fun i => c.l1Mat i k) v))

theorem quadForm1_eq_sosForm1 (c : QuarticSOSCertificate) (v : Fin 3 → Vec3 R) :
    quadForm1 c v = sosForm1 c v := by
  have hinner : ∀ k : Fin 3,
      ι (c.d1Vec k) *ᵣ Vec3.normSq (linCombVec3 (fun i => c.l1Mat i k) v) =
      sum3 (fun i => sum3 (fun j =>
        ι (c.d1Vec k * c.l1Mat i k * c.l1Mat j k) *ᵣ Vec3.dot (v i) (v j))) := by
    intro k
    rw [normSq_linCombVec3, ← sum3_mul_left]
    congr 1; funext i
    rw [← sum3_mul_left]
    congr 1; funext j
    rw [← OrderedCommRing.mul_assoc, ← OrderedCommRing.ofInt_mul, Int.mul_assoc]
  unfold sosForm1
  have hsos : sum3 (fun k => ι (c.d1Vec k) *ᵣ Vec3.normSq (linCombVec3 (fun i => c.l1Mat i k) v)) =
      sum3 (fun k => sum3 (fun i => sum3 (fun j =>
        ι (c.d1Vec k * c.l1Mat i k * c.l1Mat j k) *ᵣ Vec3.dot (v i) (v j)))) := by
    congr 1; funext k; exact hinner k
  rw [hsos, sum3_comm]
  unfold quadForm1
  congr 1; funext i
  rw [sum3_comm]
  congr 1; funext j
  unfold q1Entry sum3; dsimp only
  rw [OrderedCommRing.ofInt_add, OrderedCommRing.ofInt_add, right_distrib, right_distrib]

theorem ldlt1_sos_nonneg (c : QuarticSOSCertificate)
    (hD1 : ∀ k : Fin 3, 0 ≤ c.d1Vec k) (v : Fin 3 → Vec3 R) :
    Z ≼ quadForm1 c v := by
  rw [quadForm1_eq_sosForm1]
  unfold sosForm1
  apply sum3_nonneg
  intro k
  exact OrderedCommRing.mul_nonneg _ _
    (OrderedCommRing.ofInt_nonneg (c.d1Vec k) (hD1 k))
    (vec3_normSq_nonneg _)

-- ============================================================================
-- Part (ii): 4x4 Scalar Channel LDLᵀ ⟹ Degree-4 (QUARTIC!) Scalar SOS ≥ 0
-- ============================================================================

def q2Entry (c : QuarticSOSCertificate) (i j : Fin 4) : Int :=
  c.d2Vec 0 * c.l2Mat i 0 * c.l2Mat j 0 +
  c.d2Vec 1 * c.l2Mat i 1 * c.l2Mat j 1 +
  c.d2Vec 2 * c.l2Mat i 2 * c.l2Mat j 2 +
  c.d2Vec 3 * c.l2Mat i 3 * c.l2Mat j 3

private def sum4 (f : Fin 4 → R) : R :=
  ((f 0 +ᵣ f 1) +ᵣ f 2) +ᵣ f 3

private def linCombScalar4 (coeff : Fin 4 → Int) (m : Fin 4 → R) : R :=
  sum4 (fun i => ι (coeff i) *ᵣ m i)

private theorem sum4_mul_left (c : R) (f : Fin 4 → R) :
    sum4 (fun i => c *ᵣ f i) = c *ᵣ sum4 f := by
  unfold sum4; dsimp only
  rw [OrderedCommRing.left_distrib, OrderedCommRing.left_distrib, OrderedCommRing.left_distrib]

private theorem sum4_mul_right (f : Fin 4 → R) (c : R) :
    sum4 (fun i => f i *ᵣ c) = sum4 f *ᵣ c := by
  unfold sum4; dsimp only
  rw [right_distrib, right_distrib, right_distrib]

private theorem sum4_nonneg (f : Fin 4 → R) (h : ∀ i : Fin 4, Z ≼ f i) : Z ≼ sum4 f := by
  unfold sum4
  exact add_nonneg (add_nonneg (add_nonneg (h 0) (h 1)) (h 2)) (h 3)

private theorem sum4_comm (f : Fin 4 → Fin 4 → R) :
    sum4 (fun i => sum4 (fun j => f i j)) = sum4 (fun j => sum4 (fun i => f i j)) := by
  unfold sum4; dsimp only; ac_rfl

private theorem sq_linCombScalar4 (coeff : Fin 4 → Int) (m : Fin 4 → R) :
    linCombScalar4 coeff m *ᵣ linCombScalar4 coeff m =
    sum4 (fun i => sum4 (fun j => ι (coeff i * coeff j) *ᵣ (m i *ᵣ m j))) := by
  unfold linCombScalar4
  rw [← sum4_mul_right]
  congr 1; funext i
  rw [← sum4_mul_left]
  congr 1; funext j
  rw [OrderedCommRing.ofInt_mul]
  ac_rfl

def quadForm2 (c : QuarticSOSCertificate) (m : Fin 4 → R) : R :=
  sum4 (fun i => sum4 (fun j => ι (q2Entry c i j) *ᵣ (m i *ᵣ m j)))

def sosForm2 (c : QuarticSOSCertificate) (m : Fin 4 → R) : R :=
  sum4 (fun k => ι (c.d2Vec k) *ᵣ (linCombScalar4 (fun i => c.l2Mat i k) m *ᵣ
                                   linCombScalar4 (fun i => c.l2Mat i k) m))

theorem quadForm2_eq_sosForm2 (c : QuarticSOSCertificate) (m : Fin 4 → R) :
    quadForm2 c m = sosForm2 c m := by
  have hinner : ∀ k : Fin 4,
      ι (c.d2Vec k) *ᵣ (linCombScalar4 (fun i => c.l2Mat i k) m *ᵣ
                        linCombScalar4 (fun i => c.l2Mat i k) m) =
      sum4 (fun i => sum4 (fun j =>
        ι (c.d2Vec k * c.l2Mat i k * c.l2Mat j k) *ᵣ (m i *ᵣ m j))) := by
    intro k
    rw [sq_linCombScalar4, ← sum4_mul_left]
    congr 1; funext i
    rw [← sum4_mul_left]
    congr 1; funext j
    rw [← OrderedCommRing.mul_assoc, ← OrderedCommRing.ofInt_mul, Int.mul_assoc]
  unfold sosForm2
  have hsos : sum4 (fun k => ι (c.d2Vec k) *ᵣ (linCombScalar4 (fun i => c.l2Mat i k) m *ᵣ
                                              linCombScalar4 (fun i => c.l2Mat i k) m)) =
      sum4 (fun k => sum4 (fun i => sum4 (fun j =>
        ι (c.d2Vec k * c.l2Mat i k * c.l2Mat j k) *ᵣ (m i *ᵣ m j)))) := by
    congr 1; funext k; exact hinner k
  rw [hsos, sum4_comm]
  unfold quadForm2
  congr 1; funext i
  rw [sum4_comm]
  congr 1; funext j
  unfold q2Entry sum4; dsimp only
  rw [OrderedCommRing.ofInt_add, OrderedCommRing.ofInt_add, OrderedCommRing.ofInt_add,
      right_distrib, right_distrib, right_distrib]

theorem ldlt2_sos_nonneg (c : QuarticSOSCertificate)
    (hD2 : ∀ k : Fin 4, 0 ≤ c.d2Vec k) (m : Fin 4 → R) :
    Z ≼ quadForm2 c m := by
  rw [quadForm2_eq_sosForm2]
  unfold sosForm2
  apply sum4_nonneg
  intro k
  exact OrderedCommRing.mul_nonneg _ _
    (OrderedCommRing.ofInt_nonneg (c.d2Vec k) (hD2 k))
    (sq_nonneg _)

-- ============================================================================
-- Part (iii): Pure-Kernel 10-Monomial Quartic Identity & Torus Soundness Bridge
-- ============================================================================

/-- Pure-kernel exact integer checker for a `QuarticSOSCertificate`.
    Evaluated strictly by Lean 4 kernel reduction (`by decide`). -/
def checkQuarticCert (c : QuarticSOSCertificate) : Bool :=
  let q1 := q1Entry c
  let q2 := q2Entry c
  let posDens := (0 < c.jDen) && (0 < c.kDen) && (0 < c.lamDen) && (0 < c.scaleDen)
  let nonnegD1 := (0 ≤ c.d1Vec 0) && (0 ≤ c.d1Vec 1) && (0 ≤ c.d1Vec 2)
  let nonnegD2 := (0 ≤ c.d2Vec 0) && (0 ≤ c.d2Vec 1) && (0 ≤ c.d2Vec 2) && (0 ≤ c.d2Vec 3)
  let trConst := q1 0 0 + q1 1 1 + q1 2 2 + q2 0 0
  let c01 := (q1 0 1 + q1 1 0) + (q2 0 1 + q2 1 0)
  let c12 := (q1 1 2 + q1 2 1) + (q2 0 2 + q2 2 0)
  let c20 := (q1 0 2 + q1 2 0) + (q2 0 3 + q2 3 0)
  posDens && nonnegD1 && nonnegD2 &&
  (trConst * c.lamDen == (-c.lamNum) * c.scaleDen) &&
  (c01 * c.jDen == c.jNum * c.scaleDen) &&
  (c12 * c.jDen == c.jNum * c.scaleDen) &&
  (c20 * c.jDen == c.jNum * c.scaleDen) &&
  (q2 1 1 * c.kDen == c.kNum * c.scaleDen) &&
  (q2 2 2 * c.kDen == c.kNum * c.scaleDen) &&
  (q2 3 3 * c.kDen == c.kNum * c.scaleDen) &&
  (q2 1 2 + q2 2 1 == 0) &&
  (q2 2 3 + q2 3 2 == 0) &&
  (q2 1 3 + q2 3 1 == 0)

private def triVec (s0 s1 s2 : Vec3 R) : Fin 3 → Vec3 R
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2

private def triMon (s0 s1 s2 : Vec3 R) : Fin 4 → R
  | ⟨0, _⟩ => O
  | ⟨1, _⟩ => Vec3.dot s0 s1
  | ⟨2, _⟩ => Vec3.dot s1 s2
  | ⟨3, _⟩ => Vec3.dot s2 s0

/-- Exact 10-monomial expansion of `quadForm1 c (triVec s0 s1 s2) + quadForm2 c (triMon s0 s1 s2)`
    modulo the unit-sphere constraints `‖s0‖² = ‖s1‖² = ‖s2‖² = 1` and vanishing cross-terms. -/
private theorem triangle_quartic_expand (c : QuarticSOSCertificate)
    (s0 s1 s2 : Vec3 R)
    (h0 : Vec3.IsUnitSpin s0) (h1 : Vec3.IsUnitSpin s1) (h2 : Vec3.IsUnitSpin s2)
    (hc12 : q2Entry c 1 2 + q2Entry c 2 1 = 0)
    (hc23 : q2Entry c 2 3 + q2Entry c 3 2 = 0)
    (hc13 : q2Entry c 1 3 + q2Entry c 3 1 = 0) :
    quadForm1 c (triVec s0 s1 s2) +ᵣ quadForm2 c (triMon s0 s1 s2) =
    ι (q1Entry c 0 0 + q1Entry c 1 1 + q1Entry c 2 2 + q2Entry c 0 0) +ᵣ
    (((ι ((q1Entry c 0 1 + q1Entry c 1 0) + (q2Entry c 0 1 + q2Entry c 1 0)) *ᵣ Vec3.dot s0 s1) +ᵣ
      (ι ((q1Entry c 1 2 + q1Entry c 2 1) + (q2Entry c 0 2 + q2Entry c 2 0)) *ᵣ Vec3.dot s1 s2)) +ᵣ
     (ι ((q1Entry c 0 2 + q1Entry c 2 0) + (q2Entry c 0 3 + q2Entry c 3 0)) *ᵣ Vec3.dot s2 s0)) +ᵣ
    (((ι (q2Entry c 1 1) *ᵣ (Vec3.dot s0 s1 *ᵣ Vec3.dot s0 s1)) +ᵣ
      (ι (q2Entry c 2 2) *ᵣ (Vec3.dot s1 s2 *ᵣ Vec3.dot s1 s2))) +ᵣ
     (ι (q2Entry c 3 3) *ᵣ (Vec3.dot s2 s0 *ᵣ Vec3.dot s2 s0))) := by
  let g01 : R := Vec3.dot s0 s1
  let g12 : R := Vec3.dot s1 s2
  let g20 : R := Vec3.dot s2 s0
  unfold quadForm1 quadForm2 sum3 sum4
  dsimp only [triVec, triMon]
  have h00 : Vec3.dot s0 s0 = O := h0
  have h11 : Vec3.dot s1 s1 = O := h1
  have h22 : Vec3.dot s2 s2 = O := h2
  have h10 : Vec3.dot s1 s0 = g01 := vec3_dot_comm s1 s0
  have h21 : Vec3.dot s2 s1 = g12 := vec3_dot_comm s2 s1
  have h02 : Vec3.dot s0 s2 = g20 := vec3_dot_comm s0 s2
  rw [h00, h11, h22, h10, h21, h02]
  change ((((ι (q1Entry c 0 0) *ᵣ O +ᵣ ι (q1Entry c 0 1) *ᵣ g01) +ᵣ ι (q1Entry c 0 2) *ᵣ g20) +ᵣ
           ((ι (q1Entry c 1 0) *ᵣ g01 +ᵣ ι (q1Entry c 1 1) *ᵣ O) +ᵣ ι (q1Entry c 1 2) *ᵣ g12)) +ᵣ
          ((ι (q1Entry c 2 0) *ᵣ g20 +ᵣ ι (q1Entry c 2 1) *ᵣ g12) +ᵣ ι (q1Entry c 2 2) *ᵣ O)) +ᵣ
         ((((((ι (q2Entry c 0 0) *ᵣ (O *ᵣ O) +ᵣ ι (q2Entry c 0 1) *ᵣ (O *ᵣ g01)) +ᵣ
              ι (q2Entry c 0 2) *ᵣ (O *ᵣ g12)) +ᵣ ι (q2Entry c 0 3) *ᵣ (O *ᵣ g20)) +ᵣ
            (((ι (q2Entry c 1 0) *ᵣ (g01 *ᵣ O) +ᵣ ι (q2Entry c 1 1) *ᵣ (g01 *ᵣ g01)) +ᵣ
              ι (q2Entry c 1 2) *ᵣ (g01 *ᵣ g12)) +ᵣ ι (q2Entry c 1 3) *ᵣ (g01 *ᵣ g20))) +ᵣ
           (((ι (q2Entry c 2 0) *ᵣ (g12 *ᵣ O) +ᵣ ι (q2Entry c 2 1) *ᵣ (g12 *ᵣ g01)) +ᵣ
             ι (q2Entry c 2 2) *ᵣ (g12 *ᵣ g12)) +ᵣ ι (q2Entry c 2 3) *ᵣ (g12 *ᵣ g20))) +ᵣ
          (((ι (q2Entry c 3 0) *ᵣ (g20 *ᵣ O) +ᵣ ι (q2Entry c 3 1) *ᵣ (g20 *ᵣ g01)) +ᵣ
            ι (q2Entry c 3 2) *ᵣ (g20 *ᵣ g12)) +ᵣ ι (q2Entry c 3 3) *ᵣ (g20 *ᵣ g20))) = _
  rw [OrderedCommRing.one_mul, OrderedCommRing.one_mul, OrderedCommRing.one_mul,
      OrderedCommRing.one_mul,
      mul_one, mul_one, mul_one, mul_one, mul_one, mul_one, mul_one]
  rw [OrderedCommRing.mul_comm g12 g01, OrderedCommRing.mul_comm g20 g01,
      OrderedCommRing.mul_comm g20 g12]
  have hgroup :
      ((((ι (q1Entry c 0 0) +ᵣ ι (q1Entry c 0 1) *ᵣ g01) +ᵣ ι (q1Entry c 0 2) *ᵣ g20) +ᵣ
        ((ι (q1Entry c 1 0) *ᵣ g01 +ᵣ ι (q1Entry c 1 1)) +ᵣ ι (q1Entry c 1 2) *ᵣ g12)) +ᵣ
       ((ι (q1Entry c 2 0) *ᵣ g20 +ᵣ ι (q1Entry c 2 1) *ᵣ g12) +ᵣ ι (q1Entry c 2 2))) +ᵣ
      ((((((ι (q2Entry c 0 0) +ᵣ ι (q2Entry c 0 1) *ᵣ g01) +ᵣ
           ι (q2Entry c 0 2) *ᵣ g12) +ᵣ ι (q2Entry c 0 3) *ᵣ g20) +ᵣ
         (((ι (q2Entry c 1 0) *ᵣ g01 +ᵣ ι (q2Entry c 1 1) *ᵣ (g01 *ᵣ g01)) +ᵣ
           ι (q2Entry c 1 2) *ᵣ (g01 *ᵣ g12)) +ᵣ ι (q2Entry c 1 3) *ᵣ (g01 *ᵣ g20))) +ᵣ
        (((ι (q2Entry c 2 0) *ᵣ g12 +ᵣ ι (q2Entry c 2 1) *ᵣ (g01 *ᵣ g12)) +ᵣ
          ι (q2Entry c 2 2) *ᵣ (g12 *ᵣ g12)) +ᵣ ι (q2Entry c 2 3) *ᵣ (g12 *ᵣ g20))) +ᵣ
       (((ι (q2Entry c 3 0) *ᵣ g20 +ᵣ ι (q2Entry c 3 1) *ᵣ (g01 *ᵣ g20)) +ᵣ
         ι (q2Entry c 3 2) *ᵣ (g12 *ᵣ g20)) +ᵣ ι (q2Entry c 3 3) *ᵣ (g20 *ᵣ g20))) =
      (((ι (q1Entry c 0 0) +ᵣ ι (q1Entry c 1 1)) +ᵣ ι (q1Entry c 2 2)) +ᵣ ι (q2Entry c 0 0)) +ᵣ
      ((((ι (q1Entry c 0 1) *ᵣ g01 +ᵣ ι (q1Entry c 1 0) *ᵣ g01) +ᵣ
         (ι (q2Entry c 0 1) *ᵣ g01 +ᵣ ι (q2Entry c 1 0) *ᵣ g01)) +ᵣ
        ((ι (q1Entry c 1 2) *ᵣ g12 +ᵣ ι (q1Entry c 2 1) *ᵣ g12) +ᵣ
         (ι (q2Entry c 0 2) *ᵣ g12 +ᵣ ι (q2Entry c 2 0) *ᵣ g12))) +ᵣ
       ((ι (q1Entry c 0 2) *ᵣ g20 +ᵣ ι (q1Entry c 2 0) *ᵣ g20) +ᵣ
        (ι (q2Entry c 0 3) *ᵣ g20 +ᵣ ι (q2Entry c 3 0) *ᵣ g20))) +ᵣ
      (((ι (q2Entry c 1 1) *ᵣ (g01 *ᵣ g01) +ᵣ ι (q2Entry c 2 2) *ᵣ (g12 *ᵣ g12)) +ᵣ
        ι (q2Entry c 3 3) *ᵣ (g20 *ᵣ g20)) +ᵣ
       (((ι (q2Entry c 1 2) *ᵣ (g01 *ᵣ g12) +ᵣ ι (q2Entry c 2 1) *ᵣ (g01 *ᵣ g12)) +ᵣ
         (ι (q2Entry c 2 3) *ᵣ (g12 *ᵣ g20) +ᵣ ι (q2Entry c 3 2) *ᵣ (g12 *ᵣ g20))) +ᵣ
        (ι (q2Entry c 1 3) *ᵣ (g01 *ᵣ g20) +ᵣ ι (q2Entry c 3 1) *ᵣ (g01 *ᵣ g20)))) := by
    ac_rfl
  rw [hgroup]
  rw [← OrderedCommRing.ofInt_add, ← OrderedCommRing.ofInt_add, ← OrderedCommRing.ofInt_add]
  repeat rw [combine_int_mul]
  rw [hc12, hc23, hc13, OrderedCommRing.ofInt_zero, zero_mul, zero_mul, zero_mul,
      OrderedCommRing.zero_add, OrderedCommRing.zero_add, add_zero]

/-- **Main Quartic Soundness Theorem:** If `checkQuarticCert c = true`, then for EVERY
    linearly ordered commutative ring `R`, EVERY periodic `Lx × Ly` triangular torus
    (`Lx, Ly ≥ 1`), and EVERY valid unit-vector spin configuration `cfg`, the exact
    thermodynamic-limit bilinear-biquadratic lower bound holds. -/
theorem quartic_sos_certificate_sound (c : QuarticSOSCertificate)
    (hcheck : checkQuarticCert c = true) :
    BBQEnergyLowerBound c.jNum c.jDen c.kNum c.kDen c.lamNum c.lamDen := by
  unfold checkQuarticCert at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  rcases hcheck with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hjD, hkD⟩, hlamD⟩, hsD⟩, ⟨⟨hd10, hd11⟩, hd12⟩⟩, ⟨⟨⟨hd20, hd21⟩, hd22⟩, hd23⟩⟩,
      hTr⟩, h01⟩, h12⟩, h20⟩, hk1⟩, hk2⟩, hk3⟩, hc12⟩, hc23⟩, hc13⟩
  intro R inst Lx Ly hLx hLy cfg hvalid
  have hD1 : ∀ k : Fin 3, 0 ≤ c.d1Vec k := by
    intro k; match k with
    | ⟨0, _⟩ => exact hd10
    | ⟨1, _⟩ => exact hd11
    | ⟨2, _⟩ => exact hd12
  have hD2 : ∀ k : Fin 4, 0 ≤ c.d2Vec k := by
    intro k; match k with
    | ⟨0, _⟩ => exact hd20
    | ⟨1, _⟩ => exact hd21
    | ⟨2, _⟩ => exact hd22
    | ⟨3, _⟩ => exact hd23
  -- Per-triangle inequality: S * (lamDen * h_scaled(x,y) - jDen * kDen * lamNum) ≥ 0
  let M : Int := c.jDen * c.kDen * c.lamDen
  have hM_nonneg : 0 ≤ M := by
    have h1 : 0 < c.jDen * c.kDen := Int.mul_pos hjD hkD
    have h2 : 0 < M := Int.mul_pos h1 hlamD
    omega
  have htri_nonneg : ∀ x y,
      OrderedCommRing.le OrderedCommRing.zero
        ((-ᵣOrderedCommRing.ofInt (R := R) (c.jDen * c.kDen * c.lamNum)) +ᵣ
          (OrderedCommRing.ofInt c.lamDen *ᵣ
            triangleEnergyScaled hLx hLy c.jNum c.jDen c.kNum c.kDen cfg x y)) := by
    intro x y
    let s0 := cfg.S (wrapFin Lx hLx x) (wrapFin Ly hLy y)
    let s1 := cfg.S (wrapFin Lx hLx (x + 1)) (wrapFin Ly hLy y)
    let s2 := cfg.S (wrapFin Lx hLx x) (wrapFin Ly hLy (y + 1))
    have hsos : OrderedCommRing.le OrderedCommRing.zero
        (quadForm1 c (triVec s0 s1 s2) +ᵣ quadForm2 c (triMon s0 s1 s2)) :=
      add_nonneg (ldlt1_sos_nonneg c hD1 _) (ldlt2_sos_nonneg c hD2 _)
    have hMsos : OrderedCommRing.le OrderedCommRing.zero
        (OrderedCommRing.ofInt M *ᵣ
          (quadForm1 c (triVec s0 s1 s2) +ᵣ quadForm2 c (triMon s0 s1 s2))) :=
      OrderedCommRing.mul_nonneg _ _ (OrderedCommRing.ofInt_nonneg M hM_nonneg) hsos
    rw [triangle_quartic_expand c s0 s1 s2 (hvalid _ _) (hvalid _ _) (hvalid _ _) hc12 hc23 hc13] at hMsos
    -- Match M * (expanded SOS) == scaleDen * (-jDen*kDen*lamNum + lamDen * triangleEnergyScaled)
    have hM_tr : M * (q1Entry c 0 0 + q1Entry c 1 1 + q1Entry c 2 2 + q2Entry c 0 0) =
        c.scaleDen * (-(c.jDen * c.kDen * c.lamNum)) := by
      dsimp only [M]
      have : (c.jDen * c.kDen * c.lamDen) * (q1Entry c 0 0 + q1Entry c 1 1 + q1Entry c 2 2 + q2Entry c 0 0) =
          (c.jDen * c.kDen) * ((q1Entry c 0 0 + q1Entry c 1 1 + q1Entry c 2 2 + q2Entry c 0 0) * c.lamDen) := by
        ac_rfl
      rw [this, hTr, Int.neg_mul]
      simp only [Int.mul_neg]
      congr 1; ac_rfl
    have hM_j : ∀ t : Int, t * c.jDen = c.jNum * c.scaleDen →
        M * t = c.scaleDen * (c.lamDen * (c.jNum * c.kDen)) := by
      intro t ht; dsimp only [M]
      have : (c.jDen * c.kDen * c.lamDen) * t = (t * c.jDen) * (c.kDen * c.lamDen) := by ac_rfl
      rw [this, ht]; ac_rfl
    have hM_k : ∀ t : Int, t * c.kDen = c.kNum * c.scaleDen →
        M * t = c.scaleDen * (c.lamDen * (c.kNum * c.jDen)) := by
      intro t ht; dsimp only [M]
      have : (c.jDen * c.kDen * c.lamDen) * t = (t * c.kDen) * (c.jDen * c.lamDen) := by ac_rfl
      rw [this, ht]; ac_rfl
    have hident :
        OrderedCommRing.ofInt (R := R) M *ᵣ
          (OrderedCommRing.ofInt (q1Entry c 0 0 + q1Entry c 1 1 + q1Entry c 2 2 + q2Entry c 0 0) +ᵣ
           (((OrderedCommRing.ofInt ((q1Entry c 0 1 + q1Entry c 1 0) + (q2Entry c 0 1 + q2Entry c 1 0)) *ᵣ Vec3.dot s0 s1) +ᵣ
             (OrderedCommRing.ofInt ((q1Entry c 1 2 + q1Entry c 2 1) + (q2Entry c 0 2 + q2Entry c 2 0)) *ᵣ Vec3.dot s1 s2)) +ᵣ
            (OrderedCommRing.ofInt ((q1Entry c 0 2 + q1Entry c 2 0) + (q2Entry c 0 3 + q2Entry c 3 0)) *ᵣ Vec3.dot s2 s0)) +ᵣ
           (((OrderedCommRing.ofInt (q2Entry c 1 1) *ᵣ (Vec3.dot s0 s1 *ᵣ Vec3.dot s0 s1)) +ᵣ
             (OrderedCommRing.ofInt (q2Entry c 2 2) *ᵣ (Vec3.dot s1 s2 *ᵣ Vec3.dot s1 s2))) +ᵣ
            (OrderedCommRing.ofInt (q2Entry c 3 3) *ᵣ (Vec3.dot s2 s0 *ᵣ Vec3.dot s2 s0)))) =
        OrderedCommRing.ofInt c.scaleDen *ᵣ
          ((-ᵣOrderedCommRing.ofInt (c.jDen * c.kDen * c.lamNum)) +ᵣ
           (OrderedCommRing.ofInt c.lamDen *ᵣ
             triangleEnergyScaled hLx hLy c.jNum c.jDen c.kNum c.kDen cfg x y)) := by
      unfold triangleEnergyScaled
      dsimp only
      repeat rw [OrderedCommRing.left_distrib]
      repeat rw [← OrderedCommRing.mul_assoc]
      rw [← OrderedCommRing.ofInt_neg]
      repeat rw [← OrderedCommRing.ofInt_mul]
      rw [hM_tr, hM_j _ h01, hM_j _ h12, hM_j _ h20, hM_k _ hk1, hM_k _ hk2, hM_k _ hk3]
      simp only [Int.mul_assoc]
      dsimp only [s0, s1, s2]
      ac_rfl
    rw [hident] at hMsos
    have hz : OrderedCommRing.ofInt (R := R) c.scaleDen *ᵣ OrderedCommRing.zero = OrderedCommRing.zero := mul_zero _
    rw [← hz] at hMsos
    exact OrderedCommRing.le_of_mul_pos c.scaleDen hsD _ _ hMsos
  -- Sum the per-triangle inequality over all Lx * Ly up-triangles on the periodic torus!
  have hsum : OrderedCommRing.le OrderedCommRing.zero
      (sumNat Lx (fun x => sumNat Ly (fun y =>
        (-ᵣOrderedCommRing.ofInt (R := R) (c.jDen * c.kDen * c.lamNum)) +ᵣ
        (OrderedCommRing.ofInt c.lamDen *ᵣ
          triangleEnergyScaled hLx hLy c.jNum c.jDen c.kNum c.kDen cfg x y)))) := by
    apply sumNat_nonneg; intro x _
    apply sumNat_nonneg; intro y _
    exact htri_nonneg x y
  have hsplit :
      sumNat Lx (fun x => sumNat Ly (fun y =>
        (-ᵣOrderedCommRing.ofInt (R := R) (c.jDen * c.kDen * c.lamNum)) +ᵣ
        (OrderedCommRing.ofInt c.lamDen *ᵣ
          triangleEnergyScaled hLx hLy c.jNum c.jDen c.kNum c.kDen cfg x y))) =
      (-ᵣOrderedCommRing.ofInt (c.jDen * c.kDen * c.lamNum * Int.ofNat (Lx * Ly))) +ᵣ
      (OrderedCommRing.ofInt c.lamDen *ᵣ
        totalEnergyScaled hLx hLy c.jNum c.jDen c.kNum c.kDen cfg) := by
    have hinner : ∀ x,
        sumNat Ly (fun y =>
          (-ᵣOrderedCommRing.ofInt (R := R) (c.jDen * c.kDen * c.lamNum)) +ᵣ
          (OrderedCommRing.ofInt c.lamDen *ᵣ
            triangleEnergyScaled hLx hLy c.jNum c.jDen c.kNum c.kDen cfg x y)) =
        sumNat Ly (fun _ => OrderedCommRing.ofInt (R := R) (-(c.jDen * c.kDen * c.lamNum))) +ᵣ
        (OrderedCommRing.ofInt c.lamDen *ᵣ
          sumNat Ly (fun y => triangleEnergyScaled hLx hLy c.jNum c.jDen c.kNum c.kDen cfg x y)) := by
      intro x
      rw [sumNat_add, sumNat_mul_left]
      congr 1
      apply sumNat_congr; intro y _; exact (OrderedCommRing.ofInt_neg _).symm
    rw [sumNat_congr Lx _ _ (fun x _ => hinner x), sumNat_add, sumNat_mul_left, sumTorus_const]
    unfold totalEnergyScaled
    congr 1
    rw [Int.neg_mul, OrderedCommRing.ofInt_neg]
  rw [hsplit] at hsum
  exact le_of_neg_add_nonneg hsum

-- ============================================================================
-- Part (iv): Exact Rational Upper Bounds (3-Sublattice Umbrella & Ferromagnet)
-- ============================================================================

/-- Exact 3×3-periodic non-coplanar 3-sublattice umbrella configuration over ANY `OrderedField R`:
    `u0 = (a, b, b)/d`, `u1 = (b, a, b)/d`, `u2 = (b, b, a)/d`, assigned to sublattice `(x + 2y) % 3`.
    Whenever `d ≠ 0` and `a² + 2b² = d²`, every spin lies on `S²`, every nearest-neighbor bond
    has exact dot product `(2ab + b²)/d²`, and the per-site energy density equals `lamNum/lamDen`. -/
theorem umbrella3_upper_bound_sound
    (jNum jDen kNum kDen lamNum lamDen a b d : Int)
    (hd : d ≠ 0)
    (hnorm : a * a + 2 * (b * b) = d * d)
    (henergy :
      let g := 2 * a * b + b * b
      let d2 := d * d
      lamDen * (3 * (jNum * kDen * g * d2 + kNum * jDen * (g * g))) =
      (jDen * kDen * lamNum) * (d2 * d2)) :
    BBQEnergyUpperBoundAttained jNum jDen kNum kDen lamNum lamDen := by
  intro R instF
  let invD : R := OrderedField.inv (R := R) (OrderedCommRing.ofInt d)
  have hd_ne : OrderedCommRing.ofInt d ≠ (OrderedCommRing.zero : R) :=
    OrderedField.ofInt_ne_zero (R := R) d hd
  have hd_inv : OrderedCommRing.ofInt d *ᵣ invD = O :=
    OrderedField.mul_inv_cancel _ hd_ne
  let ad : R := OrderedCommRing.ofInt a *ᵣ invD
  let bd : R := OrderedCommRing.ofInt b *ᵣ invD
  let u0 : Vec3 R := ⟨ad, bd, bd⟩
  let u1 : Vec3 R := ⟨bd, ad, bd⟩
  let u2 : Vec3 R := ⟨bd, bd, ad⟩
  let invD2 : R := invD *ᵣ invD
  let invD4 : R := invD2 *ᵣ invD2
  have hd2_inv : OrderedCommRing.ofInt (d * d) *ᵣ invD2 = O := by
    rw [OrderedCommRing.ofInt_mul]
    have : (OrderedCommRing.ofInt (R := R) d *ᵣ OrderedCommRing.ofInt d) *ᵣ (invD *ᵣ invD) =
           (OrderedCommRing.ofInt d *ᵣ invD) *ᵣ (OrderedCommRing.ofInt d *ᵣ invD) := by ac_rfl
    rw [this, hd_inv, OrderedCommRing.one_mul]
  have hd4_inv : OrderedCommRing.ofInt ((d * d) * (d * d)) *ᵣ invD4 = O := by
    rw [OrderedCommRing.ofInt_mul]
    have : (OrderedCommRing.ofInt (R := R) (d * d) *ᵣ OrderedCommRing.ofInt (d * d)) *ᵣ (invD2 *ᵣ invD2) =
           (OrderedCommRing.ofInt (d * d) *ᵣ invD2) *ᵣ (OrderedCommRing.ofInt (d * d) *ᵣ invD2) := by ac_rfl
    rw [this, hd2_inv, OrderedCommRing.one_mul]
  have hmul_sd : ∀ m n : Int,
      (OrderedCommRing.ofInt (R := R) m *ᵣ invD) *ᵣ (OrderedCommRing.ofInt n *ᵣ invD) =
      OrderedCommRing.ofInt (m * n) *ᵣ invD2 := by
    intro m n; dsimp only [invD2]; rw [OrderedCommRing.ofInt_mul]; ac_rfl
  have hu0 : Vec3.IsUnitSpin u0 := by
    unfold Vec3.IsUnitSpin Vec3.normSq Vec3.dot; dsimp only [u0, ad, bd]
    rw [hmul_sd, hmul_sd, combine_int_mul, combine_int_mul]
    have : a * a + b * b + b * b = d * d := by omega
    rw [this, hd2_inv]
  have hu1 : Vec3.IsUnitSpin u1 := by
    unfold Vec3.IsUnitSpin Vec3.normSq Vec3.dot; dsimp only [u1, ad, bd]
    rw [hmul_sd, hmul_sd, combine_int_mul, combine_int_mul]
    have : b * b + a * a + b * b = d * d := by omega
    rw [this, hd2_inv]
  have hu2 : Vec3.IsUnitSpin u2 := by
    unfold Vec3.IsUnitSpin Vec3.normSq Vec3.dot; dsimp only [u2, ad, bd]
    rw [hmul_sd, hmul_sd, combine_int_mul, combine_int_mul]
    have : b * b + b * b + a * a = d * d := by omega
    rw [this, hd2_inv]
  let g : Int := 2 * a * b + b * b
  have hdot01 : Vec3.dot u0 u1 = OrderedCommRing.ofInt g *ᵣ invD2 := by
    unfold Vec3.dot; dsimp only [u0, u1, ad, bd]
    rw [hmul_sd, hmul_sd, hmul_sd, combine_int_mul, combine_int_mul]
    have : a * b + b * a + b * b = g := by
      dsimp only [g]
      have hba : b * a = a * b := Int.mul_comm b a
      rw [hba, Int.mul_assoc]; omega
    rw [this]
  have hdot12 : Vec3.dot u1 u2 = OrderedCommRing.ofInt g *ᵣ invD2 := by
    unfold Vec3.dot; dsimp only [u1, u2, ad, bd]
    rw [hmul_sd, hmul_sd, hmul_sd, combine_int_mul, combine_int_mul]
    have : b * b + a * b + b * a = g := by
      dsimp only [g]
      have hba : b * a = a * b := Int.mul_comm b a
      rw [hba, Int.mul_assoc]; omega
    rw [this]
  have hdot20 : Vec3.dot u2 u0 = OrderedCommRing.ofInt g *ᵣ invD2 := by
    unfold Vec3.dot; dsimp only [u2, u0, ad, bd]
    rw [hmul_sd, hmul_sd, hmul_sd, combine_int_mul, combine_int_mul]
    have : b * a + b * b + a * b = g := by
      dsimp only [g]
      have hba : b * a = a * b := Int.mul_comm b a
      rw [hba, Int.mul_assoc]; omega
    rw [this]
  have hdot10 : Vec3.dot u1 u0 = OrderedCommRing.ofInt g *ᵣ invD2 := by rw [vec3_dot_comm, hdot01]
  have hdot21 : Vec3.dot u2 u1 = OrderedCommRing.ofInt g *ᵣ invD2 := by rw [vec3_dot_comm, hdot12]
  have hdot02 : Vec3.dot u0 u2 = OrderedCommRing.ofInt g *ᵣ invD2 := by rw [vec3_dot_comm, hdot20]
  let sub : Nat → Vec3 R := fun r => if r == 0 then u0 else if r == 1 then u1 else u2
  let cfg : TriangularConfig R 3 3 := { S := fun x y => sub ((x.val + 2 * y.val) % 3) }
  refine ⟨3, 3, by decide, by decide, cfg, ?_, ?_⟩
  · intro x y; dsimp only [cfg, sub]
    split
    · exact hu0
    · split
      · exact hu1
      · exact hu2
  · -- Every up-triangle on the 3×3 torus has all 3 distinct sublattices, hence identical energy!
    let eTriInt : Int := 3 * (jNum * kDen * g * (d * d) + kNum * jDen * (g * g))
    have htri_val : ∀ x y, x < 3 → y < 3 →
        triangleEnergyScaled (by decide : 0 < 3) (by decide : 0 < 3)
          jNum jDen kNum kDen cfg x y =
        OrderedCommRing.ofInt eTriInt *ᵣ invD4 := by
      intro x y hx hy
      -- Every pair (x, y) in {0,1,2}^2 gives distinct sublattices for (x,y), (x+1,y), (x,y+1)
      have hdots :
          Vec3.dot (cfg.S (wrapFin 3 (by decide) x) (wrapFin 3 (by decide) y))
                   (cfg.S (wrapFin 3 (by decide) (x + 1)) (wrapFin 3 (by decide) y)) =
            OrderedCommRing.ofInt g *ᵣ invD2 ∧
          Vec3.dot (cfg.S (wrapFin 3 (by decide) (x + 1)) (wrapFin 3 (by decide) y))
                   (cfg.S (wrapFin 3 (by decide) x) (wrapFin 3 (by decide) (y + 1))) =
            OrderedCommRing.ofInt g *ᵣ invD2 ∧
          Vec3.dot (cfg.S (wrapFin 3 (by decide) x) (wrapFin 3 (by decide) (y + 1)))
                   (cfg.S (wrapFin 3 (by decide) x) (wrapFin 3 (by decide) y)) =
            OrderedCommRing.ofInt g *ᵣ invD2 := by
        have hcases : (x = 0 ∨ x = 1 ∨ x = 2) ∧ (y = 0 ∨ y = 1 ∨ y = 2) := by omega
        rcases hcases with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;>
          simp [cfg, sub, wrapFin, hdot01, hdot12, hdot20]
      unfold triangleEnergyScaled
      dsimp only
      rw [hdots.1, hdots.2.1, hdots.2.2]
      have hsq : (OrderedCommRing.ofInt (R := R) g *ᵣ invD2) *ᵣ (OrderedCommRing.ofInt g *ᵣ invD2) =
          OrderedCommRing.ofInt (g * g) *ᵣ invD4 := by
        dsimp only [invD4]; rw [OrderedCommRing.ofInt_mul]; ac_rfl
      have hlin_lift : OrderedCommRing.ofInt (R := R) g *ᵣ invD2 =
          OrderedCommRing.ofInt (g * (d * d)) *ᵣ invD4 := by
        have : OrderedCommRing.ofInt (R := R) (g * (d * d)) *ᵣ invD4 =
            (OrderedCommRing.ofInt g *ᵣ invD2) *ᵣ (OrderedCommRing.ofInt (d * d) *ᵣ invD2) := by
          rw [OrderedCommRing.ofInt_mul]; dsimp only [invD4]; ac_rfl
        rw [this, hd2_inv, mul_one]
      rw [hsq, hlin_lift]
      rw [combine_int_mul, combine_int_mul, combine_int_mul, combine_int_mul]
      rw [← OrderedCommRing.mul_assoc (OrderedCommRing.ofInt (jNum * kDen)),
          ← OrderedCommRing.mul_assoc (OrderedCommRing.ofInt (kNum * jDen)),
          ← OrderedCommRing.ofInt_mul, ← OrderedCommRing.ofInt_mul, combine_int_mul]
      congr 1; congr 1
      dsimp only [eTriInt]
      have h3a : g * (d * d) + g * (d * d) + g * (d * d) = 3 * (g * (d * d)) := by omega
      have h3b : g * g + g * g + g * g = 3 * (g * g) := by omega
      have h3mul : ∀ p q : Int, p * (3 * q) = 3 * (p * q) := fun _ _ => by ac_rfl
      rw [h3a, h3b, h3mul, h3mul, ← Int.mul_add]
      congr 1; congr 1; ac_rfl
    unfold totalEnergyScaled
    have hsum_eq :
        sumNat 3 (fun x => sumNat 3 (fun y =>
          triangleEnergyScaled (by decide : 0 < 3) (by decide : 0 < 3)
            jNum jDen kNum kDen cfg x y)) =
        OrderedCommRing.ofInt (9 * eTriInt) *ᵣ invD4 := by
      have h1 : ∀ x, x < 3 →
          sumNat 3 (fun y => triangleEnergyScaled (by decide : 0 < 3) (by decide : 0 < 3)
            jNum jDen kNum kDen cfg x y) =
          OrderedCommRing.ofInt (3 * eTriInt) *ᵣ invD4 := by
        intro x hx
        rw [sumNat_congr 3 _ _ (fun y hy => htri_val x y hx hy), sumNat_const,
            ← OrderedCommRing.mul_assoc, ← OrderedCommRing.ofInt_mul]
        rfl
      rw [sumNat_congr 3 _ _ h1, sumNat_const,
          ← OrderedCommRing.mul_assoc, ← OrderedCommRing.ofInt_mul]
      congr 1; congr 1
      change 3 * (3 * eTriInt) = 9 * eTriInt
      omega
    rw [hsum_eq, ← OrderedCommRing.mul_assoc, ← OrderedCommRing.ofInt_mul]
    have h9 : lamDen * (9 * eTriInt) = (jDen * kDen * lamNum * Int.ofNat (3 * 3)) * ((d * d) * (d * d)) := by
      have h9nat : Int.ofNat (3 * 3) = 9 := rfl
      rw [h9nat]
      have hl : lamDen * (9 * eTriInt) = 9 * (lamDen * eTriInt) := by ac_rfl
      rw [hl, henergy]; ac_rfl
    rw [h9, OrderedCommRing.ofInt_mul, OrderedCommRing.mul_assoc, hd4_inv, mul_one]

/-- Exact 1×1-periodic ferromagnetic configuration `S(0,0) = (0,0,1)` over ANY `OrderedField R`. -/
theorem ferro_upper_bound_sound
    (jNum jDen kNum kDen lamNum lamDen : Int)
    (henergy : lamDen * (3 * (jNum * kDen + kNum * jDen)) = jDen * kDen * lamNum) :
    BBQEnergyUpperBoundAttained jNum jDen kNum kDen lamNum lamDen := by
  intro R instF
  let up : Vec3 R := ⟨OrderedCommRing.zero, OrderedCommRing.zero, OrderedCommRing.one⟩
  let cfg : TriangularConfig R 1 1 := { S := fun _ _ => up }
  have hunit : Vec3.IsUnitSpin up := by
    unfold Vec3.IsUnitSpin Vec3.normSq Vec3.dot; dsimp only [up]
    rw [mul_zero, OrderedCommRing.zero_add, OrderedCommRing.zero_add, OrderedCommRing.one_mul]
  refine ⟨1, 1, by decide, by decide, cfg, (fun _ _ => hunit), ?_⟩
  simp only [totalEnergyScaled, sumNat, triangleEnergyScaled, cfg]
  rw [OrderedCommRing.zero_add, OrderedCommRing.zero_add]
  have hdot : Vec3.dot up up = O := hunit
  rw [hdot, OrderedCommRing.one_mul]
  have h3 : (O +ᵣ O) +ᵣ O = OrderedCommRing.ofInt (R := R) 3 := by
    rw [← OrderedCommRing.ofInt_one, ← OrderedCommRing.ofInt_add, ← OrderedCommRing.ofInt_add]
    rfl
  rw [h3, ← OrderedCommRing.ofInt_mul, ← OrderedCommRing.ofInt_mul,
      ← OrderedCommRing.ofInt_add, ← OrderedCommRing.ofInt_mul]
  congr 1
  have hnat1 : Int.ofNat (1 * 1) = 1 := rfl
  rw [hnat1, Int.mul_one, ← henergy]
  congr 1
  rw [Int.mul_add]
  congr 1 <;> ac_rfl

-- ============================================================================
-- Main Certified Theorems (PURE KERNEL `by decide`, ZERO `native_decide`, ZERO `sorry`)
-- ============================================================================

theorem thm_bbq_120_lower : stmt_bbq_120_lower :=
  quartic_sos_certificate_sound cert_bbq_120 (by decide)

theorem thm_bbq_afm_umb_lower : stmt_bbq_afm_umb_lower :=
  quartic_sos_certificate_sound cert_bbq_afm_umb (by decide)

theorem thm_bbq_afm_umb_upper : stmt_bbq_afm_umb_upper :=
  umbrella3_upper_bound_sound 96 1 121 1 (-6912) 121 (-7) 6 11
    (by decide) (by decide) (by decide)

theorem thm_bbq_frust_afm_lower : stmt_bbq_frust_afm_lower :=
  quartic_sos_certificate_sound cert_bbq_frust_afm (by decide)

theorem thm_bbq_orth_lower : stmt_bbq_orth_lower :=
  quartic_sos_certificate_sound cert_bbq_orth (by decide)

theorem thm_bbq_orth_upper : stmt_bbq_orth_upper :=
  umbrella3_upper_bound_sound 0 1 1 1 0 1 (-1) 2 3
    (by decide) (by decide) (by decide)

theorem thm_bbq_frust_fm_lower : stmt_bbq_frust_fm_lower :=
  quartic_sos_certificate_sound cert_bbq_frust_fm (by decide)

theorem thm_bbq_fm_umb_lower : stmt_bbq_fm_umb_lower :=
  quartic_sos_certificate_sound cert_bbq_fm_umb (by decide)

theorem thm_bbq_fm_umb_upper : stmt_bbq_fm_umb_upper :=
  umbrella3_upper_bound_sound (-16) 1 9 1 (-64) 3 1 2 3
    (by decide) (by decide) (by decide)

theorem thm_bbq_ferro_lower : stmt_bbq_ferro_lower :=
  quartic_sos_certificate_sound cert_bbq_ferro (by decide)

theorem thm_bbq_ferro_upper : stmt_bbq_ferro_upper :=
  ferro_upper_bound_sound (-12) 13 5 13 (-21) 13 (by decide)

end RingHelpers

end TriangularBBQ

-- ============================================================================
-- Pure-Kernel Axiom Audit (must show ZERO Lean.ofReduceBool / trustCompiler / sorryAx)
-- ============================================================================
#print axioms TriangularBBQ.thm_bbq_120_lower
#print axioms TriangularBBQ.thm_bbq_afm_umb_lower
#print axioms TriangularBBQ.thm_bbq_afm_umb_upper
#print axioms TriangularBBQ.thm_bbq_frust_afm_lower
#print axioms TriangularBBQ.thm_bbq_orth_lower
#print axioms TriangularBBQ.thm_bbq_orth_upper
#print axioms TriangularBBQ.thm_bbq_frust_fm_lower
#print axioms TriangularBBQ.thm_bbq_fm_umb_lower
#print axioms TriangularBBQ.thm_bbq_fm_umb_upper
#print axioms TriangularBBQ.thm_bbq_ferro_lower
#print axioms TriangularBBQ.thm_bbq_ferro_upper
