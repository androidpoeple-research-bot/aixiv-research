import DicyclicTransfer.FinSum

/-!
# Matrix Algebra (`Mat`, `IntMat`, `Mat2`) — Pure-Kernel `Init`-Only
Complex (`GInt`) matrices, integer (`Int`) matrices, permutation matrices,
and fast `2×2` integer matrices for block traces.
-/

namespace DicyclicTransfer

/-- `GInt`-valued matrix indexed by `Nat → Nat → GInt`. -/
abbrev Mat := Nat → Nat → GInt

def matMul (mid : Nat) (A B : Mat) : Mat :=
  fun i j => gSum mid (fun k => A i k * B k j)

def matAdj (A : Mat) : Mat :=
  fun i j => (A j i).conj

def matTrace (n : Nat) (A : Mat) : GInt :=
  gSum n (fun i => A i i)

def matId : Mat :=
  fun i j => if i = j then 1 else 0

/-- `matPowPos n A k` denotes `A^(k + 1)` as an `n × n` matrix. -/
def matPowPos (n : Nat) (A : Mat) : Nat → Mat
  | 0 => A
  | k + 1 => matMul n (matPowPos n A k) A

def permMat (σ : Nat → Nat) : Mat :=
  fun i j => if j = σ i then 1 else 0

theorem matMul_congr_left {mid : Nat} {A A' B : Mat}
    (h : ∀ i k, k < mid → A i k = A' i k) :
    ∀ i j, matMul mid A B i j = matMul mid A' B i j := by
  intro i j; unfold matMul; apply gSum_congr; intro k hk; rw [h i k hk]

theorem matMul_congr_right {mid : Nat} {A B B' : Mat}
    (h : ∀ k j, k < mid → B k j = B' k j) :
    ∀ i j, matMul mid A B i j = matMul mid A B' i j := by
  intro i j; unfold matMul; apply gSum_congr; intro k hk; rw [h k j hk]

theorem matMul_assoc (n1 n2 : Nat) (A B C : Mat) :
    ∀ i j, matMul n2 (matMul n1 A B) C i j = matMul n1 A (matMul n2 B C) i j := by
  intro i j
  unfold matMul
  calc gSum n2 (fun k => gSum n1 (fun r => A i r * B r k) * C k j)
      = gSum n2 (fun k => gSum n1 (fun r => (A i r * B r k) * C k j)) := by
          apply gSum_congr; intro k _; exact gSum_mul_right n1 (C k j) _
    _ = gSum n1 (fun r => gSum n2 (fun k => (A i r * B r k) * C k j)) := gSum_swap n2 n1 _
    _ = gSum n1 (fun r => gSum n2 (fun k => A i r * (B r k * C k j))) := by
          apply gSum_congr; intro r _; apply gSum_congr; intro k _; exact GInt.mul_assoc _ _ _
    _ = gSum n1 (fun r => A i r * gSum n2 (fun k => B r k * C k j)) := by
          apply gSum_congr; intro r _; exact (gSum_mul_left n2 (A i r) _).symm

theorem matTrace_mul_comm (m n : Nat) (A B : Mat) :
    matTrace m (matMul n A B) = matTrace n (matMul m B A) := by
  unfold matTrace matMul
  rw [gSum_swap]
  apply gSum_congr; intro j _
  apply gSum_congr; intro i _
  exact GInt.mul_comm _ _

theorem matTrace_conj (n : Nat) (A : Mat) :
    (matTrace n A).conj = matTrace n (matAdj A) := by
  unfold matTrace matAdj
  exact gSum_conj n (fun i => A i i)

theorem matAdj_matMul (n : Nat) (A B : Mat) :
    ∀ i j, matAdj (matMul n A B) i j = matMul n (matAdj B) (matAdj A) i j := by
  intro i j
  unfold matAdj matMul
  rw [gSum_conj]
  apply gSum_congr; intro k _
  rw [GInt.conj_mul, GInt.mul_comm]

theorem permMat_mul_left {N : Nat} {σ : Nat → Nat}
    (hbound : ∀ i, i < N → σ i < N) (A : Mat) {i : Nat} (hi : i < N) (j : Nat) :
    matMul N (permMat σ) A i j = A (σ i) j := by
  unfold matMul permMat
  have h1 : gSum N (fun k => (if k = σ i then (1 : GInt) else 0) * A k j) =
      gSum N (fun k => if k = σ i then A k j else 0) := by
    apply gSum_congr; intro k _
    by_cases hk : k = σ i
    · simp only [hk, ite_true, GInt.one_mul]
    · simp only [hk, ite_false, GInt.zero_mul]
  rw [h1]
  exact gSum_ite_eq N (σ i) (hbound i hi) (fun k => A k j)

theorem permMat_mul_right {N : Nat} {σ : Nat → Nat}
    (hbound : ∀ i, i < N → σ i < N) (hinvol : ∀ i, i < N → σ (σ i) = i)
    (A : Mat) (i : Nat) {j : Nat} (hj : j < N) :
    matMul N A (permMat σ) i j = A i (σ j) := by
  unfold matMul permMat
  have h1 : gSum N (fun k => A i k * (if j = σ k then (1 : GInt) else 0)) =
      gSum N (fun k => if k = σ j then A i k else 0) := by
    apply gSum_congr; intro k hk
    have hiff : (j = σ k) ↔ (k = σ j) := by
      constructor
      · intro h; rw [h, hinvol k hk]
      · intro h; rw [h, hinvol j hj]
    by_cases hkj : k = σ j
    · have h' := hiff.mpr hkj; rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true hkj), GInt.mul_one]
    · have h' : j ≠ σ k := fun h => hkj (hiff.mp h); rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false hkj), GInt.mul_zero]
  rw [h1]
  exact gSum_ite_eq N (σ j) (hbound j hj) (fun k => A i k)

theorem gSum_involution {N : Nat} {σ : Nat → Nat}
    (hbound : ∀ i, i < N → σ i < N) (hinvol : ∀ i, i < N → σ (σ i) = i)
    (f : Nat → GInt) :
    gSum N (fun i => f (σ i)) = gSum N f := by
  let D : Mat := fun i j => if i = j then f i else 0
  have hL : gSum N (fun i => f (σ i)) =
      matTrace N (matMul N (permMat σ) (matMul N D (permMat σ))) := by
    unfold matTrace
    apply gSum_congr; intro i hi
    rw [permMat_mul_left hbound _ hi i, permMat_mul_right hbound hinvol _ (σ i) hi]
    simp [D]
  have hR : matTrace N (matMul N (permMat σ) (matMul N D (permMat σ))) = gSum N f := by
    rw [matTrace_mul_comm]
    unfold matTrace
    apply gSum_congr; intro i hi
    rw [permMat_mul_right hbound hinvol _ i hi]
    rw [permMat_mul_right hbound hinvol _ i (hbound i hi)]
    rw [hinvol i hi]
    simp [D]
  rw [hL, hR]

theorem matPowPos_comm (N : Nat) (L : Mat) (k : Nat) :
    ∀ i j, matMul N L (matPowPos N L k) i j = matMul N (matPowPos N L k) L i j := by
  induction k with
  | zero => intro i j; rfl
  | succ k ih =>
    intro i j
    unfold matPowPos
    rw [← matMul_assoc]
    rw [matMul_congr_left (fun r s _ => ih r s)]

theorem matAdj_matPowPos_pseudo {N : Nat} {L : Mat} {σ : Nat → Nat}
    (hbound : ∀ i, i < N → σ i < N) (hinvol : ∀ i, i < N → σ (σ i) = i)
    (hL : ∀ i j, i < N → j < N → matAdj L i j = L (σ i) (σ j)) :
    ∀ k i j, i < N → j < N →
      matAdj (matPowPos N L k) i j = matPowPos N L k (σ i) (σ j) := by
  intro k
  induction k with
  | zero =>
    intro i j hi hj
    exact hL i j hi hj
  | succ k ih =>
    intro i j hi hj
    unfold matPowPos
    rw [matAdj_matMul]
    have h1 : matMul N (matAdj L) (matAdj (matPowPos N L k)) i j =
        gSum N (fun r => L (σ i) (σ r) * matPowPos N L k (σ r) (σ j)) := by
      unfold matMul
      apply gSum_congr; intro r hr
      rw [hL i r hi hr, ih r j hr hj]
    rw [h1]
    rw [gSum_involution hbound hinvol (fun r => L (σ i) r * matPowPos N L k r (σ j))]
    exact matPowPos_comm N L k (σ i) (σ j)

/-- Integer-valued matrix indexed by `Nat → Nat → Int`. -/
abbrev IntMat := Nat → Nat → Int

def iMatMul (mid : Nat) (A B : IntMat) : IntMat :=
  fun i j => intSum mid (fun k => A i k * B k j)

def iMatTrace (n : Nat) (A : IntMat) : Int :=
  intSum n (fun i => A i i)

def iMatId : IntMat :=
  fun i j => if i = j then 1 else 0

def iMatPowPos (n : Nat) (A : IntMat) : Nat → IntMat
  | 0 => A
  | k + 1 => iMatMul n (iMatPowPos n A k) A

theorem iMatMul_congr_left {mid : Nat} {A A' B : IntMat}
    (h : ∀ i k, k < mid → A i k = A' i k) :
    ∀ i j, iMatMul mid A B i j = iMatMul mid A' B i j := by
  intro i j; unfold iMatMul; apply intSum_congr; intro k hk; rw [h i k hk]

theorem iMatMul_congr_right {mid : Nat} {A B B' : IntMat}
    (h : ∀ k j, k < mid → B k j = B' k j) :
    ∀ i j, iMatMul mid A B i j = iMatMul mid A B' i j := by
  intro i j; unfold iMatMul; apply intSum_congr; intro k hk; rw [h k j hk]

theorem iMatMul_assoc (n1 n2 : Nat) (A B C : IntMat) :
    ∀ i j, iMatMul n2 (iMatMul n1 A B) C i j = iMatMul n1 A (iMatMul n2 B C) i j := by
  intro i j
  unfold iMatMul
  calc intSum n2 (fun k => intSum n1 (fun r => A i r * B r k) * C k j)
      = intSum n2 (fun k => intSum n1 (fun r => (A i r * B r k) * C k j)) := by
          apply intSum_congr; intro k _; exact intSum_mul_right n1 (C k j) _
    _ = intSum n1 (fun r => intSum n2 (fun k => (A i r * B r k) * C k j)) := intSum_swap n2 n1 _
    _ = intSum n1 (fun r => intSum n2 (fun k => A i r * (B r k * C k j))) := by
          apply intSum_congr; intro r _; apply intSum_congr; intro k _; exact Int.mul_assoc _ _ _
    _ = intSum n1 (fun r => A i r * intSum n2 (fun k => B r k * C k j)) := by
          apply intSum_congr; intro r _; exact (intSum_mul_left n2 (A i r) _).symm

theorem iMatTrace_mul_comm (m n : Nat) (A B : IntMat) :
    iMatTrace m (iMatMul n A B) = iMatTrace n (iMatMul m B A) := by
  unfold iMatTrace iMatMul
  rw [intSum_swap]
  apply intSum_congr; intro j _
  apply intSum_congr; intro i _
  exact Int.mul_comm _ _

theorem iMatTrace_congr {n : Nat} {A B : IntMat} (h : ∀ i, i < n → A i i = B i i) :
    iMatTrace n A = iMatTrace n B :=
  intSum_congr h

/-- Compact `2×2` integer matrix for exact block traces and fast kernel evaluation. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

namespace Mat2

def id : Mat2 := ⟨1, 0, 0, 1⟩

def mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def trace (M : Mat2) : Int := M.a + M.d

def pow (M : Mat2) : Nat → Mat2
  | 0 => id
  | k + 1 => mul (pow M k) M

def powPos (M : Mat2) : Nat → Mat2
  | 0 => M
  | k + 1 => mul (powPos M k) M

theorem pow_succ_eq_powPos (M : Mat2) (k : Nat) : M.pow (k + 1) = M.powPos k := by
  induction k with
  | zero =>
    cases M
    simp [pow, powPos, mul, Mat2.id]
  | succ k ih =>
    unfold pow powPos
    rw [ih]

end Mat2

end DicyclicTransfer
