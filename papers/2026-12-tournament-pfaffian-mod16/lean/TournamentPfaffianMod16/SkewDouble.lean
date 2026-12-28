import TournamentPfaffianMod16.Core

namespace TournamentPfaffianMod16

/-! ### Theorem 3: Universal Skew-Doubling Near-Regular Unimodular Family `D(A)` -/

/-- Block-matrix skew-doubling `S(D(A)) = [[A, I - A], [-I - A, A]]` of order `2*k`. -/
def skewDouble {k : Nat} (A : Mat k) : Mat (2 * k) :=
  fun i j =>
    if hi : i.val < k then
      if hj : j.val < k then
        A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        idMat k ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩ - A ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩
    else
      if hj : j.val < k then
        - idMat k ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩ - A ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩
      else
        A ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩

/-- Explicit tournament-Seidel inverse `M(A) = [[A, A - I], [A + I, A]]` of `skewDouble A`. -/
def skewDoubleInv {k : Nat} (A : Mat k) : Mat (2 * k) :=
  fun i j =>
    if hi : i.val < k then
      if hj : j.val < k then
        A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        A ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩ - idMat k ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩
    else
      if hj : j.val < k then
        A ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩ + idMat k ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩
      else
        A ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩

theorem finSum_cast {n m : Nat} (h : n = m) (f : Fin m → Int) :
    finSum m f = finSum n (fun i => f ⟨i.val, by omega⟩) := by
  subst h; rfl

theorem finSumNat_cast {n m : Nat} (h : n = m) (f : Fin m → Nat) :
    finSumNat m f = finSumNat n (fun i => f ⟨i.val, by omega⟩) := by
  subst h; rfl

theorem finSum_two_mul {k : Nat} (f : Fin (2 * k) → Int) :
    finSum (2 * k) f =
      finSum k (fun r => f ⟨r.val, by omega⟩) +
      finSum k (fun r => f ⟨r.val + k, by omega⟩) := by
  have hsplit : ∀ (m : Nat) (g : Fin (k + m) → Int),
      finSum (k + m) g =
        finSum k (fun r => g ⟨r.val, by omega⟩) +
        finSum m (fun r => g ⟨k + r.val, by omega⟩) := by
    intro m
    induction m with
    | zero =>
      intro g
      simp only [finSum, Int.add_zero]
      rfl
    | succ m ih =>
      intro g
      change finSum (k + m + 1) g = _
      simp only [finSum]
      rw [ih (fun i => g i.castSucc)]
      have h1 : finSum k (fun r => g (⟨r.val, by omega⟩ : Fin (k + m)).castSucc) =
          finSum k (fun r => g ⟨r.val, by omega⟩) := by
        apply finSum_congr; intro r; rfl
      have h3 : finSum m (fun r : Fin m => g (⟨k + r.val, by omega⟩ : Fin (k + m)).castSucc) =
          finSum m (fun r : Fin m => g ⟨k + r.castSucc.val, by omega⟩) := by
        apply finSum_congr; intro r; rfl
      rw [h1, h3]
      omega
  rw [finSum_cast (show k + k = 2 * k by omega), hsplit k]
  congr 1
  apply finSum_congr
  intro r
  have hcomm : k + r.val = r.val + k := by omega
  exact congrArg f (Fin.ext hcomm)

theorem finSumNat_two_mul {k : Nat} (f : Fin (2 * k) → Nat) :
    finSumNat (2 * k) f =
      finSumNat k (fun r => f ⟨r.val, by omega⟩) +
      finSumNat k (fun r => f ⟨r.val + k, by omega⟩) := by
  have hsplit : ∀ (m : Nat) (g : Fin (k + m) → Nat),
      finSumNat (k + m) g =
        finSumNat k (fun r => g ⟨r.val, by omega⟩) +
        finSumNat m (fun r => g ⟨k + r.val, by omega⟩) := by
    intro m
    induction m with
    | zero =>
      intro g
      simp only [finSumNat, Nat.add_zero]
      rfl
    | succ m ih =>
      intro g
      change finSumNat (k + m + 1) g = _
      simp only [finSumNat]
      rw [ih (fun i => g i.castSucc)]
      have h1 : finSumNat k (fun r => g (⟨r.val, by omega⟩ : Fin (k + m)).castSucc) =
          finSumNat k (fun r => g ⟨r.val, by omega⟩) := by
        apply finSumNat_congr; intro r; rfl
      have h3 : finSumNat m (fun r : Fin m => g (⟨k + r.val, by omega⟩ : Fin (k + m)).castSucc) =
          finSumNat m (fun r : Fin m => g ⟨k + r.castSucc.val, by omega⟩) := by
        apply finSumNat_congr; intro r; rfl
      rw [h1, h3]
      omega
  rw [finSumNat_cast (show k + k = 2 * k by omega), hsplit k]
  congr 1
  apply finSumNat_congr
  intro r
  have hcomm : k + r.val = r.val + k := by omega
  exact congrArg f (Fin.ext hcomm)

theorem idMat_mul_left {k : Nat} (A : Mat k) (i j : Fin k) :
    finSum k (fun r => idMat k i r * A r j) = A i j := by
  have h : finSum k (fun r => idMat k i r * A r j) =
      finSum k (fun r => if r = i then A i j else 0) := by
    apply finSum_congr
    intro r
    simp only [idMat]
    by_cases hr : r = i
    · subst hr; simp
    · have hne : i ≠ r := fun h => hr h.symm
      simp [hr, hne]
  rw [h, finSum_single]

theorem idMat_mul_right {k : Nat} (A : Mat k) (i j : Fin k) :
    finSum k (fun r => A i r * idMat k r j) = A i j := by
  have h : finSum k (fun r => A i r * idMat k r j) =
      finSum k (fun r => if r = j then A i j else 0) := by
    apply finSum_congr
    intro r
    simp only [idMat]
    by_cases hr : r = j
    · subst hr; simp
    · simp [hr]
  rw [h, finSum_single]

theorem idMat_mul_idMat {k : Nat} (i j : Fin k) :
    finSum k (fun r => idMat k i r * idMat k r j) = idMat k i j :=
  idMat_mul_left (idMat k) i j

/-- `skewDouble A` is a valid tournament Seidel matrix whenever `A` is. -/
theorem skewDouble_isTournament {k : Nat} {A : Mat k} (hA : IsTournament k A) :
    IsTournament (2 * k) (skewDouble A) := by
  rcases hA with ⟨hdiag, hskew, hpm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [skewDouble]
    by_cases hi : i.val < k
    · simp [hi, hdiag]
    · simp [hi, hdiag]
  · intro i j
    simp only [skewDouble]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte]
      exact hskew _ _
    · simp only [hi, hj, ↓reduceDIte]
      have hid : idMat k ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩ =
          idMat k ⟨j.val - k, by omega⟩ ⟨i.val, hi⟩ := by
        simp only [idMat]
        by_cases heq : (⟨i.val, hi⟩ : Fin k) = ⟨j.val - k, by omega⟩
        · rw [heq]
        · have hne : (⟨j.val - k, by omega⟩ : Fin k) ≠ ⟨i.val, hi⟩ := fun h => heq h.symm
          simp [heq, hne]
      have hs := hskew ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩
      omega
    · simp only [hi, hj, ↓reduceDIte]
      have hid : idMat k ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩ =
          idMat k ⟨j.val, hj⟩ ⟨i.val - k, by omega⟩ := by
        simp only [idMat]
        by_cases heq : (⟨i.val - k, by omega⟩ : Fin k) = ⟨j.val, hj⟩
        · rw [heq]
        · have hne : (⟨j.val, hj⟩ : Fin k) ≠ ⟨i.val - k, by omega⟩ := fun h => heq h.symm
          simp [heq, hne]
      have hs := hskew ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩
      omega
    · simp only [hi, hj, ↓reduceDIte]
      exact hskew _ _
  · intro i j hne
    have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
    simp only [skewDouble]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte]
      exact hpm ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hval (by simpa using congrArg Fin.val h))
    · simp only [hi, hj, ↓reduceDIte]
      by_cases heq : (⟨i.val, hi⟩ : Fin k) = ⟨j.val - k, by omega⟩
      · left
        have hd := hdiag ⟨i.val, hi⟩
        rw [← heq]
        simp [idMat, hd]
      · simp only [idMat, heq, ↓reduceIte, Int.zero_sub]
        rcases hpm ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩ heq with h1 | h1
        · right; rw [h1]
        · left; rw [h1]; rfl
    · simp only [hi, hj, ↓reduceDIte]
      by_cases heq : (⟨i.val - k, by omega⟩ : Fin k) = ⟨j.val, hj⟩
      · right
        have hd := hdiag ⟨j.val, hj⟩
        rw [heq]
        simp [idMat, hd]
      · simp only [idMat, heq, ↓reduceIte, Int.neg_zero, Int.zero_sub]
        rcases hpm ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩ heq with h1 | h1
        · right; rw [h1]
        · left; rw [h1]; rfl
    · simp only [hi, hj, ↓reduceDIte]
      exact hpm _ _ (fun h => by have := congrArg Fin.val h; simp at this; omega)

/-- `skewDoubleInv A` is itself a valid tournament Seidel matrix whenever `A` is. -/
theorem skewDoubleInv_isTournament {k : Nat} {A : Mat k} (hA : IsTournament k A) :
    IsTournament (2 * k) (skewDoubleInv A) := by
  rcases hA with ⟨hdiag, hskew, hpm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [skewDoubleInv]
    by_cases hi : i.val < k
    · simp [hi, hdiag]
    · simp [hi, hdiag]
  · intro i j
    simp only [skewDoubleInv]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte]; exact hskew _ _
    · simp only [hi, hj, ↓reduceDIte]
      have hid : idMat k ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩ =
          idMat k ⟨j.val - k, by omega⟩ ⟨i.val, hi⟩ := by
        simp only [idMat]
        by_cases heq : (⟨i.val, hi⟩ : Fin k) = ⟨j.val - k, by omega⟩
        · rw [heq]
        · have hne : (⟨j.val - k, by omega⟩ : Fin k) ≠ ⟨i.val, hi⟩ := fun h => heq h.symm
          simp [heq, hne]
      have hs := hskew ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩
      omega
    · simp only [hi, hj, ↓reduceDIte]
      have hid : idMat k ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩ =
          idMat k ⟨j.val, hj⟩ ⟨i.val - k, by omega⟩ := by
        simp only [idMat]
        by_cases heq : (⟨i.val - k, by omega⟩ : Fin k) = ⟨j.val, hj⟩
        · rw [heq]
        · have hne : (⟨j.val, hj⟩ : Fin k) ≠ ⟨i.val - k, by omega⟩ := fun h => heq h.symm
          simp [heq, hne]
      have hs := hskew ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩
      omega
    · simp only [hi, hj, ↓reduceDIte]; exact hskew _ _
  · intro i j hne
    have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
    simp only [skewDoubleInv]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte]
      exact hpm ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hval (by simpa using congrArg Fin.val h))
    · simp only [hi, hj, ↓reduceDIte]
      by_cases heq : (⟨i.val, hi⟩ : Fin k) = ⟨j.val - k, by omega⟩
      · right
        have hd := hdiag ⟨i.val, hi⟩
        rw [← heq]
        simp [idMat, hd]
      · simp only [idMat, heq, ↓reduceIte, Int.sub_zero]
        exact hpm ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩ heq
    · simp only [hi, hj, ↓reduceDIte]
      by_cases heq : (⟨i.val - k, by omega⟩ : Fin k) = ⟨j.val, hj⟩
      · left
        have hd := hdiag ⟨j.val, hj⟩
        rw [heq]
        simp [idMat, hd]
      · simp only [idMat, heq, ↓reduceIte, Int.add_zero]
        exact hpm ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩ heq
    · simp only [hi, hj, ↓reduceDIte]
      exact hpm _ _ (fun h => by have := congrArg Fin.val h; simp at this; omega)

/-- Exact integer matrix inverse: `skewDouble A * skewDoubleInv A = I_{2k}` for any `k × k` matrix `A`. -/
theorem skewDouble_mul_inv {k : Nat} (A : Mat k) :
    matMul (skewDouble A) (skewDoubleInv A) = idMat (2 * k) := by
  funext i j
  simp only [matMul]
  rw [finSum_two_mul]
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · -- Top-left block: i < k, j < k
    let i' : Fin k := ⟨i.val, hi⟩
    let j' : Fin k := ⟨j.val, hj⟩
    have h1 : finSum k (fun r => skewDouble A i ⟨r.val, by omega⟩ * skewDoubleInv A ⟨r.val, by omega⟩ j) =
        finSum k (fun r => A i' r * A r j') := by
      apply finSum_congr; intro r
      simp [skewDouble, skewDoubleInv, hi, hj, r.isLt, i', j']
    have h2 : finSum k (fun r => skewDouble A i ⟨r.val + k, by omega⟩ * skewDoubleInv A ⟨r.val + k, by omega⟩ j) =
        finSum k (fun r => (idMat k i' r - A i' r) * (A r j' + idMat k r j')) := by
      apply finSum_congr; intro r
      have hge : ¬ (r.val + k < k) := by omega
      have hsub : r.val + k - k = r.val := by omega
      simp [skewDouble, skewDoubleInv, hi, hj, hge, hsub, i', j']
    rw [h1, h2, ← finSum_add]
    have hcomb : finSum k (fun r => A i' r * A r j' + (idMat k i' r - A i' r) * (A r j' + idMat k r j')) =
        finSum k (fun r => idMat k i' r * idMat k r j') +
        finSum k (fun r => idMat k i' r * A r j') -
        finSum k (fun r => A i' r * idMat k r j') := by
      rw [← finSum_add, ← finSum_sub]
      apply finSum_congr; intro r
      have hexp : (idMat k i' r - A i' r) * (A r j' + idMat k r j') =
          idMat k i' r * A r j' + idMat k i' r * idMat k r j' -
          A i' r * A r j' - A i' r * idMat k r j' := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
      omega
    rw [hcomb, idMat_mul_idMat, idMat_mul_left, idMat_mul_right]
    have hid_eq : idMat k i' j' = idMat (2 * k) i j := by
      simp only [idMat, i', j']
      by_cases heq : i = j
      · subst heq; simp
      · have hne : (⟨i.val, hi⟩ : Fin k) ≠ ⟨j.val, hj⟩ := fun h => heq (Fin.ext (by simpa using congrArg Fin.val h))
        simp [heq, hne]
    rw [hid_eq]; omega
  · -- Top-right block: i < k, j >= k
    let i' : Fin k := ⟨i.val, hi⟩
    let j' : Fin k := ⟨j.val - k, by omega⟩
    have h1 : finSum k (fun r => skewDouble A i ⟨r.val, by omega⟩ * skewDoubleInv A ⟨r.val, by omega⟩ j) =
        finSum k (fun r => A i' r * (A r j' - idMat k r j')) := by
      apply finSum_congr; intro r
      simp [skewDouble, skewDoubleInv, hi, hj, r.isLt, i', j']
    have h2 : finSum k (fun r => skewDouble A i ⟨r.val + k, by omega⟩ * skewDoubleInv A ⟨r.val + k, by omega⟩ j) =
        finSum k (fun r => (idMat k i' r - A i' r) * A r j') := by
      apply finSum_congr; intro r
      have hge : ¬ (r.val + k < k) := by omega
      have hsub : r.val + k - k = r.val := by omega
      simp [skewDouble, skewDoubleInv, hi, hj, hge, hsub, i', j']
    rw [h1, h2, ← finSum_add]
    have hcomb : finSum k (fun r => A i' r * (A r j' - idMat k r j') + (idMat k i' r - A i' r) * A r j') =
        finSum k (fun r => idMat k i' r * A r j') -
        finSum k (fun r => A i' r * idMat k r j') := by
      rw [← finSum_sub]
      apply finSum_congr; intro r
      rw [Int.mul_sub, Int.sub_mul]; omega
    rw [hcomb, idMat_mul_left, idMat_mul_right]
    have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
    simp [idMat, hne]
  · -- Bottom-left block: i >= k, j < k
    let i' : Fin k := ⟨i.val - k, by omega⟩
    let j' : Fin k := ⟨j.val, hj⟩
    have h1 : finSum k (fun r => skewDouble A i ⟨r.val, by omega⟩ * skewDoubleInv A ⟨r.val, by omega⟩ j) =
        finSum k (fun r => (- idMat k i' r - A i' r) * A r j') := by
      apply finSum_congr; intro r
      simp [skewDouble, skewDoubleInv, hi, hj, r.isLt, i', j']
    have h2 : finSum k (fun r => skewDouble A i ⟨r.val + k, by omega⟩ * skewDoubleInv A ⟨r.val + k, by omega⟩ j) =
        finSum k (fun r => A i' r * (A r j' + idMat k r j')) := by
      apply finSum_congr; intro r
      have hge : ¬ (r.val + k < k) := by omega
      have hsub : r.val + k - k = r.val := by omega
      simp [skewDouble, skewDoubleInv, hi, hj, hge, hsub, i', j']
    rw [h1, h2, ← finSum_add]
    have hcomb : finSum k (fun r => (- idMat k i' r - A i' r) * A r j' + A i' r * (A r j' + idMat k r j')) =
        finSum k (fun r => A i' r * idMat k r j') -
        finSum k (fun r => idMat k i' r * A r j') := by
      rw [← finSum_sub]
      apply finSum_congr; intro r
      rw [Int.sub_mul, Int.neg_mul, Int.mul_add]; omega
    rw [hcomb, idMat_mul_right, idMat_mul_left]
    have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
    simp [idMat, hne]
  · -- Bottom-right block: i >= k, j >= k
    let i' : Fin k := ⟨i.val - k, by omega⟩
    let j' : Fin k := ⟨j.val - k, by omega⟩
    have h1 : finSum k (fun r => skewDouble A i ⟨r.val, by omega⟩ * skewDoubleInv A ⟨r.val, by omega⟩ j) =
        finSum k (fun r => (- idMat k i' r - A i' r) * (A r j' - idMat k r j')) := by
      apply finSum_congr; intro r
      simp [skewDouble, skewDoubleInv, hi, hj, r.isLt, i', j']
    have h2 : finSum k (fun r => skewDouble A i ⟨r.val + k, by omega⟩ * skewDoubleInv A ⟨r.val + k, by omega⟩ j) =
        finSum k (fun r => A i' r * A r j') := by
      apply finSum_congr; intro r
      have hge : ¬ (r.val + k < k) := by omega
      have hsub : r.val + k - k = r.val := by omega
      simp [skewDouble, skewDoubleInv, hi, hj, hge, hsub, i', j']
    rw [h1, h2, ← finSum_add]
    have hcomb : finSum k (fun r => (- idMat k i' r - A i' r) * (A r j' - idMat k r j') + A i' r * A r j') =
        finSum k (fun r => idMat k i' r * idMat k r j') +
        finSum k (fun r => A i' r * idMat k r j') -
        finSum k (fun r => idMat k i' r * A r j') := by
      rw [← finSum_add, ← finSum_sub]
      apply finSum_congr; intro r
      have hexp : (- idMat k i' r - A i' r) * (A r j' - idMat k r j') =
          - (idMat k i' r * A r j') + idMat k i' r * idMat k r j' -
          A i' r * A r j' + A i' r * idMat k r j' := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.neg_mul, Int.neg_mul]; omega
      omega
    rw [hcomb, idMat_mul_idMat, idMat_mul_right, idMat_mul_left]
    have hid_eq : idMat k i' j' = idMat (2 * k) i j := by
      simp only [idMat, i', j']
      by_cases heq : i = j
      · subst heq; simp
      · have hne : (⟨i.val - k, by omega⟩ : Fin k) ≠ ⟨j.val - k, by omega⟩ := by
          intro h; apply heq; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
        simp [heq, hne]
    rw [hid_eq]; omega

/-- Exact out-degree profile of `skewDouble A`: every top vertex has out-degree `k`,
    and every bottom vertex has out-degree `k - 1` (for `k ≥ 1`). -/
theorem skewDouble_outDeg {k : Nat} {A : Mat k} (hA : IsTournament k A) (i : Fin (2 * k)) :
    outDeg (2 * k) (skewDouble A) i = if i.val < k then k else k - 1 := by
  rcases hA with ⟨hdiag, _, hpm⟩
  simp only [outDeg]
  rw [finSumNat_two_mul]
  by_cases hi : i.val < k
  · simp only [hi, ↓reduceIte]
    let i' : Fin k := ⟨i.val, hi⟩
    have hsum : finSumNat k (fun r => if skewDouble A i ⟨r.val, by omega⟩ = 1 then 1 else 0) +
        finSumNat k (fun r => if skewDouble A i ⟨r.val + k, by omega⟩ = 1 then 1 else 0) =
        finSumNat k (fun _ => 1) := by
      rw [← finSumNat_add]
      apply finSumNat_congr
      intro r
      have hge : ¬ (r.val + k < k) := by omega
      have hsub : r.val + k - k = r.val := by omega
      simp only [skewDouble, hi, r.isLt, hge, hsub, ↓reduceDIte]
      by_cases heq : i' = r
      · have hd := hdiag r
        rw [show (⟨i.val, hi⟩ : Fin k) = r from heq]
        simp [idMat, hd]
      · have hne : (⟨i.val, hi⟩ : Fin k) ≠ r := heq
        simp only [idMat, hne, ↓reduceIte, Int.zero_sub]
        rcases hpm ⟨i.val, hi⟩ r hne with h1 | h1 <;> simp [h1]
    rw [hsum, finSumNat_const]
    omega
  · simp only [hi, ↓reduceIte]
    let i' : Fin k := ⟨i.val - k, by omega⟩
    have hsum : finSumNat k (fun r => if skewDouble A i ⟨r.val, by omega⟩ = 1 then 1 else 0) +
        finSumNat k (fun r => if skewDouble A i ⟨r.val + k, by omega⟩ = 1 then 1 else 0) =
        finSumNat k (fun r => if r = i' then 0 else 1) := by
      rw [← finSumNat_add]
      apply finSumNat_congr
      intro r
      have hge : ¬ (r.val + k < k) := by omega
      have hsub : r.val + k - k = r.val := by omega
      simp only [skewDouble, hi, r.isLt, hge, hsub, ↓reduceDIte]
      by_cases heq : r = i'
      · subst heq
        have hd := hdiag i'
        simp [i', idMat, hd]
      · have hne : (⟨i.val - k, by omega⟩ : Fin k) ≠ r := fun h => heq h.symm
        simp only [idMat, hne, ↓reduceIte, Int.neg_zero, Int.zero_sub, heq]
        rcases hpm ⟨i.val - k, by omega⟩ r hne with h1 | h1 <;> simp [h1]
    rw [hsum]
    have hadd : finSumNat k (fun r => if r = i' then 0 else 1) +
        finSumNat k (fun r => if r = i' then 1 else 0) = k := by
      rw [← finSumNat_add]
      have hc : finSumNat k (fun r => (if r = i' then 0 else 1) + (if r = i' then 1 else 0)) =
          finSumNat k (fun _ => 1) := by
        apply finSumNat_congr; intro r; split <;> rfl
      rw [hc, finSumNat_const]; omega
    have hsingle : finSumNat k (fun r => if r = i' then 1 else 0) = 1 := by
      have hgen : ∀ (m : Nat) (p : Fin m), finSumNat m (fun r => if r = p then 1 else 0) = 1 := by
        intro m
        induction m with
        | zero => intro p; exact Fin.elim0 p
        | succ m ih =>
          intro p
          simp only [finSumNat]
          by_cases hp : p.val = m
          · have hp_eq : p = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hp
            subst hp_eq
            have h0 : finSumNat m (fun r : Fin m => if r.castSucc = ⟨m, Nat.lt_succ_self m⟩ then 1 else 0) = 0 := by
              rw [finSumNat_congr (g := fun _ => 0)]
              · exact finSumNat_zero
              · intro r
                have hne : r.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := by
                  intro h; have := congrArg Fin.val h; simp at this; omega
                simp [hne]
            simp [h0]
          · have hlt : p.val < m := by omega
            have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ p := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have hcongr : finSumNat m (fun r : Fin m => if r.castSucc = p then 1 else 0) =
                finSumNat m (fun r : Fin m => if r = ⟨p.val, hlt⟩ then 1 else 0) := by
              apply finSumNat_congr; intro r
              by_cases hr : r.val = p.val
              · have h2 : r = ⟨p.val, hlt⟩ := Fin.ext hr
                simp [h2]
              · have h1 : r.castSucc ≠ p := fun h => hr (congrArg Fin.val h)
                have h2 : r ≠ ⟨p.val, hlt⟩ := fun h => hr (congrArg Fin.val h)
                simp [h1, h2]
            rw [hcongr, ih ⟨p.val, hlt⟩]
            simp [hne]
      exact hgen k i'
    omega

/-- Every `skewDouble A` is near-regular. -/
theorem skewDouble_nearRegular {k : Nat} {A : Mat k} (hA : IsTournament k A) :
    IsNearRegular k (skewDouble A) := by
  intro i
  rw [skewDouble_outDeg hA i]
  by_cases hi : i.val < k
  · right; simp [hi]
  · left; simp [hi]

end TournamentPfaffianMod16
