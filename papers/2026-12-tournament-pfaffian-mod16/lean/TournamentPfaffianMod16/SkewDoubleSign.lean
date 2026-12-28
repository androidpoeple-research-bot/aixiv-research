import TournamentPfaffianMod16.Core
import TournamentPfaffianMod16.SkewDouble
import TournamentPfaffianMod16.Invariance
import TournamentPfaffianMod16.Mod16

namespace TournamentPfaffianMod16

/-! ### Theorem 3 (Sign & `c_4` Parity): Universal Skew-Doubling Pfaffian Sign Invariance -/

theorem idMat_symm {k : Nat} (a b : Fin k) : idMat k a b = idMat k b a := by
  unfold idMat
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp [h, h']

theorem idMat_eq_zero {k : Nat} {a b : Fin k} (h : a.val ≠ b.val) : idMat k a b = 0 := by
  unfold idMat
  have hne : a ≠ b := fun e => h (congrArg Fin.val e)
  simp [hne]

theorem idMat_eq_one {k : Nat} {a b : Fin k} (h : a.val = b.val) : idMat k a b = 1 := by
  unfold idMat
  have heq : a = b := Fin.ext h
  simp [heq]

/-- Block matrix `[[A, I_k], [-I_k, 0]]` of order `2*k`. -/
def blockAI {k : Nat} (A : Mat k) : Mat (2 * k) :=
  fun i j =>
    if hi : i.val < k then
      if hj : j.val < k then
        A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        idMat k ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩
    else
      if hj : j.val < k then
        - idMat k ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩
      else
        0

theorem blockAI_isSkew {k : Nat} {A : Mat k} (hA : IsSkew k A) :
    IsSkew (2 * k) (blockAI A) := by
  constructor
  · intro i
    unfold blockAI
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceDIte]; exact hA.1 _
    · simp only [hi, ↓reduceDIte]
  · intro i j
    unfold blockAI
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte]; exact hA.2 _ _
    · simp only [hi, hj, ↓reduceDIte]
      rw [idMat_symm ⟨j.val - k, by omega⟩ ⟨i.val, hi⟩]; omega
    · simp only [hi, hj, ↓reduceDIte]
      rw [idMat_symm ⟨j.val, hj⟩ ⟨i.val - k, by omega⟩]
    · simp only [hi, hj, ↓reduceDIte]; rfl

/-- Closed-form intermediate matrix after `t` symmetric congruence steps
    `addRowCol _ (k + u) u` for `u = 0, ..., t - 1`. -/
def stepMatFormula {k : Nat} (A : Mat k) (t : Nat) : Mat (2 * k) :=
  fun i j =>
    if hi : i.val < k then
      if hj : j.val < k then
        A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else if j.val - k < t then
        idMat k ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩
      else
        idMat k ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩ - A ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩
    else
      if hj : j.val < k then
        if i.val - k < t then
          - idMat k ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩
        else
          - idMat k ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩ - A ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩
      else if i.val - k < t ∨ j.val - k < t then
        0
      else
        A ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩

theorem stepMatFormula_zero {k : Nat} (A : Mat k) :
    stepMatFormula A 0 = skewDouble A := by
  funext i j
  unfold stepMatFormula skewDouble
  by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> simp [hi, hj]

theorem stepMatFormula_full {k : Nat} (A : Mat k) :
    stepMatFormula A k = blockAI A := by
  funext i j
  unfold stepMatFormula blockAI
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · simp only [hi, hj, ↓reduceDIte]
  · have hlt : j.val - k < k := by omega
    simp only [hi, hj, hlt, ↓reduceDIte, ↓reduceIte]
  · have hlt : i.val - k < k := by omega
    simp only [hi, hj, hlt, ↓reduceDIte, ↓reduceIte]
  · have hlt : i.val - k < k ∨ j.val - k < k := Or.inl (by omega)
    simp only [hi, hj, hlt, ↓reduceDIte, ↓reduceIte]

theorem stepMatFormula_isSkew {k : Nat} {A : Mat k} (hA : IsSkew k A) (t : Nat) :
    IsSkew (2 * k) (stepMatFormula A t) := by
  constructor
  · intro i
    unfold stepMatFormula
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceDIte]; exact hA.1 _
    · simp only [hi, ↓reduceDIte]
      by_cases ht : i.val - k < t ∨ i.val - k < t
      · simp only [ht, ↓reduceIte]
      · simp only [ht, ↓reduceIte]; exact hA.1 _
  · intro i j
    unfold stepMatFormula
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte]; exact hA.2 _ _
    · simp only [hi, hj, ↓reduceDIte]
      by_cases ht : j.val - k < t
      · simp only [ht, ↓reduceIte]
        rw [idMat_symm ⟨j.val - k, by omega⟩ ⟨i.val, hi⟩]; omega
      · simp only [ht, ↓reduceIte]
        have hskew := hA.2 ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩
        rw [idMat_symm ⟨j.val - k, by omega⟩ ⟨i.val, hi⟩]; omega
    · simp only [hi, hj, ↓reduceDIte]
      by_cases ht : i.val - k < t
      · simp only [ht, ↓reduceIte]
        rw [idMat_symm ⟨j.val, hj⟩ ⟨i.val - k, by omega⟩]
      · simp only [ht, ↓reduceIte]
        have hskew := hA.2 ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩
        rw [idMat_symm ⟨j.val, hj⟩ ⟨i.val - k, by omega⟩]; omega
    · simp only [hi, hj, ↓reduceDIte]
      by_cases ht : i.val - k < t ∨ j.val - k < t
      · have ht' : j.val - k < t ∨ i.val - k < t := ht.elim Or.inr Or.inl
        simp only [ht, ht', ↓reduceIte]; rfl
      · have ht' : ¬ (j.val - k < t ∨ i.val - k < t) := fun h => ht (h.elim Or.inr Or.inl)
        simp only [ht, ht', ↓reduceIte]; exact hA.2 _ _

theorem stepMatFormula_succ {k : Nat} {A : Mat k} (hA : IsSkew k A) (t : Nat) (ht : t < k) :
    addRowCol (stepMatFormula A t) ⟨k + t, by omega⟩ ⟨t, by omega⟩ = stepMatFormula A (t + 1) := by
  funext i j
  unfold addRowCol stepMatFormula
  have hkt_not_lt : ¬ (k + t < k) := by omega
  have hkt_sub : k + t - k = t := by omega
  have hkt_fin : (⟨k + t - k, by omega⟩ : Fin k) = ⟨t, ht⟩ := Fin.ext hkt_sub
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · have hir : ¬ i = ⟨k + t, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hjr : ¬ j = ⟨k + t, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp only [hir, hjr, hi, hj, ↓reduceIte, ↓reduceDIte, and_false, false_and, and_true, true_and, Int.add_zero, Int.zero_add]
  · have hir : ¬ i = ⟨k + t, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    by_cases hjr : j = ⟨k + t, by omega⟩
    · rw [hjr]
      have hnot_t : ¬ (t < t) := by omega
      have hlt_s : t < t + 1 := by omega
      simp only [hir, hi, hkt_not_lt, hkt_sub, ht, hnot_t, hlt_s, ↓reduceIte, ↓reduceDIte, and_false, false_and, and_true, true_and, Int.add_zero, Int.zero_add]; omega
    · have hj_ne : j.val - k ≠ t := fun h => hjr (Fin.ext (by dsimp; omega))
      have hiff : (j.val - k < t) ↔ (j.val - k < t + 1) := by omega
      simp only [hir, hjr, hi, hj, ↓reduceIte, ↓reduceDIte, and_false, false_and, and_true, true_and, Int.add_zero, Int.zero_add]
      by_cases hlt : j.val - k < t
      · have hlt' : j.val - k < t + 1 := hiff.mp hlt
        simp only [hlt, hlt', ↓reduceIte]
      · have hlt' : ¬ (j.val - k < t + 1) := fun e => hlt (hiff.mpr e)
        simp only [hlt, hlt', ↓reduceIte]
  · have hjr : ¬ j = ⟨k + t, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    by_cases hir : i = ⟨k + t, by omega⟩
    · rw [hir]
      have hnot_t : ¬ (t < t) := by omega
      have hlt_s : t < t + 1 := by omega
      simp only [hjr, hj, hkt_not_lt, hkt_sub, ht, hnot_t, hlt_s, ↓reduceIte, ↓reduceDIte, and_false, false_and, and_true, true_and, Int.add_zero, Int.zero_add]; omega
    · have hi_ne : i.val - k ≠ t := fun h => hir (Fin.ext (by dsimp; omega))
      have hiff : (i.val - k < t) ↔ (i.val - k < t + 1) := by omega
      simp only [hir, hjr, hi, hj, ↓reduceIte, ↓reduceDIte, and_false, false_and, and_true, true_and, Int.add_zero, Int.zero_add]
      by_cases hlt : i.val - k < t
      · have hlt' : i.val - k < t + 1 := hiff.mp hlt
        simp only [hlt, hlt', ↓reduceIte]
      · have hlt' : ¬ (i.val - k < t + 1) := fun e => hlt (hiff.mpr e)
        simp only [hlt, hlt', ↓reduceIte]
  · by_cases hir : i = ⟨k + t, by omega⟩ <;> by_cases hjr : j = ⟨k + t, by omega⟩
    · rw [hir, hjr]
      have hnot : ¬ (t < t ∨ t < t) := by omega
      have hnot_t : ¬ (t < t) := by omega
      have hlt_s : t < t + 1 ∨ t < t + 1 := Or.inl (by omega)
      simp only [hkt_not_lt, hkt_sub, ht, hnot, hnot_t, hlt_s, and_self, ↓reduceIte, ↓reduceDIte]
      rw [hA.1 ⟨t, ht⟩]; omega
    · rw [hir]
      have hj_ne : j.val - k ≠ t := fun h => hjr (Fin.ext (by dsimp; omega))
      have hlt_s : t < t + 1 ∨ j.val - k < t + 1 := Or.inl (by omega)
      have hid0 : idMat k ⟨t, ht⟩ ⟨j.val - k, by omega⟩ = 0 := idMat_eq_zero (by dsimp; omega)
      simp only [hjr, hj, hkt_not_lt, hkt_sub, ht, hlt_s, ↓reduceIte, ↓reduceDIte, Int.add_zero]
      by_cases hlt_j : j.val - k < t
      · simp [hjr, hlt_j, hid0]
      · simp [hjr, hlt_j, hid0]; omega
    · rw [hjr]
      have hi_ne : i.val - k ≠ t := fun h => hir (Fin.ext (by dsimp; omega))
      have hlt_s : i.val - k < t + 1 ∨ t < t + 1 := Or.inr (by omega)
      have hid0 : idMat k ⟨i.val - k, by omega⟩ ⟨t, ht⟩ = 0 := idMat_eq_zero (by dsimp; omega)
      simp only [hir, hi, hkt_not_lt, hkt_sub, ht, hlt_s, ↓reduceIte, ↓reduceDIte, Int.add_zero]
      by_cases hlt_i : i.val - k < t
      · simp [hir, hlt_i, hid0]
      · simp [hir, hlt_i, hid0]; omega
    · have hi_ne : i.val - k ≠ t := fun h => hir (Fin.ext (by dsimp; omega))
      have hj_ne : j.val - k ≠ t := fun h => hjr (Fin.ext (by dsimp; omega))
      have hiff : (i.val - k < t ∨ j.val - k < t) ↔ (i.val - k < t + 1 ∨ j.val - k < t + 1) := by omega
      simp only [hir, hjr, hi, hj, ↓reduceIte, ↓reduceDIte, and_false, false_and, and_true, true_and, Int.add_zero, Int.zero_add]
      by_cases hor : i.val - k < t ∨ j.val - k < t
      · have hor' : i.val - k < t + 1 ∨ j.val - k < t + 1 := hiff.mp hor
        simp only [hor, hor', ↓reduceIte]
      · have hor' : ¬ (i.val - k < t + 1 ∨ j.val - k < t + 1) := fun e => hor (hiff.mpr e)
        simp only [hor, hor', ↓reduceIte]

/-- Congruence invariance: `Pf(skewDouble A) = Pf(blockAI A)`. -/
theorem pf_skewDouble_eq_blockAI {k : Nat} {A : Mat k} (hA : IsSkew k A) :
    pf k (skewDouble A) = pf k (blockAI A) := by
  have hstep : ∀ t : Nat, t ≤ k → pf k (stepMatFormula A t) = pf k (skewDouble A) := by
    intro t
    induction t with
    | zero => intro _; rw [stepMatFormula_zero]
    | succ t ih =>
      intro htk
      have ht : t < k := by omega
      have hne : (⟨k + t, by omega⟩ : Fin (2 * k)) ≠ ⟨t, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [← stepMatFormula_succ hA t ht]
      rw [pf_addRowCol (stepMatFormula_isSkew hA t) hne]
      exact ih (by omega)
  rw [← stepMatFormula_full A]
  exact (hstep k (Nat.le_refl k)).symm

/-- Delete row 0 and column 0 from a `k + 1` matrix. -/
def delFirst {k : Nat} (A : Mat (k + 1)) : Mat k :=
  fun i j => A i.succ j.succ

theorem delFirst_isSkew {k : Nat} {A : Mat (k + 1)} (hA : IsSkew (k + 1) A) :
    IsSkew k (delFirst A) :=
  ⟨fun _ => hA.1 _, fun _ _ => hA.2 _ _⟩

/-- Exact evaluation: `Pf([[A, I_k], [-I_k, 0]]) = (-1)^{k(k-1)/2}` for any skew-symmetric `A`. -/
theorem pf_blockAI : ∀ (k : Nat) (A : Mat k), IsSkew k A →
    pf k (blockAI A) = signPow (k * (k - 1) / 2) := by
  intro k
  induction k with
  | zero =>
    intro A _
    simp [pf, signPow]
  | succ m ih =>
    intro A hA
    rw [pf]
    have hsingle : ∀ (j : Fin (2 * m + 1)),
        signPow j.val * blockAI A ⟨0, by omega⟩ j.succ * pf m (subMat (blockAI A) j) =
        if j = ⟨m, by omega⟩ then signPow m * signPow (m * (m - 1) / 2) else 0 := by
      intro j
      by_cases hjm : j.val = m
      · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext hjm
        rw [hj_eq]
        let jm : Fin (2 * m + 1) := ⟨m, by omega⟩
        have htop : blockAI A ⟨0, by omega⟩ jm.succ = 1 := by
          unfold blockAI
          have h0lt : 0 < m + 1 := by omega
          have hms : ¬ (jm.succ.val < m + 1) := by simp only [Fin.val_succ, jm]; omega
          simp only [h0lt, hms, ↓reduceDIte]
          exact idMat_eq_one (by simp only [Fin.val_succ, jm]; omega)
        have hsub_eq : subMat (blockAI A) jm = blockAI (delFirst A) := by
          funext r c
          unfold subMat blockAI delFirst
          have hskip : ∀ x : Fin (2 * m), (skipIdx jm x).succ.val =
              if x.val < m then x.val + 1 else x.val + 2 := by
            intro x; rw [Fin.val_succ, skipIdx_val]; dsimp only [jm]; split <;> rfl
          have hr := hskip r
          have hc := hskip c
          by_cases hrm : r.val < m <;> by_cases hcm : c.val < m
          · have hrv : (skipIdx jm r).succ.val = r.val + 1 := by simp only [hr, hrm, ↓reduceIte]
            have hcv : (skipIdx jm c).succ.val = c.val + 1 := by simp only [hc, hcm, ↓reduceIte]
            have hr1 : (skipIdx jm r).succ.val < m + 1 := by omega
            have hc1 : (skipIdx jm c).succ.val < m + 1 := by omega
            simp only [hrm, hcm, hr1, hc1, ↓reduceDIte]
            congr 1; · (apply Fin.ext; dsimp only; rw [hrv, Fin.val_succ])
            · (apply Fin.ext; dsimp only; rw [hcv, Fin.val_succ])
          · have hrv : (skipIdx jm r).succ.val = r.val + 1 := by simp only [hr, hrm, ↓reduceIte]
            have hcv : (skipIdx jm c).succ.val = c.val + 2 := by simp only [hc, hcm, ↓reduceIte]
            have hr1 : (skipIdx jm r).succ.val < m + 1 := by omega
            have hc1 : ¬ ((skipIdx jm c).succ.val < m + 1) := by omega
            simp only [hrm, hcm, hr1, hc1, ↓reduceDIte]
            by_cases he : r.val = c.val - m
            · rw [idMat_eq_one (by dsimp only; omega), idMat_eq_one (by dsimp only; omega)]
            · rw [idMat_eq_zero (by dsimp only; omega), idMat_eq_zero (by dsimp only; omega)]
          · have hrv : (skipIdx jm r).succ.val = r.val + 2 := by simp only [hr, hrm, ↓reduceIte]
            have hcv : (skipIdx jm c).succ.val = c.val + 1 := by simp only [hc, hcm, ↓reduceIte]
            have hr1 : ¬ ((skipIdx jm r).succ.val < m + 1) := by omega
            have hc1 : (skipIdx jm c).succ.val < m + 1 := by omega
            simp only [hrm, hcm, hr1, hc1, ↓reduceDIte]
            by_cases he : r.val - m = c.val
            · rw [idMat_eq_one (by dsimp only; omega), idMat_eq_one (by dsimp only; omega)]
            · rw [idMat_eq_zero (by dsimp only; omega), idMat_eq_zero (by dsimp only; omega)]
          · have hrv : (skipIdx jm r).succ.val = r.val + 2 := by simp only [hr, hrm, ↓reduceIte]
            have hcv : (skipIdx jm c).succ.val = c.val + 2 := by simp only [hc, hcm, ↓reduceIte]
            have hr1 : ¬ ((skipIdx jm r).succ.val < m + 1) := by omega
            have hc1 : ¬ ((skipIdx jm c).succ.val < m + 1) := by omega
            simp only [hrm, hcm, hr1, hc1, ↓reduceDIte]
        change signPow m * blockAI A ⟨0, by omega⟩ jm.succ * pf m (subMat (blockAI A) jm) = _
        simp only [↓reduceIte, htop, hsub_eq, Int.mul_one]
        rw [ih (delFirst A) (delFirst_isSkew hA)]
      · have hjne : j ≠ ⟨m, by omega⟩ := fun h => hjm (congrArg Fin.val h)
        simp only [hjne, ↓reduceIte]
        by_cases hlt : j.val < m
        · have hmpos : 0 < m := by omega
          let r0 : Fin (2 * m) := ⟨m - 1, by omega⟩
          have hz : ∀ c : Fin (2 * m), subMat (blockAI A) j r0 c = 0 := by
            intro c
            unfold subMat blockAI
            have hr0_val : (skipIdx j r0).succ.val = m + 1 := by
              rw [Fin.val_succ, skipIdx_val]
              have : ¬ (r0.val < j.val) := by dsimp [r0]; omega
              simp only [this, ↓reduceIte]; dsimp [r0]; omega
            have hnot_r : ¬ ((skipIdx j r0).succ.val < m + 1) := by omega
            simp only [hnot_r, ↓reduceDIte]
            by_cases hc : (skipIdx j c).succ.val < m + 1
            · simp only [hc, ↓reduceDIte]
              have hne0 : (skipIdx j r0).succ.val - (m + 1) ≠ (skipIdx j c).succ.val := by
                have hcpos : 1 ≤ (skipIdx j c).succ.val := by rw [Fin.val_succ]; omega
                omega
              rw [idMat_eq_zero (by dsimp; exact hne0)]; omega
            · simp only [hc, ↓reduceDIte]
          have hpf0 := pf_zero_row (subMat_isSkew (blockAI_isSkew hA) j) r0 hz
          rw [hpf0, Int.mul_zero]
        · have htop0 : blockAI A ⟨0, by omega⟩ j.succ = 0 := by
            unfold blockAI
            have h0lt : 0 < m + 1 := by omega
            have hnot_j : ¬ (j.succ.val < m + 1) := by rw [Fin.val_succ]; omega
            simp only [h0lt, hnot_j, ↓reduceDIte]
            exact idMat_eq_zero (by dsimp only; rw [Fin.val_succ]; omega)
          rw [htop0, Int.mul_zero, Int.zero_mul]
    rw [finSum_congr hsingle]
    have hsum_single : ∀ {n : Nat} (t : Fin n) (c : Int),
        finSum n (fun j => if j = t then c else 0) = c := by
      intro n t c
      induction n with
      | zero => exact Fin.elim0 t
      | succ n' ihn =>
        simp only [finSum]
        by_cases ht : t.val = n'
        · have hteq : t = ⟨n', Nat.lt_succ_self n'⟩ := Fin.ext ht
          subst hteq
          have hz : finSum n' (fun j => if j.castSucc = ⟨n', Nat.lt_succ_self n'⟩ then c else 0) = 0 := by
            apply finSum_eq_zero; intro j
            have hne : j.castSucc ≠ ⟨n', Nat.lt_succ_self n'⟩ := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            simp [hne]
          rw [hz, Int.zero_add]; simp
        · have hne : (⟨n', Nat.lt_succ_self n'⟩ : Fin (n' + 1)) ≠ t := fun h => ht (congrArg Fin.val h).symm
          simp only [hne, ↓reduceIte, Int.add_zero]
          let t' : Fin n' := ⟨t.val, by omega⟩
          have hcong : finSum n' (fun j => if j.castSucc = t then c else 0) =
              finSum n' (fun j => if j = t' then c else 0) := by
            apply finSum_congr; intro j
            by_cases h : j = t'
            · have h' : j.castSucc = t := Fin.ext (by rw [Fin.val_castSucc]; exact congrArg Fin.val h)
              simp only [h', ↓reduceIte]; simp only [h, ↓reduceIte]
            · have h' : j.castSucc ≠ t := fun e => h (Fin.ext (by have := congrArg Fin.val e; simpa using this))
              simp only [h', ↓reduceIte]; simp only [h, ↓reduceIte]
          rw [hcong]
          exact ihn t'
    rw [hsum_single ⟨m, by omega⟩ (signPow m * signPow (m * (m - 1) / 2))]
    rw [← signPow_add]
    congr 1
    cases m with
    | zero => rfl
    | succ m' =>
      have h1 : (m' + 1) * (m' + 1 - 1) = (m' + 1) * m' := by simp
      have h2 : (m' + 1 + 1) * (m' + 1 + 1 - 1) = (m' + 2) * (m' + 1) := by simp
      rw [h1, h2]
      have h3 : (m' + 2) * (m' + 1) = (m' + 1) * m' + 2 * (m' + 1) := by
        rw [Nat.add_mul, Nat.mul_comm (m' + 1) m', Nat.mul_comm 2 (m' + 1)]
      rw [h3, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
      omega

/-- Exact Pfaffian of the skew-doubling tournament `D(A)`: `Pf(S(D(A))) = (-1)^{k(k-1)/2}`. -/
theorem skewDouble_pf {k : Nat} {A : Mat k} (hA : IsTournament k A) :
    pf k (skewDouble A) = signPow (k * (k - 1) / 2) := by
  rw [pf_skewDouble_eq_blockAI (isTournament_isSkew hA)]
  exact pf_blockAI k A (isTournament_isSkew hA)

/-- Exact inversion count of `skewDouble A`:
    `inv(D(A)) = 2 * inv(A) + k * (k - 1) / 2`. -/
theorem skewDouble_invCount {k : Nat} {A : Mat k} (hA : IsTournament k A) :
    invCount (2 * k) (skewDouble A) = 2 * invCount k A + k * (k - 1) / 2 := by
  unfold invCount
  rw [finSumNat_two_mul]
  have h1 : finSumNat k (fun r => finSumNat (2 * k) (fun j =>
      if r.val < j.val ∧ skewDouble A ⟨r.val, by omega⟩ j = -1 then 1 else 0)) =
      finSumNat k (fun r => finSumNat k (fun v => if r.val < v.val ∧ A r v = -1 then 1 else 0)) +
      finSumNat k (fun r => finSumNat k (fun v =>
        if r.val ≠ v.val ∧ A r v = 1 then 1 else 0)) := by
    rw [← finSumNat_add]
    apply finSumNat_congr; intro r
    rw [finSumNat_two_mul]
    congr 1
    · apply finSumNat_congr; intro v
      unfold skewDouble
      have hr : r.val < k := r.isLt
      have hv : v.val < k := v.isLt
      simp only [hr, hv, ↓reduceDIte]
    · apply finSumNat_congr; intro v
      unfold skewDouble
      have hr : r.val < k := r.isLt
      have hv : v.val < k := v.isLt
      have hvk : ¬ (v.val + k < k) := by omega
      have hlt : r.val < v.val + k := by omega
      have hsub : v.val + k - k = v.val := by omega
      simp only [hr, hvk, hlt, true_and, ↓reduceDIte]
      have hveq : (⟨v.val + k - k, by omega⟩ : Fin k) = v := Fin.ext hsub
      rw [hveq]
      by_cases hrv : r.val = v.val
      · have hreq : r = v := Fin.ext hrv
        subst hreq
        rw [idMat_eq_one rfl, hA.1 r]
        simp
      · rw [idMat_eq_zero hrv]
        have hpm := hA.2.2 r v (fun h => hrv (congrArg Fin.val h))
        rcases hpm with h1 | h1 <;> simp [h1, hrv]
  have h2 : finSumNat k (fun r => finSumNat (2 * k) (fun j =>
      if r.val + k < j.val ∧ skewDouble A ⟨r.val + k, by omega⟩ j = -1 then 1 else 0)) =
      finSumNat k (fun r => finSumNat k (fun v => if r.val < v.val ∧ A r v = -1 then 1 else 0)) := by
    apply finSumNat_congr; intro r
    rw [finSumNat_two_mul]
    have hzero : finSumNat k (fun v =>
        if r.val + k < v.val ∧ skewDouble A ⟨r.val + k, by omega⟩ ⟨v.val, by omega⟩ = -1 then 1 else 0) = 0 := by
      apply finSumNat_eq_zero; intro v
      have hnot : ¬ (r.val + k < v.val) := by omega
      simp [hnot]
    rw [hzero, Nat.zero_add]
    apply finSumNat_congr; intro v
    unfold skewDouble
    have hr : r.val < k := r.isLt
    have hv : v.val < k := v.isLt
    have hrk : ¬ (r.val + k < k) := by omega
    have hvk : ¬ (v.val + k < k) := by omega
    have hlt_iff : r.val + k < v.val + k ↔ r.val < v.val := by omega
    have hreq : (⟨r.val + k - k, by omega⟩ : Fin k) = r := Fin.ext (by dsimp; omega)
    have hveq : (⟨v.val + k - k, by omega⟩ : Fin k) = v := Fin.ext (by dsimp; omega)
    simp only [hrk, hvk, ↓reduceDIte, hreq, hveq, hlt_iff]
  rw [h1, h2]
  have htr : finSumNat k (fun r => finSumNat k (fun v =>
      if r.val ≠ v.val ∧ A r v = 1 then 1 else 0)) = k * (k - 1) / 2 := by
    have hswap : finSumNat k (fun r => finSumNat k (fun v =>
        if r.val ≠ v.val ∧ A r v = 1 then 1 else 0)) =
        finSumNat k (fun r => finSumNat k (fun v =>
          if r.val ≠ v.val ∧ A v r = 1 then 1 else 0)) := by
      rw [finSumNat_swap]
      apply finSumNat_congr; intro r
      apply finSumNat_congr; intro v
      have hiff : r.val ≠ v.val ↔ v.val ≠ r.val := ne_comm
      simp only [hiff]
    have hdouble : 2 * finSumNat k (fun r => finSumNat k (fun v =>
        if r.val ≠ v.val ∧ A r v = 1 then 1 else 0)) = k * (k - 1) := by
      have hsum : finSumNat k (fun r => finSumNat k (fun v =>
          if r.val ≠ v.val ∧ A r v = 1 then 1 else 0)) +
          finSumNat k (fun r => finSumNat k (fun v =>
            if r.val ≠ v.val ∧ A v r = 1 then 1 else 0)) =
          finSumNat k (fun r => finSumNat k (fun v => if r.val ≠ v.val then 1 else 0)) := by
        rw [← finSumNat_add]
        apply finSumNat_congr; intro r
        rw [← finSumNat_add]
        apply finSumNat_congr; intro v
        by_cases hne : r.val ≠ v.val
        · have hne' : r ≠ v := fun h => hne (congrArg Fin.val h)
          have hpm := hA.2.2 r v hne'
          have hsk := hA.2.1 r v
          rcases hpm with h1 | h1
          · have h2 : A v r = -1 := by omega
            simp [hne, h1, h2]
          · have h2 : A v r = 1 := by omega
            simp [hne, h1, h2]
        · simp [hne]
      have hne_count : finSumNat k (fun r => finSumNat k (fun v => if r.val ≠ v.val then 1 else 0)) =
          k * (k - 1) := by
        have hrow : ∀ r : Fin k, finSumNat k (fun v => if r.val ≠ v.val then 1 else 0) = k - 1 := by
          intro r
          have h1 : finSumNat k (fun v => if r.val ≠ v.val then 1 else 0) +
              finSumNat k (fun v => if v = r then 1 else 0) = finSumNat k (fun _ => 1) := by
            rw [← finSumNat_add]
            apply finSumNat_congr; intro v
            by_cases h : v = r
            · have hv : r.val = v.val := (congrArg Fin.val h).symm
              simp [h, hv]
            · have hv : r.val ≠ v.val := fun e => h (Fin.ext e.symm)
              simp [h, hv]
          rw [finSumNat_single r 1, finSumNat_const] at h1
          omega
        rw [finSumNat_congr hrow, finSumNat_const]
      omega
    omega
  rw [htr]
  omega

/-- Theorem 3 (Canonical Signed Pfaffian Invariance): `P*(D(A)) = +1` for EVERY tournament `A` of order `k`. -/
theorem skewDouble_pStar {k : Nat} {A : Mat k} (hA : IsTournament k A) :
    pStar k (skewDouble A) = 1 := by
  unfold pStar
  rw [skewDouble_pf hA, skewDouble_invCount hA, ← signPow_add]
  have heven : (2 * invCount k A + k * (k - 1) / 2 + k * (k - 1) / 2) % 2 = 0 := by omega
  unfold signPow
  simp [heven]

/-- Theorem 3 (Corollary — Exact 4-Cycle Parity Law for `D(A)`):
    `c_4(D(A)) ≡ (k + 1) * k * (k - 1) / 6 (mod 2)` for EVERY tournament `A` of order `k`. -/
theorem skewDouble_c4_parity {k : Nat} {A : Mat k} (hA : IsTournament k A) :
    c4Count (2 * k) (skewDouble A) % 2 = ((k + 1) * k * (k - 1) / 6) % 2 := by
  have h16 := near_regular_pStar_mod16 k (skewDouble A)
    (skewDouble_isTournament hA) (skewDouble_nearRegular hA)
  rw [skewDouble_pStar hA, Int.mul_add] at h16
  omega

end TournamentPfaffianMod16
