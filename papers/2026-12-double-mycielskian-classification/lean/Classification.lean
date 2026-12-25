import Statement
import Dichotomy
import SubGirthDouble
import SingleStepWedge
import StaircaseWedge
import Obstruction

/-!
# Corollary 3: Complete Classification of `1`-Mono-`2`-Colorability for `M_{r₂}(M_{r₁}(C_{2k+1}))`

Combines:
- Theorem 1 (`universal_sub_girth_double_mycielskian` in `SubGirthDouble.lean`),
- Theorem 2a (`critical_double_sufficient` in `StaircaseWedge.lean`),
- Theorem 2b (`critical_double_necessary` in `Obstruction.lean`),
- Single-step wedge theorem (`single_step_wedge_one_mono` in `SingleStepWedge.lean`),
- Non-critical dichotomy (`sub_girth_level_parity_one_mono`, `super_girth_one_mono_iff` in `Dichotomy.lean`),

to establish the complete `↔` classification for ALL `r₁, r₂, k ≥ 1`:
  `M_{r₂}(M_{r₁}(C_{2k+1}))` is `1`-mono-`2`-colorable at its odd girth `min(2k+1, 2r₁+1, 2r₂+1)`
  **if and only if** `¬ (r₂ = k ∧ k ≤ r₁ ∧ r₁ ≤ 2k - 1)`.
-/

namespace DoubleMycielskian

open IteratedMycielskian

theorem oddGirthTriple_pos (r₁ r₂ k : Nat) : 0 < oddGirthTriple r₁ r₂ k := by
  unfold oddGirthTriple
  simp [Nat.min_def]
  split <;> try split <;> omega

private theorem isOneMonoAt_congr' {V : Type} {G : SimpleGraph V} {L1 L2 : Nat}
    (h1 : 0 < L1) (h2 : 0 < L2) (heq : L1 = L2) :
    IsOneMonoAt G L1 h1 ↔ IsOneMonoAt G L2 h2 := by
  subst heq; exact Iff.rfl

/-- **Theorem 2 (Exact Critical-Boundary Threshold)**:
    For all `r ≥ 1` and `r₁ ≥ r`, `M_r(M_{r₁}(C_{2r+1}))` is `1`-mono-`2`-colorable at length `2r + 1`
    if and only if `r₁ ≥ 2r`. -/
theorem critical_double_threshold (r r₁ : Nat) (hr : 1 ≤ r) (hr1 : r ≤ r₁) :
    IsOneMonoAt (DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) r₁ r) (2 * r + 1) (by omega) ↔
    2 * r ≤ r₁ := by
  constructor
  · intro h
    by_cases hge : 2 * r ≤ r₁
    · exact hge
    · exact False.elim (critical_double_necessary r r₁ hr hr1 (by omega) h)
  · intro hge
    exact critical_double_sufficient r r₁ hr hge

/-- **Corollary 3 (Complete Classification)**:
    For all `r₁, r₂, k ≥ 1`, `M_{r₂}(M_{r₁}(C_{2k+1}))` is `1`-mono-`2`-colorable at its
    odd girth `oddGirthTriple r₁ r₂ k = min(2k+1, 2r₁+1, 2r₂+1)` if and only if
    `¬ (r₂ = k ∧ k ≤ r₁ ∧ r₁ ≤ 2k - 1)`. -/
theorem complete_classification_double_mycielskian (r₁ r₂ k : Nat)
    (hr1 : 1 ≤ r₁) (hr2 : 1 ≤ r₂) (hk : 1 ≤ k) :
    IsOneMonoAt (DoubleMycGraph (cycleGraph (2 * k + 1) (by omega)) r₁ r₂)
      (oddGirthTriple r₁ r₂ k) (oddGirthTriple_pos r₁ r₂ k) ↔
    ¬ (r₂ = k ∧ k ≤ r₁ ∧ r₁ ≤ 2 * k - 1) := by
  by_cases hsuper : Nat.min r₁ k < r₂
  · -- Case 1: `r₂ > min(r₁, k)` (outer step is super-girth)
    have hmin_lt : r₁ < r₂ ∨ k < r₂ := by
      simp [Nat.min_def] at hsuper; split at hsuper <;> omega
    have hL : Nat.min (2 * k + 1) (2 * r₁ + 1) = oddGirthTriple r₁ r₂ k := by
      unfold oddGirthTriple; simp only [Nat.min_def]; by_cases ha : 2 * r₁ + 1 ≤ 2 * r₂ + 1 <;> simp only [ha, ite_true, ite_false] <;> (try split) <;> (try split) <;> (try rcases hmin_lt with h | h) <;> omega
    have hL_odd : Nat.min (2 * k + 1) (2 * r₁ + 1) % 2 = 1 := by
      simp [Nat.min_def]; split <;> omega
    have hL_lt : Nat.min (2 * k + 1) (2 * r₁ + 1) < 2 * r₂ + 1 := by
      simp [Nat.min_def]; split <;> omega
    have hL_pos : 0 < Nat.min (2 * k + 1) (2 * r₁ + 1) := by
      simp [Nat.min_def]; split <;> omega
    have hok : IsOneMonoAt (DoubleMycGraph (cycleGraph (2 * k + 1) (by omega)) r₁ r₂)
        (oddGirthTriple r₁ r₂ k) (oddGirthTriple_pos r₁ r₂ k) := by
      refine (isOneMonoAt_congr' hL_pos (oddGirthTriple_pos r₁ r₂ k) hL).mp ?_
      exact (super_girth_one_mono_iff (GenMycielskian (cycleGraph (2 * k + 1) (by omega)) r₁) r₂
        (Nat.min (2 * k + 1) (2 * r₁ + 1)) hr2 hL_pos hL_odd hL_lt).mpr
        (single_step_wedge_one_mono r₁ k hr1 hk)
    have hrhs : ¬ (r₂ = k ∧ k ≤ r₁ ∧ r₁ ≤ 2 * k - 1) := by
      rintro ⟨h1, h2, _⟩; rcases hmin_lt with h | h <;> omega
    exact ⟨fun _ => hrhs, fun _ => hok⟩
  · by_cases hsub : r₂ < Nat.min r₁ k
    · -- Case 2: `r₂ < min(r₁, k)` (outer step is strictly sub-girth)
      have hlt_r1 : r₂ < r₁ := by simp [Nat.min_def] at hsub; split at hsub <;> omega
      have hlt_k : r₂ < k := by simp [Nat.min_def] at hsub; split at hsub <;> omega
      have hL : 2 * r₂ + 1 = oddGirthTriple r₁ r₂ k := by
        unfold oddGirthTriple; simp only [Nat.min_def]; by_cases ha : 2 * r₁ + 1 ≤ 2 * r₂ + 1 <;> simp only [ha, ite_true, ite_false] <;> (try split) <;> (try split) <;> (try rcases hmin_lt with h | h) <;> omega
      have hno : ClosedWalk (GenMycielskian (cycleGraph (2 * k + 1) (by omega)) r₁) (2 * r₂ + 1) (by omega) → False :=
        fun w => no_odd_walk_below_genMyc (cycleGraph (2 * k + 1) (by omega)) r₁ (2 * r₂ + 2) (by omega)
          (fun L hL hodd hlt w' => no_odd_walk_below_cycle k hk L hL hodd (by omega) w')
          (2 * r₂ + 1) (by omega) (by omega) (by simp only [Nat.min_def]; split <;> omega) w
      have hok : IsOneMonoAt (DoubleMycGraph (cycleGraph (2 * k + 1) (by omega)) r₁ r₂)
          (oddGirthTriple r₁ r₂ k) (oddGirthTriple_pos r₁ r₂ k) :=
        (isOneMonoAt_congr' (by omega) (oddGirthTriple_pos r₁ r₂ k) hL).mp
          (sub_girth_level_parity_one_mono (GenMycielskian (cycleGraph (2 * k + 1) (by omega)) r₁) r₂ hno)
      have hrhs : ¬ (r₂ = k ∧ k ≤ r₁ ∧ r₁ ≤ 2 * k - 1) := by rintro ⟨h1, _, _⟩; omega
      exact ⟨fun _ => hrhs, fun _ => hok⟩
    · -- Here `r₂ = min(r₁, k)`! Split on `r₂ < k` (so `r₁ = r₂ < k`, Theorem 1) vs `r₂ = k ≤ r₁` (Theorem 2)!
      by_cases hlt_k : r₂ < k
      · -- Case 3: `r₁ = r₂ < k` (Theorem 1: universal sub-girth double Mycielskian)
        have heq_r1 : r₁ = r₂ := by simp [Nat.min_def] at hsuper hsub; split at hsuper <;> split at hsub <;> omega
        subst heq_r1
        have hL : 2 * r₁ + 1 = oddGirthTriple r₁ r₁ k := by
          unfold oddGirthTriple; simp only [Nat.min_def, Nat.le_refl, ite_true]; split <;> omega
        have hno_base : NoOddWalkBelow (cycleGraph (2 * k + 1) (by omega)) (2 * r₁ + 2) :=
          fun L hL hodd hlt w => no_odd_walk_below_cycle k hk L hL hodd (by omega) w
        have hok : IsOneMonoAt (DoubleMycGraph (cycleGraph (2 * k + 1) (by omega)) r₁ r₁)
            (oddGirthTriple r₁ r₁ k) (oddGirthTriple_pos r₁ r₁ k) :=
          (isOneMonoAt_congr' (by omega) (oddGirthTriple_pos r₁ r₁ k) hL).mp
            (universal_sub_girth_double_mycielskian (cycleGraph (2 * k + 1) (by omega)) r₁ hr1 hno_base)
        have hrhs : ¬ (r₁ = k ∧ k ≤ r₁ ∧ r₁ ≤ 2 * k - 1) := by rintro ⟨h1, _, _⟩; omega
        exact ⟨fun _ => hrhs, fun _ => hok⟩
      · -- Case 4: `r₂ = k ≤ r₁` (Theorem 2: exact critical-boundary threshold `r₁ ≥ 2k`)
        have heq_k : r₂ = k := by simp [Nat.min_def] at hsuper hsub; split at hsuper <;> split at hsub <;> omega
        have hge_r1 : k ≤ r₁ := by simp [Nat.min_def] at hsuper hsub; split at hsuper <;> split at hsub <;> omega
        subst heq_k
        have hL : 2 * r₂ + 1 = oddGirthTriple r₁ r₂ r₂ := by
          unfold oddGirthTriple; simp only [Nat.min_def]; by_cases ha : 2 * r₁ + 1 ≤ 2 * r₂ + 1 <;> simp only [ha, ite_true, ite_false] <;> (try split) <;> (try split) <;> (try rcases hmin_lt with h | h) <;> omega
        rw [← isOneMonoAt_congr' (by omega) (oddGirthTriple_pos r₁ r₂ r₂) hL]
        rw [critical_double_threshold r₂ r₁ hr2 hge_r1]
        constructor
        · intro hge ⟨_, _, hle⟩; omega
        · intro hnot
          by_cases hge : 2 * r₂ ≤ r₁
          · exact hge
          · exact False.elim (hnot ⟨rfl, hge_r1, by omega⟩)

end DoubleMycielskian
