import AbTerrace.Defs

/-!
# Theorem 1(a): Translation Normalization, Unique-Involution Law, and Zero-Missing-Sum Law
Proves for every finite abelian group `G` of order `n ≥ 2` admitting a bi-distinct directed terrace:
1. `shift_preserves_biDistinct`: translating `a ↦ a - a 0` preserves bi-distinctness and sets `a 0 = G.zero`.
2. `diffs_nonzero` & `a_last_eq_sumAll`: `d_i ≠ G.zero` for all `i`, and `a (n-1) = sumAll G ≠ G.zero`.
3. `sums_nonzero` (`missing_sum_eq_zero`): for a normalized terrace (`a 0 = G.zero`), `s_i ≠ G.zero` for all `i`.
4. `cSum_of_inj_avoid_zero`: for any injective `f : Fin (n-1) → Fin n` avoiding `G.zero` and any `h : Fin n → α`
   with `h G.zero = M.zero`, `cSum M (n-1) (h ∘ f) = cSum M n h`.
-/

namespace AbTerrace

/-- Shift a permutation so that index `0` maps to `G.zero`. -/
def shiftTerrace {n : Nat} (hn : 0 < n) (G : AbGroup n) (a : Fin n → Fin n) : Fin n → Fin n :=
  fun i => G.sub (a i) (a ⟨0, hn⟩)

theorem shift_zero {n : Nat} (hn : 0 < n) (G : AbGroup n) (a : Fin n → Fin n) :
    shiftTerrace hn G a ⟨0, hn⟩ = G.zero :=
  G.sub_self (a ⟨0, hn⟩)

theorem shift_preserves_biDistinct {n : Nat} (hn : 0 < n) (G : AbGroup n) (a : Fin n → Fin n)
    (ha : IsBiDistinctTerrace G a) : IsBiDistinctTerrace G (shiftTerrace hn G a) := by
  rcases ha with ⟨hinj, hdiff, hsum⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    apply hinj
    exact G.add_right_cancel (c := G.neg (a ⟨0, hn⟩)) h
  · intro i j h
    apply hdiff
    simpa [shiftTerrace, G.sub_shift] using h
  · intro i j h
    apply hsum
    unfold shiftTerrace AbGroup.sub at h
    have hrearr : ∀ x y c : Fin n,
        G.add (G.add x (G.neg c)) (G.add y (G.neg c)) =
        G.add (G.add x y) (G.add (G.neg c) (G.neg c)) := by
      intro x y c
      rw [G.add_assoc, ← G.add_assoc (G.neg c) y, G.add_comm (G.neg c) y,
          G.add_assoc y, ← G.add_assoc x]
    rw [hrearr, hrearr] at h
    exact G.add_right_cancel h

/-- Extending an injective `f : Fin (n-1) → Fin n` that avoids a missing element `m` to a bijection `Fin n → Fin n`. -/
theorem cSum_of_inj_avoid {α : Type} (M : CMon α) {n : Nat} (hn : 1 ≤ n)
    (f : Fin (n - 1) → Fin n) (m : Fin n)
    (hinj : ∀ i j, f i = f j → i = j)
    (havoid : ∀ i, f i ≠ m)
    (h : Fin n → α) :
    M.add (cSum M (n - 1) (fun i => h (f i))) (h m) = cSum M n h := by
  have hnm : (n - 1) + 1 = n := by omega
  let σ : Fin n → Fin n := fun i =>
    if hi : i.val < n - 1 then f ⟨i.val, hi⟩ else m
  have hσ_inj : ∀ i j, σ i = σ j → i = j := by
    intro i j hij
    unfold σ at hij
    by_cases hi : i.val < n - 1
    · by_cases hj : j.val < n - 1
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact Fin.ext (congrArg (Fin.val (n := n - 1)) (hinj _ _ hij))
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact False.elim (havoid _ hij)
    · by_cases hj : j.val < n - 1
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact False.elim (havoid _ hij.symm)
      · exact Fin.ext (by omega)
  have hperm := cSum_perm M σ hσ_inj h
  -- Rewrite cSum M n (h ∘ σ) by splitting off the last index n - 1
  cases n with
  | zero => omega
  | succ k =>
    unfold cSum at hperm
    dsimp only at hperm
    have hlast : σ ⟨k, Nat.lt_succ_self k⟩ = m := by
      unfold σ; simp
    rw [hlast] at hperm
    have hpre : cSum M k (fun i => h (σ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
        cSum M k (fun i => h (f i)) := by
      apply cSum_congr; intro i
      unfold σ; simp [i.isLt]
    rw [hpre] at hperm
    exact hperm

/-- Special case when `h m = M.zero`. -/
theorem cSum_of_inj_avoid_zero {α : Type} (M : CMon α) {n : Nat} (hn : 1 ≤ n)
    (f : Fin (n - 1) → Fin n) (m : Fin n)
    (hinj : ∀ i j, f i = f j → i = j)
    (havoid : ∀ i, f i ≠ m)
    (h : Fin n → α) (hm : h m = M.zero) :
    cSum M (n - 1) (fun i => h (f i)) = cSum M n h := by
  have h1 := cSum_of_inj_avoid M hn f m hinj havoid h
  rw [hm, M.add_zero] at h1
  exact h1

/-- Every injective `f : Fin (n - 1) → Fin n` misses some element `m : Fin n`. -/
private theorem hit_or_avoid {n : Nat} (f : Fin (n - 1) → Fin n) (y : Fin n) (m : Nat) (hm : m ≤ n - 1) :
    (∃ i : Fin (n - 1), f i = y) ∨ (∀ i : Fin m, f ⟨i.val, by omega⟩ ≠ y) := by
  induction m with
  | zero => exact Or.inr (fun i => Fin.elim0 i)
  | succ m ih =>
    by_cases heq : f ⟨m, by omega⟩ = y
    · exact Or.inl ⟨⟨m, by omega⟩, heq⟩
    · rcases ih (by omega) with hex | hall
      · exact Or.inl hex
      · refine Or.inr (fun i => ?_)
        by_cases hi : i.val = m
        · have : (⟨i.val, by omega⟩ : Fin (n - 1)) = ⟨m, by omega⟩ := Fin.ext hi
          rw [this]; exact heq
        · exact hall ⟨i.val, by omega⟩

private theorem missing_or_surj {n : Nat} (f : Fin (n - 1) → Fin n) (k : Nat) (hk : k ≤ n) :
    (∃ m : Fin n, ∀ i : Fin (n - 1), f i ≠ m) ∨
    (∀ y : Fin k, ∃ i : Fin (n - 1), f i = ⟨y.val, by omega⟩) := by
  induction k with
  | zero => exact Or.inr (fun y => Fin.elim0 y)
  | succ k ih =>
    rcases hit_or_avoid f ⟨k, by omega⟩ (n - 1) (Nat.le_refl _) with hex | hmiss
    · rcases ih (by omega) with hfound | hall
      · exact Or.inl hfound
      · refine Or.inr (fun y => ?_)
        by_cases hy : y.val = k
        · obtain ⟨i, hi⟩ := hex
          exact ⟨i, by rw [hi]; exact Fin.ext hy.symm⟩
        · exact hall ⟨y.val, by omega⟩
    · exact Or.inl ⟨⟨k, by omega⟩, hmiss⟩

theorem exists_missing {n : Nat} (hn : 1 ≤ n) (f : Fin (n - 1) → Fin n) :
    ∃ m : Fin n, ∀ i : Fin (n - 1), f i ≠ m := by
  rcases missing_or_surj f n (Nat.le_refl n) with hex | hsurj
  · exact hex
  · let g : Fin n → Fin n := fun y =>
      let i := Classical.choose (hsurj y)
      ⟨i.val, by omega⟩
    have hg_inj : ∀ y1 y2, g y1 = g y2 → y1 = y2 := by
      intro y1 y2 h
      have h1 := Classical.choose_spec (hsurj y1)
      have h2 := Classical.choose_spec (hsurj y2)
      have hv : (Classical.choose (hsurj y1)).val = (Classical.choose (hsurj y2)).val :=
        congrArg (Fin.val (n := n)) h
      have hi : Classical.choose (hsurj y1) = Classical.choose (hsurj y2) := Fin.ext hv
      rw [hi] at h1
      exact h1.symm.trans h2
    obtain ⟨y, hy⟩ := fin_inj_surj g hg_inj ⟨n - 1, by omega⟩
    have hlt := (Classical.choose (hsurj y)).isLt
    have heq : (Classical.choose (hsurj y)).val = n - 1 := congrArg (Fin.val (n := n)) hy
    omega

/-- Telescoping sum of consecutive differences in `AbGroup n`. -/
theorem telescope_diffs {n : Nat} (G : AbGroup n) (a : Fin n → Fin n) (k : Nat) (hk : k < n) :
    cSum G.toCMon k (fun i => G.sub (a ⟨i.val + 1, by omega⟩) (a ⟨i.val, by omega⟩)) =
    G.sub (a ⟨k, hk⟩) (a ⟨0, by omega⟩) := by
  induction k with
  | zero =>
    unfold cSum
    exact (G.sub_self (a ⟨0, hk⟩)).symm
  | succ k ih =>
    unfold cSum
    rw [ih (by omega)]
    show G.add (G.sub (a ⟨k, by omega⟩) (a ⟨0, by omega⟩))
               (G.sub (a ⟨k + 1, hk⟩) (a ⟨k, by omega⟩)) =
         G.sub (a ⟨k + 1, hk⟩) (a ⟨0, by omega⟩)
    unfold AbGroup.sub
    rw [G.add_comm (G.add (a ⟨k, by omega⟩) (G.neg (a ⟨0, by omega⟩))),
        G.add_assoc, ← G.add_assoc (G.neg (a ⟨k, by omega⟩)),
        G.add_left_neg, G.zero_add]

/-- Consecutive differences of a bi-distinct terrace never hit `G.zero`. -/
theorem diffs_nonzero {n : Nat} (G : AbGroup n) (a : Fin n → Fin n)
    (ha : IsBiDistinctTerrace G a) (i : Fin (n - 1)) :
    G.sub (a ⟨i.val + 1, by omega⟩) (a ⟨i.val, by omega⟩) ≠ G.zero := by
  intro h
  have heq := (G.sub_eq_zero_iff _ _).mp h
  have hi := ha.1 _ _ heq
  have : i.val + 1 = i.val := congrArg Fin.val hi
  omega

/-- For a normalized bi-distinct terrace (`a 0 = G.zero`), `a (n - 1) = sumAll G`. -/
theorem a_last_eq_sumAll {n : Nat} (hn : 2 ≤ n) (G : AbGroup n) (a : Fin n → Fin n)
    (ha : IsBiDistinctTerrace G a) (h0 : a ⟨0, by omega⟩ = G.zero) :
    a ⟨n - 1, by omega⟩ = sumAll G := by
  have htele := telescope_diffs G a (n - 1) (by omega)
  rw [h0] at htele
  have hsub0 : G.sub (a ⟨n - 1, by omega⟩) G.zero = a ⟨n - 1, by omega⟩ := by
    unfold AbGroup.sub; rw [G.neg_zero, G.add_zero]
  rw [hsub0] at htele
  have hsum := cSum_of_inj_avoid_zero G.toCMon (by omega)
    (fun i => G.sub (a ⟨i.val + 1, by omega⟩) (a ⟨i.val, by omega⟩))
    G.zero ha.2.1 (diffs_nonzero G a ha) (fun x => x) rfl
  exact htele.symm.trans hsum

/-- **Theorem 1(a) (Part 1)**: `sumAll G ≠ G.zero` (unique-involution condition). -/
theorem sumAll_ne_zero {n : Nat} (hn : 2 ≤ n) (G : AbGroup n) (a : Fin n → Fin n)
    (ha : IsBiDistinctTerrace G a) : sumAll G ≠ G.zero := by
  let a' := shiftTerrace (by omega) G a
  have ha' := shift_preserves_biDistinct (by omega) G a ha
  have h0 : a' ⟨0, by omega⟩ = G.zero := shift_zero (by omega) G a
  have hlast := a_last_eq_sumAll hn G a' ha' h0
  intro hsum0
  rw [hsum0] at hlast
  have heq := ha'.1 ⟨n - 1, by omega⟩ ⟨0, by omega⟩ (hlast.trans h0.symm)
  have : n - 1 = 0 := congrArg Fin.val heq
  omega

/-- Helper: sum of `a(i+1) + a(i)` over `0 ≤ i < k` plus `a 0 + a k` equals `2 * ∑_{i ≤ k} a i`. -/
theorem sum_consec_sums_add_ends {n : Nat} (G : AbGroup n) (a : Fin n → Fin n) (k : Nat) (hk : k < n) :
    G.add (cSum G.toCMon k (fun i => G.add (a ⟨i.val + 1, by omega⟩) (a ⟨i.val, by omega⟩)))
          (G.add (a ⟨0, by omega⟩) (a ⟨k, hk⟩)) =
    G.add (cSum G.toCMon (k + 1) (fun i => a ⟨i.val, by omega⟩))
          (cSum G.toCMon (k + 1) (fun i => a ⟨i.val, by omega⟩)) := by
  induction k with
  | zero =>
    unfold cSum
    show G.add G.zero (G.add (a ⟨0, hk⟩) (a ⟨0, hk⟩)) =
         G.add (G.add G.zero (a ⟨0, hk⟩)) (G.add G.zero (a ⟨0, hk⟩))
    rw [G.zero_add, G.zero_add]
  | succ k ih =>
    have ihk := ih (by omega)
    unfold cSum; dsimp only
    change G.add (G.add (cSum G.toCMon k (fun i => G.add (a ⟨i.val + 1, by omega⟩) (a ⟨i.val, by omega⟩)))
                        (G.add (a ⟨k + 1, hk⟩) (a ⟨k, by omega⟩)))
                 (G.add (a ⟨0, by omega⟩) (a ⟨k + 1, hk⟩)) =
           G.add (G.add (cSum G.toCMon (k + 1) (fun i => a ⟨i.val, by omega⟩)) (a ⟨k + 1, hk⟩))
                 (G.add (cSum G.toCMon (k + 1) (fun i => a ⟨i.val, by omega⟩)) (a ⟨k + 1, hk⟩))
    have hL :
        G.add (G.add (cSum G.toCMon k (fun i => G.add (a ⟨i.val + 1, by omega⟩) (a ⟨i.val, by omega⟩)))
                     (G.add (a ⟨k + 1, hk⟩) (a ⟨k, by omega⟩)))
              (G.add (a ⟨0, by omega⟩) (a ⟨k + 1, hk⟩)) =
        G.add (G.add (cSum G.toCMon k (fun i => G.add (a ⟨i.val + 1, by omega⟩) (a ⟨i.val, by omega⟩)))
                     (G.add (a ⟨0, by omega⟩) (a ⟨k, by omega⟩)))
              (G.add (a ⟨k + 1, hk⟩) (a ⟨k + 1, hk⟩)) := by
      generalize cSum G.toCMon k (fun i => G.add (a ⟨i.val + 1, by omega⟩) (a ⟨i.val, by omega⟩)) = Sk
      generalize a ⟨k + 1, hk⟩ = ak1
      generalize a ⟨k, by omega⟩ = ak
      generalize a ⟨0, by omega⟩ = a0
      calc G.add (G.add Sk (G.add ak1 ak)) (G.add a0 ak1)
          = G.add Sk (G.add (G.add ak ak1) (G.add a0 ak1)) := by rw [G.add_assoc, G.add_comm ak1 ak]
        _ = G.add Sk (G.add ak (G.add ak1 (G.add a0 ak1))) := by rw [G.add_assoc ak ak1]
        _ = G.add Sk (G.add ak (G.add a0 (G.add ak1 ak1))) := by rw [G.add_comm ak1 (G.add a0 ak1), G.add_assoc a0 ak1 ak1]
        _ = G.add Sk (G.add (G.add a0 ak) (G.add ak1 ak1)) := by rw [← G.add_assoc ak a0, G.add_comm ak a0]
        _ = G.add (G.add Sk (G.add a0 ak)) (G.add ak1 ak1) := by rw [← G.add_assoc Sk]
    rw [hL, ihk]
    generalize cSum G.toCMon (k + 1) (fun i => a ⟨i.val, by omega⟩) = Ak
    generalize a ⟨k + 1, hk⟩ = ak1
    calc G.add (G.add Ak Ak) (G.add ak1 ak1)
        = G.add Ak (G.add Ak (G.add ak1 ak1)) := by rw [G.add_assoc]
      _ = G.add Ak (G.add (G.add ak1 Ak) ak1) := by rw [← G.add_assoc Ak ak1 ak1, G.add_comm Ak ak1]
      _ = G.add (G.add Ak ak1) (G.add Ak ak1) := by rw [G.add_assoc ak1 Ak ak1, ← G.add_assoc Ak]

/-- **Theorem 1(a) (Part 2 — Zero-Missing-Sum Law)**:
    For a normalized bi-distinct terrace (`a 0 = G.zero`), `G.zero` is never a consecutive sum. -/
theorem sums_nonzero {n : Nat} (hn : 2 ≤ n) (G : AbGroup n) (a : Fin n → Fin n)
    (ha : IsBiDistinctTerrace G a) (h0 : a ⟨0, by omega⟩ = G.zero) :
    ∀ i : Fin (n - 1), G.add (a ⟨i.val + 1, by omega⟩) (a ⟨i.val, by omega⟩) ≠ G.zero := by
  let s : Fin (n - 1) → Fin n := fun i => G.add (a ⟨i.val + 1, by omega⟩) (a ⟨i.val, by omega⟩)
  obtain ⟨m, hm⟩ := exists_missing (by omega) s
  -- Prove m = G.zero!
  have hm_eq : m = G.zero := by
    have h1 := cSum_of_inj_avoid G.toCMon (by omega) s m ha.2.2 hm (fun x => x)
    -- h1 : cSum s + m = sumAll G
    have h2 := sum_consec_sums_add_ends G a (n - 1) (by omega)
    have hnm : (n - 1) + 1 = n := by omega
    have hA : cSum G.toCMon ((n - 1) + 1) (fun i => a ⟨i.val, by omega⟩) = sumAll G := by
      have hcast : cSum G.toCMon ((n - 1) + 1) (fun i => a ⟨i.val, by omega⟩) =
          cSum G.toCMon n (fun i => a i) := by
        cases n with
        | zero => omega
        | succ k => rfl
      rw [hcast]
      exact cSum_perm G.toCMon a ha.1 (fun x => x)
    rw [hA, h0, a_last_eq_sumAll hn G a ha h0, G.zero_add] at h2
    -- h2 : cSum s + sumAll G = sumAll G + sumAll G
    have hcs : cSum G.toCMon (n - 1) s = sumAll G := G.add_right_cancel h2
    change G.add (cSum G.toCMon (n - 1) s) m = sumAll G at h1
    rw [hcs] at h1
    have h1' : G.add (sumAll G) m = G.add (sumAll G) G.zero := by rw [G.add_zero]; exact h1
    exact G.add_left_cancel h1'
  rw [hm_eq] at hm
  exact hm

end AbTerrace
