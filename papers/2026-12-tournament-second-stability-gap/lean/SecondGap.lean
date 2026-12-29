/-
  SecondGap.lean — Second Quantitative Stability Gap for Tournament Seidel Switching:
    1. Theorem 3(a): `c3_switch_transitive_second_gap` (`m >= 5`, `c3(U^X) ∈ {0, m-2} ∪ [2(m-3), ∞)`)
    2. Theorem 3(b): `c3_switch_unique_c3_gap` (`m >= 5`, `c3(B) = 1 → c3(B^X) ∈ {1} ∪ [m-3, ∞)`)
    3. Theorem 1:    `delta_second_stability_gap` (`k >= 6`, `Δ(T) ∈ {0, k-3} ∪ [2(k-4), ∞)`)
    4. Corollary:    `skew_doubling_third_max_barrier` (`16 * (k - 4) ≤ 8 * T.delta`)
    5. Sufficiency & exact gap-3 spectrum: `delta_eq_second_gap_of_switching_s4`,
       `singleArcRev_delta_eq_second_gap_iff`
  Pure-Init Lean 4.37.1 (zero Mathlib, zero sorry, zero native_decide).
-/
import EqualityRigidity

namespace TournamentSecondStability
namespace Tournament

/-! ### Helper lemmas for `sumFin` bounds and counting -/

private theorem ite_pos {P : Prop} [Decidable P] {α : Type} {a b : α} (h : P) :
    (if P then a else b) = a := by
  simp [h]

private theorem ite_neg {P : Prop} [Decidable P] {α : Type} {a b : α} (h : ¬P) :
    (if P then a else b) = b := by
  simp [h]

private theorem adj_false_of_rev {n : Nat} (U : Tournament n) {u v : Fin n}
    (h : U.adj u v = true) : U.adj v u = false := by
  have hne : u ≠ v := fun e => by rw [e, U.irrefl v] at h; exact Bool.noConfusion h
  have ha := U.antisymm u v hne
  rw [h] at ha
  cases h2 : U.adj v u
  · rfl
  · rw [h2] at ha; exact Bool.noConfusion ha

private theorem adj_total {n : Nat} (U : Tournament n) (u v : Fin n) (h : u ≠ v) :
    U.adj u v = true ∨ U.adj v u = true := by
  have ha := U.antisymm u v h
  cases h1 : U.adj u v <;> cases h2 : U.adj v u <;> simp_all

private theorem sumFin_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    change sumFin (fun i : Fin k => f i.castSucc * c) + f ⟨k, Nat.lt_succ_self k⟩ * c =
           (sumFin (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩) * c
    rw [ih, Nat.add_mul]

private theorem sumFin_eq_sumFin_embedSkip {n : Nat} (s : Fin (n + 1)) (f : Fin (n + 1) → Nat)
    (hfs : f s = 0) : sumFin f = sumFin (fun i : Fin n => f (embedSkip s i)) := by
  rw [sumFin_split_at s f, hfs, Nat.add_zero]

private theorem sumFin_le_of_le {n : Nat} {f g : Fin n → Nat}
    (h : ∀ i, f i ≤ g i) : sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    change sumFin (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩ ≤
           sumFin (fun i : Fin k => g i.castSucc) + g ⟨k, Nat.lt_succ_self k⟩
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

private theorem sumFin_const_one (n : Nat) : sumFin (fun _ : Fin n => 1) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumFin (fun _ : Fin k => 1) + 1 = k + 1
    rw [ih]

private theorem sumFin_indicator_single {n : Nat} (a : Fin n) :
    sumFin (fun i : Fin n => if i = a then 1 else 0) = 1 := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    change sumFin (fun i : Fin k => if i.castSucc = a then 1 else 0) +
           (if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = a then 1 else 0) = 1
    by_cases ha : a.val = k
    · have ha_eq : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext ha
      have h0 : sumFin (fun i : Fin k => if i.castSucc = a then 1 else 0) = 0 := by
        have hzero : ∀ i : Fin k, (if i.castSucc = a then 1 else 0) = 0 := by
          intro i
          have hne : i.castSucc ≠ a := by
            intro heq
            have : i.val = a.val := congrArg Fin.val heq
            omega
          simp [hne]
        rw [sumFin_congr hzero, sumFin_zero]
      rw [h0, ite_pos ha_eq.symm]
    · have ha_lt : a.val < k := by omega
      let a' : Fin k := ⟨a.val, ha_lt⟩
      have hne_last : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ a := by
        intro heq; exact ha (congrArg Fin.val heq).symm
      have hcongr : ∀ i : Fin k, (if i.castSucc = a then 1 else 0) = (if i = a' then 1 else 0) := by
        intro i
        by_cases hi : i = a'
        · have h1 : i.castSucc = a := Fin.ext (by rw [hi]; rfl)
          rw [ite_pos h1, ite_pos hi]
        · have h1 : i.castSucc ≠ a := fun heq => hi (Fin.ext (show i.val = a'.val from congrArg (fun x : Fin (k + 1) => x.val) heq))
          rw [ite_neg h1, ite_neg hi]
      rw [sumFin_congr hcongr, ih a', ite_neg hne_last]

private theorem sumFin_indicator_ne_two {n : Nat} (u v : Fin n) (huv : u ≠ v) :
    sumFin (fun w : Fin n => if w ≠ u ∧ w ≠ v then 1 else 0) = n - 2 := by
  have hpart : ∀ w : Fin n,
      (if w ≠ u ∧ w ≠ v then 1 else 0) +
      (if w = u then 1 else 0) +
      (if w = v then 1 else 0) = 1 := by
    intro w
    by_cases hwu : w = u
    · subst hwu; simp [huv]
    · by_cases hwv : w = v
      · subst hwv; simp [hwu]
      · simp [hwu, hwv]
  have hsum : sumFin (fun w : Fin n => (if w ≠ u ∧ w ≠ v then 1 else 0) +
      (if w = u then 1 else 0) + (if w = v then 1 else 0)) = n := by
    rw [sumFin_congr hpart, sumFin_const_one]
  rw [sumFin_add, sumFin_add, sumFin_indicator_single u, sumFin_indicator_single v] at hsum
  omega

private theorem sumFin_indicator_ne_three {n : Nat} (p q r : Fin n)
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) :
    sumFin (fun w : Fin n => if w ≠ p ∧ w ≠ q ∧ w ≠ r then 1 else 0) = n - 3 := by
  have hpart : ∀ w : Fin n,
      (if w ≠ p ∧ w ≠ q ∧ w ≠ r then 1 else 0) +
      (if w = p then 1 else 0) +
      (if w = q then 1 else 0) +
      (if w = r then 1 else 0) = 1 := by
    intro w
    by_cases h1 : w = p
    · subst h1; simp [hpq, hpr]
    · by_cases h2 : w = q
      · subst h2; simp [h1, hqr]
      · by_cases h3 : w = r
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]
  have hsum : sumFin (fun w : Fin n => (if w ≠ p ∧ w ≠ q ∧ w ≠ r then 1 else 0) +
      (if w = p then 1 else 0) + (if w = q then 1 else 0) + (if w = r then 1 else 0)) = n := by
    rw [sumFin_congr hpart, sumFin_const_one]
  rw [sumFin_add, sumFin_add, sumFin_add,
      sumFin_indicator_single p, sumFin_indicator_single q, sumFin_indicator_single r] at hsum
  omega

private theorem exists_of_sumFin_pos {n : Nat} {f : Fin n → Nat} (h : 0 < sumFin f) :
    ∃ i : Fin n, 0 < f i := by
  induction n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ k ih =>
    change 0 < sumFin (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩ at h
    by_cases hlast : 0 < f ⟨k, Nat.lt_succ_self k⟩
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩
    · have hprev : 0 < sumFin (fun i : Fin k => f i.castSucc) := by omega
      rcases ih hprev with ⟨i, hi⟩
      exact ⟨i.castSucc, hi⟩

private theorem sumFin_ge_of_elem {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    f i ≤ sumFin f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    change f i ≤ sumFin (fun j : Fin k => f j.castSucc) + f ⟨k, Nat.lt_succ_self k⟩
    by_cases hi : i.val = k
    · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi
      rw [heq]; omega
    · have hlt : i.val < k := by omega
      have h1 := ih (fun j => f j.castSucc) ⟨i.val, hlt⟩
      have heq : (⟨i.val, hlt⟩ : Fin k).castSucc = i := Fin.ext rfl
      rw [heq] at h1
      omega

private theorem sumFin_ge_two_of_ne {n : Nat} (f : Fin n → Nat) (i j : Fin n) (hij : i ≠ j) :
    f i + f j ≤ sumFin f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    change f i + f j ≤ sumFin (fun t : Fin k => f t.castSucc) + f ⟨k, Nat.lt_succ_self k⟩
    by_cases hi : i.val = k
    · have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi
      have hj_ne : j.val ≠ k := fun h => hij (hi_eq.trans (Fin.ext h).symm)
      have hj_lt : j.val < k := by omega
      have h1 := sumFin_ge_of_elem (fun t : Fin k => f t.castSucc) ⟨j.val, hj_lt⟩
      have hj_eq : (⟨j.val, hj_lt⟩ : Fin k).castSucc = j := Fin.ext rfl
      rw [hj_eq] at h1
      rw [hi_eq]; omega
    · by_cases hj : j.val = k
      · have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj
        have hi_lt : i.val < k := by omega
        have h1 := sumFin_ge_of_elem (fun t : Fin k => f t.castSucc) ⟨i.val, hi_lt⟩
        have hi_eq : (⟨i.val, hi_lt⟩ : Fin k).castSucc = i := Fin.ext rfl
        rw [hi_eq] at h1
        rw [hj_eq]; omega
      · have hi_lt : i.val < k := by omega
        have hj_lt : j.val < k := by omega
        have hne' : (⟨i.val, hi_lt⟩ : Fin k) ≠ ⟨j.val, hj_lt⟩ := by
          intro heq; exact hij (Fin.ext (show i.val = j.val from congrArg (fun x : Fin k => x.val) heq))
        have h1 := ih (fun t => f t.castSucc) ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ hne'
        have hi_eq : (⟨i.val, hi_lt⟩ : Fin k).castSucc = i := Fin.ext rfl
        have hj_eq : (⟨j.val, hj_lt⟩ : Fin k).castSucc = j := Fin.ext rfl
        rw [hi_eq, hj_eq] at h1
        omega

/-! ### Core Lemma 1: `invCount U X c = 1 → (U.switch X).c3 ≤ n - 2` -/

/-- If `invCount U X c = 1` on a transitive tournament `U`, then there is a unique
    `(c, !c)`-arc `(u0, v0)` in `U`. -/
private theorem exists_unique_inv_arc {n : Nat} (U : Tournament n) (X : Fin n → Bool) (c : Bool)
    (hinv : invCount U X c = 1) :
    ∃ u0 v0 : Fin n,
      U.adj u0 v0 = true ∧ X u0 = c ∧ X v0 = !c ∧
      ∀ u v : Fin n, U.adj u v = true → X u = c → X v = !c → u = u0 ∧ v = v0 := by
  have hpos : 0 < invCount U X c := by omega
  unfold invCount at hpos
  rcases exists_of_sumFin_pos hpos with ⟨u0, hu0⟩
  rcases exists_of_sumFin_pos hu0 with ⟨v0, hv0⟩
  have hcond : U.adj u0 v0 = true ∧ X u0 = c ∧ X v0 = !c := by
    by_cases hc : U.adj u0 v0 = true ∧ X u0 = c ∧ X v0 = !c
    · exact hc
    · rw [ite_neg hc] at hv0; exact absurd hv0 (Nat.lt_irrefl 0)
  refine ⟨u0, v0, hcond.1, hcond.2.1, hcond.2.2, ?_⟩
  intro u v huv hXu hXv
  by_cases hu : u = u0
  · subst hu
    by_cases hv : v = v0
    · exact ⟨rfl, hv⟩
    · exfalso
      have h2 := sumFin_ge_two_of_ne
        (fun y : Fin n => if U.adj u y = true ∧ X u = c ∧ X y = !c then 1 else 0)
        v v0 hv
      have hv1 : (if U.adj u v = true ∧ X u = c ∧ X v = !c then 1 else 0) = 1 :=
        ite_pos ⟨huv, hXu, hXv⟩
      have hv01 : (if U.adj u v0 = true ∧ X u = c ∧ X v0 = !c then 1 else 0) = 1 :=
        ite_pos hcond
      rw [hv1, hv01] at h2
      have houter := sumFin_ge_of_elem
        (fun x : Fin n => sumFin (fun y : Fin n => if U.adj x y = true ∧ X x = c ∧ X y = !c then 1 else 0)) u
      unfold invCount at hinv
      omega
  · exfalso
    have hu_ge : 1 ≤ sumFin (fun y : Fin n => if U.adj u y = true ∧ X u = c ∧ X y = !c then 1 else 0) := by
      have hv1 := sumFin_ge_of_elem
        (fun y : Fin n => if U.adj u y = true ∧ X u = c ∧ X y = !c then 1 else 0) v
      rw [ite_pos ⟨huv, hXu, hXv⟩] at hv1
      exact hv1
    have hu0_ge : 1 ≤ sumFin (fun y : Fin n => if U.adj u0 y = true ∧ X u0 = c ∧ X y = !c then 1 else 0) := by
      have hv1 := sumFin_ge_of_elem
        (fun y : Fin n => if U.adj u0 y = true ∧ X u0 = c ∧ X y = !c then 1 else 0) v0
      rw [ite_pos hcond] at hv1
      exact hv1
    have h2 := sumFin_ge_two_of_ne
      (fun x : Fin n => sumFin (fun y : Fin n => if U.adj x y = true ∧ X x = c ∧ X y = !c then 1 else 0))
      u u0 hu
    unfold invCount at hinv
    omega

/-- Helper: Any 3-cycle `{a, b, c}` in `U.switch X` (for transitive `U`) contains a `(col, !col)`-arc of `U`. -/
private theorem c3_contains_inv_arc {n : Nat} (U : Tournament n) (ht : U.IsTransitive)
    (X : Fin n → Bool) (col : Bool) (a b d : Fin n)
    (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    (hc3 : (U.switch X).isC3 a b d = true) :
    ∃ x y : Fin n, (x = a ∨ x = b ∨ x = d) ∧ (y = a ∨ y = b ∨ y = d) ∧
      U.adj x y = true ∧ X x = col ∧ X y = !col := by
  have check_chain : ∀ p q r : Fin n,
      (p = a ∨ p = b ∨ p = d) → (q = a ∨ q = b ∨ q = d) → (r = a ∨ r = b ∨ r = d) →
      U.adj p q = true → U.adj q r = true → U.adj p r = true →
      (U.switch X).isC3 p q r = true →
      ∃ x y : Fin n, (x = a ∨ x = b ∨ x = d) ∧ (y = a ∨ y = b ∨ y = d) ∧
        U.adj x y = true ∧ X x = col ∧ X y = !col := by
    intro p q r hp hq hr hpq hqr hpr h3
    rw [isC3_switch_of_chain U X p q r hpq hqr hpr] at h3
    cases hXp : X p <;> cases hXq : X q <;> cases hXr : X r <;> cases col <;>
      rw [hXp, hXq, hXr] at h3
    all_goals first
      | exact Bool.noConfusion h3
      | exact ⟨p, q, hp, hq, hpq, hXp, hXq⟩
      | exact ⟨q, r, hq, hr, hqr, hXq, hXr⟩
  have hsym := fun x y z => (U.switch X).isC3_symm_perm x y z
  rcases adj_total U a b hab with hab1 | hba1
  · rcases adj_total U b d hbd with hbd1 | hdb1
    · exact check_chain a b d (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        hab1 hbd1 (ht a b d hab1 hbd1) hc3
    · rcases adj_total U a d had with had1 | hda1
      · have h3 : (U.switch X).isC3 a d b = true := by
          rw [← (hsym a b d).2]; exact hc3
        exact check_chain a d b (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
          had1 hdb1 (ht a d b had1 hdb1) h3
      · have h3 : (U.switch X).isC3 d a b = true := by
          have h1 := (hsym a b d).1
          have h2 := (hsym b d a).1
          rw [← h2, ← h1]; exact hc3
        exact check_chain d a b (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
          hda1 hab1 (ht d a b hda1 hab1) h3
  · rcases adj_total U a d had with had1 | hda1
    · have h3 : (U.switch X).isC3 b a d = true := by
        have h1 := (hsym a b d).1
        have h2 := (hsym b d a).2
        rw [← h2, ← h1]; exact hc3
      exact check_chain b a d (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
        hba1 had1 (ht b a d hba1 had1) h3
    · rcases adj_total U b d hbd with hbd1 | hdb1
      · have h3 : (U.switch X).isC3 b d a = true := by
          rw [← (hsym a b d).1]; exact hc3
        exact check_chain b d a (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl)
          hbd1 hda1 (ht b d a hbd1 hda1) h3
      · have h3 : (U.switch X).isC3 d b a = true := by
          have h1 := (hsym a b d).2
          have h2 := (hsym a d b).1
          rw [← h2, ← h1]; exact hc3
        exact check_chain d b a (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl)
          hdb1 hba1 (ht d b a hdb1 hba1) h3

/-- Core Lemma 1: If `U` is transitive on `n` vertices and `invCount U X col = 1`,
    then every 3-cycle in `U.switch X` must contain the unique `(col, !col)`-arc `{u0, v0}`,
    so `(U.switch X).c3 ≤ n - 2`. -/
theorem c3_le_sub_two_of_invCount_eq_one {n : Nat} (U : Tournament n) (ht : U.IsTransitive)
    (X : Fin n → Bool) (col : Bool) (hinv : invCount U X col = 1) :
    (U.switch X).c3 ≤ n - 2 := by
  rcases exists_unique_inv_arc U X col hinv with ⟨u0, v0, huv0, hXu0, hXv0, huniq⟩
  have huv_ne : u0 ≠ v0 := fun e => by rw [e, U.irrefl v0] at huv0; exact Bool.noConfusion huv0
  -- Every ordered 3-cycle `(a < b < d)` in `U.switch X` contains both `u0` and `v0`.
  -- Let `p = min(u0, v0)`, `q = max(u0, v0)` in `Fin n` order.
  let p : Fin n := if u0.val < v0.val then u0 else v0
  let q : Fin n := if u0.val < v0.val then v0 else u0
  have hpq_lt : p.val < q.val := by
    dsimp only [p, q]
    by_cases h : u0.val < v0.val
    · rw [ite_pos h, ite_pos h]; exact h
    · rw [ite_neg h, ite_neg h]
      have : u0.val ≠ v0.val := fun e => huv_ne (Fin.ext e)
      omega
  have hpq_ne : p ≠ q := fun e => by rw [e] at hpq_lt; omega
  have hcontains : ∀ a b d : Fin n, a.val < b.val → b.val < d.val →
      (U.switch X).isC3 a b d = true →
      (a = p ∧ b = q) ∨ (a = p ∧ d = q) ∨ (b = p ∧ d = q) := by
    intro a b d hab hbd hc3
    have hne1 : a ≠ b := fun e => by rw [e] at hab; omega
    have hne2 : b ≠ d := fun e => by rw [e] at hbd; omega
    have hne3 : a ≠ d := fun e => by rw [e] at hab; omega
    rcases c3_contains_inv_arc U ht X col a b d hne1 hne2 hne3 hc3 with
      ⟨x, y, hx, hy, hxy, hXx, hXy⟩
    rcases huniq x y hxy hXx hXy with ⟨rfl, rfl⟩
    have hp_in : p = a ∨ p = b ∨ p = d := by
      dsimp only [p]; split <;> assumption
    have hq_in : q = a ∨ q = b ∨ q = d := by
      dsimp only [q]; split <;> assumption
    rcases hp_in with hpa | hpb | hpd <;> rcases hq_in with hqa | hqb | hqd
    · exfalso; rw [hpa, hqa] at hpq_lt; omega
    · left; exact ⟨hpa.symm, hqb.symm⟩
    · right; left; exact ⟨hpa.symm, hqd.symm⟩
    · exfalso; rw [hpb, hqa] at hpq_lt; omega
    · exfalso; rw [hpb, hqb] at hpq_lt; omega
    · right; right; exact ⟨hpb.symm, hqd.symm⟩
    · exfalso; rw [hpd, hqa] at hpq_lt; omega
    · exfalso; rw [hpd, hqb] at hpq_lt; omega
    · exfalso; rw [hpd, hqd] at hpq_lt; omega
  -- Upper bound `(U.switch X).c3` by counting pairs `(a < b < d)` matching one of the 3 slots.
  have hle : (U.switch X).c3 ≤
      sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun d : Fin n =>
        (if a = p ∧ b = q ∧ q.val < d.val then 1 else 0) +
        (if a = p ∧ p.val < b.val ∧ b.val < q.val ∧ d = q then 1 else 0) +
        (if a.val < p.val ∧ b = p ∧ d = q then 1 else 0)))) := by
    unfold c3
    refine sumFin_le_of_le fun a => sumFin_le_of_le fun b => sumFin_le_of_le fun d => ?_
    by_cases hord : a.val < b.val ∧ b.val < d.val
    · rw [ite_pos hord]
      by_cases h3 : (U.switch X).isC3 a b d = true
      · rw [ite_pos h3]
        rcases hcontains a b d hord.1 hord.2 h3 with ⟨ha, hb⟩ | ⟨ha, hd⟩ | ⟨hb, hd⟩
        · have h1 : (if a = p ∧ b = q ∧ q.val < d.val then 1 else 0) = 1 :=
            ite_pos ⟨ha, hb, by rw [← hb]; exact hord.2⟩
          omega
        · have h2 : (if a = p ∧ p.val < b.val ∧ b.val < q.val ∧ d = q then 1 else 0) = 1 :=
            ite_pos ⟨ha, by rw [← ha]; exact hord.1, by rw [← hd]; exact hord.2, hd⟩
          omega
        · have h3' : (if a.val < p.val ∧ b = p ∧ d = q then 1 else 0) = 1 :=
            ite_pos ⟨by rw [← hb]; exact hord.1, hb, hd⟩
          omega
      · rw [ite_neg h3]; omega
    · rw [ite_neg hord]; omega
  -- Evaluate the three triple sums cleanly: each collapses to a single `sumFin` over `w`.
  have hsum_split :
      sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun d : Fin n =>
        (if a = p ∧ b = q ∧ q.val < d.val then 1 else 0) +
        (if a = p ∧ p.val < b.val ∧ b.val < q.val ∧ d = q then 1 else 0) +
        (if a.val < p.val ∧ b = p ∧ d = q then 1 else 0)))) =
      sumFin (fun d : Fin n => if q.val < d.val then 1 else 0) +
      sumFin (fun b : Fin n => if p.val < b.val ∧ b.val < q.val then 1 else 0) +
      sumFin (fun a : Fin n => if a.val < p.val then 1 else 0) := by
    have hadd3 : ∀ f g h : Fin n → Fin n → Fin n → Nat,
        sumFin (fun a => sumFin (fun b => sumFin (fun d => f a b d + g a b d + h a b d))) =
        sumFin (fun a => sumFin (fun b => sumFin (fun d => f a b d))) +
        sumFin (fun a => sumFin (fun b => sumFin (fun d => g a b d))) +
        sumFin (fun a => sumFin (fun b => sumFin (fun d => h a b d))) := by
      intro f g h
      have h1 : ∀ x y : Fin n → Fin n → Fin n → Nat,
          sumFin (fun a => sumFin (fun b => sumFin (fun d => x a b d + y a b d))) =
          sumFin (fun a => sumFin (fun b => sumFin (fun d => x a b d))) +
          sumFin (fun a => sumFin (fun b => sumFin (fun d => y a b d))) := by
        intro x y
        rw [← sumFin_add]; refine sumFin_congr fun a => ?_
        rw [← sumFin_add]; refine sumFin_congr fun b => ?_
        rw [← sumFin_add]
      rw [h1, h1]
    rw [hadd3]
    have hmul_pt : ∀ (x0 : Fin n) (c : Nat), sumFin (fun x : Fin n => if x = x0 then c else 0) = c := by
      intro x0 c
      have hc : ∀ x : Fin n, (if x = x0 then c else 0) = (if x = x0 then 1 else 0) * c := by
        intro x; split <;> simp
      rw [sumFin_congr hc, sumFin_mul_right, sumFin_indicator_single x0, Nat.one_mul]
    have hS1 : sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun d : Fin n =>
        if a = p ∧ b = q ∧ q.val < d.val then 1 else 0))) =
        sumFin (fun d : Fin n => if q.val < d.val then 1 else 0) := by
      have h1 : ∀ a : Fin n, sumFin (fun b : Fin n => sumFin (fun d : Fin n =>
          if a = p ∧ b = q ∧ q.val < d.val then 1 else 0)) =
          if a = p then sumFin (fun d : Fin n => if q.val < d.val then 1 else 0) else 0 := by
        intro a
        by_cases ha : a = p
        · rw [ite_pos ha]
          have h2 : ∀ b : Fin n, sumFin (fun d : Fin n =>
              if a = p ∧ b = q ∧ q.val < d.val then 1 else 0) =
              if b = q then sumFin (fun d : Fin n => if q.val < d.val then 1 else 0) else 0 := by
            intro b
            by_cases hb : b = q
            · rw [ite_pos hb]; refine sumFin_congr fun d => by simp [ha, hb]
            · rw [ite_neg hb]
              rw [sumFin_congr fun d => ite_neg (fun h => hb h.2.1), sumFin_zero]
          rw [sumFin_congr h2]
          exact hmul_pt q _
        · rw [ite_neg ha]
          rw [sumFin_congr fun b => by rw [sumFin_congr fun d => ite_neg (fun h => ha h.1), sumFin_zero], sumFin_zero]
      rw [sumFin_congr h1]
      exact hmul_pt p _
    have hS2 : sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun d : Fin n =>
        if a = p ∧ p.val < b.val ∧ b.val < q.val ∧ d = q then 1 else 0))) =
        sumFin (fun b : Fin n => if p.val < b.val ∧ b.val < q.val then 1 else 0) := by
      have h1 : ∀ a : Fin n, sumFin (fun b : Fin n => sumFin (fun d : Fin n =>
          if a = p ∧ p.val < b.val ∧ b.val < q.val ∧ d = q then 1 else 0)) =
          if a = p then sumFin (fun b : Fin n => if p.val < b.val ∧ b.val < q.val then 1 else 0) else 0 := by
        intro a
        by_cases ha : a = p
        · rw [ite_pos ha]
          refine sumFin_congr fun b => ?_
          by_cases hb : p.val < b.val ∧ b.val < q.val
          · rw [ite_pos hb]
            have hd_eq : ∀ d : Fin n,
                (if a = p ∧ p.val < b.val ∧ b.val < q.val ∧ d = q then 1 else 0) =
                (if d = q then 1 else 0) := by
              intro d
              by_cases hd : d = q
              · rw [ite_pos ⟨ha, hb.1, hb.2, hd⟩, ite_pos hd]
              · rw [ite_neg (fun h => hd h.2.2.2), ite_neg hd]
            rw [sumFin_congr hd_eq, sumFin_indicator_single q]
          · rw [ite_neg hb]
            rw [sumFin_congr fun d => ite_neg (fun h => hb ⟨h.2.1, h.2.2.1⟩), sumFin_zero]
        · rw [ite_neg ha]
          rw [sumFin_congr fun b => by rw [sumFin_congr fun d => ite_neg (fun h => ha h.1), sumFin_zero], sumFin_zero]
      rw [sumFin_congr h1]
      exact hmul_pt p _
    have hS3 : sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun d : Fin n =>
        if a.val < p.val ∧ b = p ∧ d = q then 1 else 0))) =
        sumFin (fun a : Fin n => if a.val < p.val then 1 else 0) := by
      refine sumFin_congr fun a => ?_
      by_cases ha : a.val < p.val
      · rw [ite_pos ha]
        have h2 : ∀ b : Fin n, sumFin (fun d : Fin n =>
            if a.val < p.val ∧ b = p ∧ d = q then 1 else 0) =
            if b = p then 1 else 0 := by
          intro b
          by_cases hb : b = p
          · rw [ite_pos hb]
            have hd_eq : ∀ d : Fin n,
                (if a.val < p.val ∧ b = p ∧ d = q then 1 else 0) =
                (if d = q then 1 else 0) := by
              intro d
              by_cases hd : d = q
              · rw [ite_pos ⟨ha, hb, hd⟩, ite_pos hd]
              · rw [ite_neg (fun h => hd h.2.2), ite_neg hd]
            rw [sumFin_congr hd_eq, sumFin_indicator_single q]
          · rw [ite_neg hb]
            rw [sumFin_congr fun d => ite_neg (fun h => hb h.2.1), sumFin_zero]
        rw [sumFin_congr h2, sumFin_indicator_single p]
      · rw [ite_neg ha]
        rw [sumFin_congr fun b => by rw [sumFin_congr fun d => ite_neg (fun h => ha h.1), sumFin_zero], sumFin_zero]
    rw [hS1, hS2, hS3]
  have hcombine :
      sumFin (fun w : Fin n => if q.val < w.val then 1 else 0) +
      sumFin (fun w : Fin n => if p.val < w.val ∧ w.val < q.val then 1 else 0) +
      sumFin (fun w : Fin n => if w.val < p.val then 1 else 0) =
      sumFin (fun w : Fin n => if w ≠ p ∧ w ≠ q then 1 else 0) := by
    rw [← sumFin_add, ← sumFin_add]
    refine sumFin_congr fun w => ?_
    by_cases h1 : q.val < w.val
    · have hne1 : w ≠ p := fun e => by rw [e] at h1; omega
      have hne2 : w ≠ q := fun e => by rw [e] at h1; omega
      have h2 : ¬(p.val < w.val ∧ w.val < q.val) := by omega
      have h3 : ¬(w.val < p.val) := by omega
      rw [ite_pos h1, ite_neg h2, ite_neg h3, ite_pos ⟨hne1, hne2⟩]
    · by_cases h2 : p.val < w.val ∧ w.val < q.val
      · have hne1 : w ≠ p := fun e => by rw [e] at h2; omega
        have hne2 : w ≠ q := fun e => by rw [e] at h2; omega
        have h3 : ¬(w.val < p.val) := by omega
        rw [ite_neg h1, ite_pos h2, ite_neg h3, ite_pos ⟨hne1, hne2⟩]
      · by_cases h3 : w.val < p.val
        · have hne1 : w ≠ p := fun e => by rw [e] at h3; omega
          have hne2 : w ≠ q := fun e => by rw [e] at h3; omega
          rw [ite_neg h1, ite_neg h2, ite_pos h3, ite_pos ⟨hne1, hne2⟩]
        · have hne : ¬(w ≠ p ∧ w ≠ q) := by
            intro ⟨hwp, hwq⟩
            have : w.val ≠ p.val := fun e => hwp (Fin.ext e)
            have : w.val ≠ q.val := fun e => hwq (Fin.ext e)
            omega
          rw [ite_neg h1, ite_neg h2, ite_neg h3, ite_neg hne]
  rw [hsum_split, hcombine, sumFin_indicator_ne_two p q hpq_ne] at hle
  exact hle

/-! ### Core Lemma 2: `invCount U X (!col) = 1 → n - 2 ≤ invCount U X col` -/

theorem invCount_ge_sub_two_of_invCount_neg_eq_one {n : Nat} (U : Tournament n)
    (X : Fin n → Bool) (col : Bool) (hinv : invCount U X (!col) = 1) :
    n - 2 ≤ invCount U X col := by
  rcases exists_unique_inv_arc U X (!col) hinv with ⟨u0, v0, huv0, hXu0, hXv0, huniq⟩
  have huv_ne : u0 ≠ v0 := fun e => by rw [e, U.irrefl v0] at huv0; exact Bool.noConfusion huv0
  have hXv0' : X v0 = col := by cases col <;> simp_all
  -- For every `w ∉ {u0, v0}`:
  -- if `X w = col`, then `U.adj w u0 = true` (else `(u0, w)` is a second `(!col, col)`-arc);
  -- if `X w = !col`, then `U.adj v0 w = true` (else `(w, v0)` is a second `(!col, col)`-arc).
  have hstep : ∀ w : Fin n, w ≠ u0 → w ≠ v0 →
      (if U.adj w u0 = true ∧ X w = col ∧ X u0 = !col then 1 else 0) +
      (if U.adj v0 w = true ∧ X v0 = col ∧ X w = !col then 1 else 0) ≥ 1 := by
    intro w hwu hwv
    by_cases hXw : X w = col
    · have hwu_adj : U.adj w u0 = true := by
        rcases adj_total U w u0 hwu with h1 | h2
        · exact h1
        · exfalso
          have hXv : X w = !(!col) := by cases col <;> simp_all
          have heq := (huniq u0 w h2 hXu0 hXv).2
          exact hwv heq
      rw [ite_pos ⟨hwu_adj, hXw, hXu0⟩]; omega
    · have hXw' : X w = !col := by cases h1 : X w <;> cases col <;> simp_all
      have hvw_adj : U.adj v0 w = true := by
        rcases adj_total U v0 w hwv.symm with h1 | h2
        · exact h1
        · exfalso
          have heq := (huniq w v0 h2 hXw' hXv0).1
          exact hwu heq
      have h2' : (if U.adj v0 w = true ∧ X v0 = col ∧ X w = !col then 1 else 0) = 1 := ite_pos ⟨hvw_adj, hXv0', hXw'⟩
      omega
  -- Sum over `w ∉ {u0, v0}`: `(w, u0)` arcs have `x ≠ v0`, `(v0, w)` arcs have `x = v0`,
  -- so they sit in completely disjoint rows of `invCount U X col`!
  have hrow_v0 :
      sumFin (fun w : Fin n => if w ≠ u0 ∧ w ≠ v0 then
        if U.adj v0 w = true ∧ X v0 = col ∧ X w = !col then 1 else 0 else 0) ≤
      sumFin (fun y : Fin n => if U.adj v0 y = true ∧ X v0 = col ∧ X y = !col then 1 else 0) := by
    refine sumFin_le_of_le fun w => by split <;> omega
  have hrow_other :
      sumFin (fun w : Fin n => if w ≠ u0 ∧ w ≠ v0 then
        if U.adj w u0 = true ∧ X w = col ∧ X u0 = !col then 1 else 0 else 0) ≤
      sumFin (fun x : Fin n => if x ≠ v0 then
        sumFin (fun y : Fin n => if U.adj x y = true ∧ X x = col ∧ X y = !col then 1 else 0) else 0) := by
    refine sumFin_le_of_le fun w => ?_
    by_cases hw : w ≠ u0 ∧ w ≠ v0
    · rw [ite_pos hw, ite_pos hw.2]
      exact sumFin_ge_of_elem
        (fun y : Fin n => if U.adj w y = true ∧ X w = col ∧ X y = !col then 1 else 0) u0
    · rw [ite_neg hw]; omega
  have hinv_split :
      sumFin (fun x : Fin n => if x ≠ v0 then
        sumFin (fun y : Fin n => if U.adj x y = true ∧ X x = col ∧ X y = !col then 1 else 0) else 0) +
      sumFin (fun y : Fin n => if U.adj v0 y = true ∧ X v0 = col ∧ X y = !col then 1 else 0) =
      invCount U X col := by
    unfold invCount
    let F : Fin n → Nat := fun x => sumFin (fun y : Fin n =>
      if U.adj x y = true ∧ X x = col ∧ X y = !col then 1 else 0)
    have hFv0 : F v0 = sumFin (fun x : Fin n => if x = v0 then F x else 0) := by
      have h1 : ∀ x : Fin n, (if x = v0 then F x else 0) = (if x = v0 then 1 else 0) * F v0 := by
        intro x
        by_cases hx : x = v0
        · rw [ite_pos hx, ite_pos hx, hx, Nat.one_mul]
        · rw [ite_neg hx, ite_neg hx, Nat.zero_mul]
      rw [sumFin_congr h1]
      rw [sumFin_mul_right, sumFin_indicator_single v0, Nat.one_mul]
    change sumFin (fun x => if x ≠ v0 then F x else 0) + F v0 = sumFin F
    rw [hFv0, ← sumFin_add]
    refine sumFin_congr fun x => by by_cases hx : x = v0 <;> simp [hx]
  have hsum_lb : n - 2 ≤
      sumFin (fun w : Fin n => if w ≠ u0 ∧ w ≠ v0 then
        if U.adj w u0 = true ∧ X w = col ∧ X u0 = !col then 1 else 0 else 0) +
      sumFin (fun w : Fin n => if w ≠ u0 ∧ w ≠ v0 then
        if U.adj v0 w = true ∧ X v0 = col ∧ X w = !col then 1 else 0 else 0) := by
    rw [← sumFin_add, ← sumFin_indicator_ne_two u0 v0 huv_ne]
    refine sumFin_le_of_le fun w => ?_
    by_cases hw : w ≠ u0 ∧ w ≠ v0
    · rw [ite_pos hw, ite_pos hw, ite_pos hw]
      exact hstep w hw.1 hw.2
    · rw [ite_neg hw, ite_neg hw, ite_neg hw]; exact Nat.le_refl 0
  omega

/-! ### Core Lemma 3: Boundary mask has `invCount U X col ≥ n - 2` -/

theorem invCount_ge_sub_two_of_boundary_mask {n : Nat} (U : Tournament n)
    (X : Fin n → Bool) (s u0 : Fin n) (hu0s : u0 ≠ s)
    (hs : ∀ w, w ≠ s → U.adj w s = true)
    (hu0 : ∀ w, w ≠ u0 → U.adj u0 w = true)
    (hXeq : X u0 = X s) (hXmid : ∀ w, w ≠ u0 → w ≠ s → X w = !X s)
    (col : Bool) :
    n - 2 ≤ invCount U X col := by
  by_cases hc : col = X s
  · subst hc
    -- Every `w ∉ {u0, s}` gives `(u0, w)` in row `u0`
    have h1 : n - 2 ≤ sumFin (fun w : Fin n =>
        if U.adj u0 w = true ∧ X u0 = X s ∧ X w = !X s then 1 else 0) := by
      rw [← sumFin_indicator_ne_two u0 s hu0s]
      refine sumFin_le_of_le fun w => ?_
      by_cases hw : w ≠ u0 ∧ w ≠ s
      · rw [ite_pos hw, ite_pos ⟨hu0 w hw.1, hXeq, hXmid w hw.1 hw.2⟩]; exact Nat.le_refl 1
      · rw [ite_neg hw]; omega
    have h2 := sumFin_ge_of_elem
      (fun x : Fin n => sumFin (fun y : Fin n =>
        if U.adj x y = true ∧ X x = X s ∧ X y = !X s then 1 else 0)) u0
    unfold invCount; omega
  · have hc' : col = !X s := by cases col <;> cases h : X s <;> simp_all
    subst hc'
    have hXsn : X s = !(!X s) := by cases X s <;> rfl
    -- Every `w ∉ {u0, s}` gives `(w, s)` in column `s`
    have h1 : n - 2 ≤ invCount U X (!X s) := by
      rw [← sumFin_indicator_ne_two u0 s hu0s]
      unfold invCount
      refine sumFin_le_of_le fun w => ?_
      by_cases hw : w ≠ u0 ∧ w ≠ s
      · rw [ite_pos hw]
        have hws := sumFin_ge_of_elem
          (fun y : Fin n => if U.adj w y = true ∧ X w = !X s ∧ X y = !(!X s) then 1 else 0) s
        rw [ite_pos ⟨hs w hw.2, hXmid w hw.1 hw.2, hXsn⟩] at hws
        exact hws
      · rw [ite_neg hw]; omega
    exact h1

/-! ### Theorem 3(a): Second Alternating-Triple Gap for Transitive Switching Classes (`m ≥ 5`) -/

/-- Helper: When `(U.switch X).c3 = 0` on transitive `U` of size `n`, either `invCount U X c = 0`,
    or every `c`-vertex beats every `!c`-vertex in `U` so `invCount U X c = a * b` with `a + b = n`. -/
private theorem invCount_product_of_c3_zero {n : Nat} (U : Tournament n) (ht : U.IsTransitive)
    (X : Fin n → Bool) (c : Bool) (hc3 : (U.switch X).c3 = 0) :
    invCount U X c = 0 ∨
    invCount U X c = n - 1 ∨
    2 * (n - 2) ≤ invCount U X c := by
  by_cases hinv0 : invCount U X c = 0
  · exact Or.inl hinv0
  · have hinv_pos : 0 < invCount U X c := by omega
    unfold invCount at hinv_pos
    rcases exists_of_sumFin_pos hinv_pos with ⟨u0, hu0⟩
    rcases exists_of_sumFin_pos hu0 with ⟨v0, hv0⟩
    have h0 : U.adj u0 v0 = true ∧ X u0 = c ∧ X v0 = !c := by
      by_cases hc0 : U.adj u0 v0 = true ∧ X u0 = c ∧ X v0 = !c
      · exact hc0
      · rw [ite_neg hc0] at hv0; exact absurd hv0 (Nat.lt_irrefl 0)
    have hno_c3 : ∀ p q r : Fin n,
        U.adj p q = true → U.adj q r = true → U.adj p r = true →
        ¬(X p = X r ∧ X q ≠ X p) := by
      intro p q r hpq hqr hpr ⟨hprX, hqpX⟩
      have hch : (U.switch X).isC3 p q r = true := by
        rw [isC3_switch_of_chain U X p q r hpq hqr hpr]
        cases hp : X p <;> cases hq : X q <;> cases hr : X r <;>
          rw [hp, hr] at hprX <;> rw [hp, hq] at hqpX <;>
          first | rfl | exact Bool.noConfusion hprX | exact absurd rfl hqpX
      have htr := (c3_eq_zero_iff_isTransitive (U.switch X)).mp hc3
      unfold isC3 at hch
      rcases Bool.or_eq_true_iff.mp hch with h1 | h2
      · rcases Bool.and_eq_true_iff.mp h1 with ⟨h12, hrp⟩
        rcases Bool.and_eq_true_iff.mp h12 with ⟨hpq', hqr'⟩
        have hpr' := htr p q r hpq' hqr'
        have hne : p ≠ r := fun e => by rw [e, U.irrefl r] at hpr; exact Bool.noConfusion hpr
        have hanti := (U.switch X).antisymm p r hne
        rw [hpr', hrp] at hanti; exact Bool.noConfusion hanti
      · rcases Bool.and_eq_true_iff.mp h2 with ⟨h12, hpr'⟩
        rcases Bool.and_eq_true_iff.mp h12 with ⟨hqp', hrq'⟩
        have hrp' := htr r q p hrq' hqp'
        have hne : p ≠ r := fun e => by rw [e, U.irrefl r] at hpr; exact Bool.noConfusion hpr
        have hanti := (U.switch X).antisymm p r hne
        rw [hpr', hrp'] at hanti; exact Bool.noConfusion hanti
    have hall : ∀ u v : Fin n, X u = c → X v = !c → U.adj u v = true := by
      intro u v hXu hXv
      have huv_ne : u ≠ v := fun e => by rw [e, hXv] at hXu; cases c <;> exact Bool.noConfusion hXu
      rcases adj_total U u v huv_ne with h | hvu
      · exact h
      · exfalso
        have hne_c : !c ≠ c := by cases c <;> decide
        by_cases hu_eq : u = u0
        · subst hu_eq
          exact hno_c3 v u v0 hvu h0.1 (ht v u v0 hvu h0.1)
            ⟨by simp_all, by simp_all⟩
        · by_cases hv_eq : v = v0
          · subst hv_eq
            exact hno_c3 u0 v u h0.1 hvu (ht u0 v u h0.1 hvu)
              ⟨by simp_all, by simp_all⟩
          · have huv0 : U.adj u v0 = true := by
              have hne : u ≠ v0 := fun e => by rw [e, h0.2.2] at hXu; cases c <;> exact Bool.noConfusion hXu
              rcases adj_total U u v0 hne with h1 | h2
              · exact h1
              · exfalso
                exact hno_c3 u0 v0 u h0.1 h2 (ht u0 v0 u h0.1 h2)
                  ⟨by simp_all, by simp_all⟩
            have hvu0 : U.adj v u0 = true := by
              have hne : v ≠ u0 := fun e => by rw [e, h0.2.1] at hXv; cases c <;> exact Bool.noConfusion hXv
              rcases adj_total U v u0 hne with h1 | h2
              · exact h1
              · exfalso
                exact hno_c3 u0 v u h2 hvu (ht u0 v u h2 hvu)
                  ⟨by simp_all, by simp_all⟩
            exact hno_c3 v u0 v0 hvu0 h0.1 (ht v u0 v0 hvu0 h0.1)
              ⟨by simp_all, by simp_all⟩
    -- Compute `invCount U X c = a * b` where `a = #{X = c}`, `b = #{X = !c}`, `a + b = n`.
    let a := sumFin (fun u : Fin n => if X u = c then 1 else 0)
    let b := sumFin (fun v : Fin n => if X v = !c then 1 else 0)
    have hab_sum : a + b = n := by
      dsimp only [a, b]
      rw [← sumFin_add]
      have h1 : ∀ u : Fin n, (if X u = c then 1 else 0) + (if X u = !c then 1 else 0) = 1 := by
        intro u; cases X u <;> cases c <;> rfl
      rw [sumFin_congr h1, sumFin_const_one]
    have hinv_eq_ab : invCount U X c = a * b := by
      unfold invCount
      have hrow : ∀ u : Fin n,
          sumFin (fun v : Fin n => if U.adj u v = true ∧ X u = c ∧ X v = !c then 1 else 0) =
          (if X u = c then 1 else 0) * b := by
        intro u
        by_cases hXu : X u = c
        · rw [ite_pos hXu, Nat.one_mul]
          dsimp only [b]
          refine sumFin_congr fun v => ?_
          by_cases hXv : X v = !c
          · rw [ite_pos ⟨hall u v hXu hXv, hXu, hXv⟩, ite_pos hXv]
          · rw [ite_neg (fun h => hXv h.2.2), ite_neg hXv]
        · rw [ite_neg hXu, Nat.zero_mul]
          rw [sumFin_congr fun v => ite_neg (fun h => hXu h.2.1), sumFin_zero]
      rw [sumFin_congr hrow]
      exact sumFin_mul_right (fun u => if X u = c then 1 else 0) b
    have ha_pos : 1 ≤ a := by
      have h1 := sumFin_ge_of_elem (fun u : Fin n => if X u = c then 1 else 0) u0
      rw [ite_pos h0.2.1] at h1; exact h1
    have hb_pos : 1 ≤ b := by
      have h1 := sumFin_ge_of_elem (fun v : Fin n => if X v = !c then 1 else 0) v0
      rw [ite_pos h0.2.2] at h1; exact h1
    by_cases ha1 : a = 1
    · right; left; rw [hinv_eq_ab, ha1, Nat.one_mul]; omega
    · by_cases hb1 : b = 1
      · right; left; rw [hinv_eq_ab, hb1, Nat.mul_one]; omega
      · right; right
        have ha2 : 2 ≤ a := by omega
        have hb2 : 2 ≤ b := by omega
        have hmul : 2 * (a + b - 2) ≤ a * b := by
          have h1 : (a - 2) * (b - 2) ≥ 0 := Nat.zero_le _
          have h2 : a * b = (a - 2) * (b - 2) + 2 * a + 2 * b - 4 := by
            have ha_eq : a = (a - 2) + 2 := by omega
            have hb_eq : b = (b - 2) + 2 := by omega
            conv => lhs; rw [ha_eq, hb_eq]
            have hdist : ((a - 2) + 2) * ((b - 2) + 2) =
                (a - 2) * (b - 2) + 2 * (a - 2) + 2 * (b - 2) + 4 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
              omega
            rw [hdist]; omega
          omega
        rw [hinv_eq_ab, ← hab_sum]; exact hmul

/-- **Theorem 3(a) (Second Alternating-Triple Gap)**:
    For every `m ≥ 5`, every transitive `m`-vertex tournament `U`, and every mask `X`,
    `(U.switch X).c3 ∈ {0, m - 2} ∪ [2*(m - 3), ∞)`. -/
theorem c3_switch_transitive_second_gap :
    ∀ (m : Nat), 5 ≤ m → ∀ (U : Tournament m), U.IsTransitive →
    ∀ (X : Fin m → Bool),
      (U.switch X).c3 = 0 ∨ (U.switch X).c3 = m - 2 ∨ 2 * (m - 3) ≤ (U.switch X).c3 := by
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
    intro U ht X
    have hn4 : 4 ≤ n := by omega
    rcases exists_sink_of_isTransitive U ht with ⟨s, hs⟩
    let U' := U.deleteAt s
    let X' : Fin n → Bool := fun i => X (embedSkip s i)
    have ht' : U'.IsTransitive := deleteAt_isTransitive U ht s
    have hdecomp := c3_switch_sink_decomp U ht X s hs
    have hdecomp' : (U.switch X).c3 = (U'.switch X').c3 + invCount U' X' (X s) := hdecomp
    by_cases hc3' : (U'.switch X').c3 = 0
    · -- Case 1: `(U'.switch X').c3 = 0`
      rcases invCount_product_of_c3_zero U' ht' X' (X s) hc3' with h0 | h1 | h2
      · left; omega
      · right; left; omega
      · right; right; omega
    · -- Case 2: `(U'.switch X').c3 > 0`
      have hc3'_pos : 0 < (U'.switch X').c3 := by omega
      have hlb' : n - 2 ≤ (U'.switch X').c3 := c3_switch_transitive_ge U' ht' X' hc3'_pos
      have hinv_pos : 0 < invCount U' X' (X s) := invCount_pos_of_c3_pos U' ht' X' hc3'_pos (X s)
      by_cases heq' : (U'.switch X').c3 = n - 2
      · -- Subcase 2a: `(U'.switch X').c3 = n - 2`
        by_cases hinv1 : invCount U' X' (X s) = 1
        · right; left; omega
        · -- `invCount U' X' (X s) ≥ 2`: apply `transitive_switch_c3_eq_dichotomy` to `(U', X')`
          rcases transitive_switch_c3_eq_dichotomy hn4 U' ht' X' heq' with hf | htr | hbd
          · -- `invCount U' X' false = 1`
            cases hXs : X s
            · rw [hXs] at hinv1; exact absurd hf hinv1
            · have hneg : invCount U' X' (!true) = 1 := hf
              have hge := invCount_ge_sub_two_of_invCount_neg_eq_one U' X' true hneg
              rw [hXs] at hdecomp'; right; right; omega
          · -- `invCount U' X' true = 1`
            cases hXs : X s
            · have hneg : invCount U' X' (!false) = 1 := htr
              have hge := invCount_ge_sub_two_of_invCount_neg_eq_one U' X' false hneg
              rw [hXs] at hdecomp'; right; right; omega
            · rw [hXs] at hinv1; exact absurd htr hinv1
          · -- Boundary mask on `U'`
            rcases hbd with ⟨s', u0', hu0s', hs', hu0', hXeq', hXmid'⟩
            have hge := invCount_ge_sub_two_of_boundary_mask U' X' s' u0' hu0s' hs' hu0' hXeq' hXmid' (X s)
            right; right; omega
      · -- Subcase 2b: `(U'.switch X').c3 > n - 2`
        have hinv_ge2 : 2 ≤ invCount U' X' (X s) := by
          by_cases h1 : invCount U' X' (X s) = 1
          · have hle := c3_le_sub_two_of_invCount_eq_one U' ht' X' (X s) h1
            omega
          · omega
        by_cases hn5 : 5 ≤ n
        · rcases ih hn5 U' ht' X' with h0 | h1 | h2
          · exact absurd h0 hc3'
          · exact absurd h1 heq'
          · right; right; omega
        · -- `n = 4`, so `n - 2 = 2`, `(U'.switch X').c3 ≥ 3`, `invCount ≥ 2`, sum ≥ 5 ≥ 4 = 2*(5-3)
          right; right; omega

/-! ### Theorem 3(b): Unique-`C_3` Switching-Class Gap (`m ≥ 5`) -/

/-- Helper: Extract a 3-cycle `{p, q, r}` from `T.c3 > 0`. -/
private theorem exists_c3_of_c3_pos {m : Nat} (T : Tournament m) (h : 0 < T.c3) :
    ∃ p q r : Fin m, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧
      T.adj p q = true ∧ T.adj q r = true ∧ T.adj r p = true := by
  unfold c3 at h
  rcases exists_of_sumFin_pos h with ⟨a, ha⟩
  rcases exists_of_sumFin_pos ha with ⟨b, hb⟩
  rcases exists_of_sumFin_pos hb with ⟨c, hc⟩
  have hord : a.val < b.val ∧ b.val < c.val := by
    by_cases ho : a.val < b.val ∧ b.val < c.val
    · exact ho
    · rw [ite_neg ho] at hc; exact absurd hc (Nat.lt_irrefl 0)
  rw [ite_pos hord] at hc
  have h3 : T.isC3 a b c = true := by
    by_cases h3' : T.isC3 a b c = true
    · exact h3'
    · rw [ite_neg h3'] at hc; exact absurd hc (Nat.lt_irrefl 0)
  have hab : a ≠ b := fun e => by rw [e] at hord; omega
  have hbc : b ≠ c := fun e => by rw [e] at hord; omega
  have hac : a ≠ c := fun e => by rw [e] at hord; omega
  unfold isC3 at h3
  rcases Bool.or_eq_true_iff.mp h3 with h1 | h2
  · rcases Bool.and_eq_true_iff.mp h1 with ⟨h12, hca⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨hab', hbc'⟩
    exact ⟨a, b, c, hab, hbc, hac, hab', hbc', hca⟩
  · rcases Bool.and_eq_true_iff.mp h2 with ⟨h12, hac'⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨hba', hcb'⟩
    exact ⟨a, c, b, hac, hbc.symm, hab, hac', hcb', hba'⟩

/-- Helper: If `T.isC3 a b c = true` for distinct `a, b, c`, then their sorted triple contributes 1 to `T.c3`. -/
private theorem c3_ge_two_of_two_distinct_triples {m : Nat} (T : Tournament m)
    (a1 b1 c1 a2 b2 c2 : Fin m)
    (h1 : a1.val < b1.val ∧ b1.val < c1.val) (hc1 : T.isC3 a1 b1 c1 = true)
    (h2 : a2.val < b2.val ∧ b2.val < c2.val) (hc2 : T.isC3 a2 b2 c2 = true)
    (hne : ¬(a1 = a2 ∧ b1 = b2 ∧ c1 = c2)) :
    2 ≤ T.c3 := by
  unfold c3
  let F : Fin m → Fin m → Fin m → Nat := fun a b c =>
    if a.val < b.val ∧ b.val < c.val then if T.isC3 a b c then 1 else 0 else 0
  change 2 ≤ sumFin (fun a => sumFin (fun b => sumFin (fun c => F a b c)))
  have hF1 : F a1 b1 c1 = 1 := by dsimp only [F]; rw [ite_pos h1, ite_pos hc1]
  have hF2 : F a2 b2 c2 = 1 := by dsimp only [F]; rw [ite_pos h2, ite_pos hc2]
  by_cases ha : a1 ≠ a2
  · have hA1 : 1 ≤ sumFin (fun b => sumFin (fun c => F a1 b c)) := by
      have s1 := sumFin_ge_of_elem (fun c => F a1 b1 c) c1
      have s2 := sumFin_ge_of_elem (fun b => sumFin (fun c => F a1 b c)) b1
      omega
    have hA2 : 1 ≤ sumFin (fun b => sumFin (fun c => F a2 b c)) := by
      have s1 := sumFin_ge_of_elem (fun c => F a2 b2 c) c2
      have s2 := sumFin_ge_of_elem (fun b => sumFin (fun c => F a2 b c)) b2
      omega
    have hsum := sumFin_ge_two_of_ne (fun a => sumFin (fun b => sumFin (fun c => F a b c))) a1 a2 ha
    omega
  · have ha_eq : a1 = a2 := Classical.byContradiction ha
    subst ha_eq
    by_cases hb : b1 ≠ b2
    · have hB1 : 1 ≤ sumFin (fun c => F a1 b1 c) := by
        have s1 := sumFin_ge_of_elem (fun c => F a1 b1 c) c1; omega
      have hB2 : 1 ≤ sumFin (fun c => F a1 b2 c) := by
        have s1 := sumFin_ge_of_elem (fun c => F a1 b2 c) c2; omega
      have hsum := sumFin_ge_two_of_ne (fun b => sumFin (fun c => F a1 b c)) b1 b2 hb
      have hout := sumFin_ge_of_elem (fun a => sumFin (fun b => sumFin (fun c => F a b c))) a1
      omega
    · have hb_eq : b1 = b2 := Classical.byContradiction hb
      subst hb_eq
      have hc : c1 ≠ c2 := fun e => hne ⟨rfl, rfl, e⟩
      have hsum := sumFin_ge_two_of_ne (fun c => F a1 b1 c) c1 c2 hc
      have hmid := sumFin_ge_of_elem (fun b => sumFin (fun c => F a1 b c)) b1
      have hout := sumFin_ge_of_elem (fun a => sumFin (fun b => sumFin (fun c => F a b c))) a1
      omega

/-- Helper: Sort any 3 distinct `Fin m` vertices into `(a < b < c)` preserving `isC3`. -/
private theorem sort3_isC3 {m : Nat} (T : Tournament m) (x y z : Fin m)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (h3 : T.isC3 x y z = true) :
    ∃ a b c : Fin m, a.val < b.val ∧ b.val < c.val ∧ T.isC3 a b c = true ∧
      (a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z) ∧ (c = x ∨ c = y ∨ c = z) ∧
      (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) ∧ (z = a ∨ z = b ∨ z = c) := by
  have hne1 : x.val ≠ y.val := fun e => hxy (Fin.ext e)
  have hne2 : y.val ≠ z.val := fun e => hyz (Fin.ext e)
  have hne3 : x.val ≠ z.val := fun e => hxz (Fin.ext e)
  have hsym := fun u v w => T.isC3_symm_perm u v w
  by_cases h1 : x.val < y.val
  · by_cases h2 : y.val < z.val
    · exact ⟨x, y, z, h1, h2, h3, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
        Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · by_cases h3' : x.val < z.val
      · exact ⟨x, z, y, h3', by omega, (hsym x y z).2.symm.trans h3,
          Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl),
          Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
      · exact ⟨z, x, y, by omega, h1, ((hsym y z x).1.symm.trans ((hsym x y z).1.symm.trans h3)),
          Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl),
          Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl⟩
  · by_cases h2 : x.val < z.val
    · exact ⟨y, x, z, by omega, h2, ((hsym y z x).2.symm.trans ((hsym x y z).1.symm.trans h3)),
        Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl),
        Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · by_cases h3' : y.val < z.val
      · exact ⟨y, z, x, h3', by omega, (hsym x y z).1.symm.trans h3,
          Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl,
          Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨z, y, x, by omega, by omega, ((hsym x z y).1.symm.trans ((hsym x y z).2.symm.trans h3)),
          Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl,
          Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl⟩

/-- Helper: In a tournament `B` with `B.c3 = 1` and unique 3-cycle `p → q → r → p`,
    every outer vertex `w ∉ {p, q, r}` either beats all of `{p, q, r}` or loses to all of `{p, q, r}`. -/
private theorem outer_uniform_of_c3_eq_one {m : Nat} (B : Tournament m) (hc3 : B.c3 = 1)
    (p q r : Fin m) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (h1 : B.adj p q = true) (h2 : B.adj q r = true) (h3 : B.adj r p = true)
    (w : Fin m) (hwp : w ≠ p) (hwq : w ≠ q) (hwr : w ≠ r) :
    (B.adj w p = true ∧ B.adj w q = true ∧ B.adj w r = true) ∨
    (B.adj p w = true ∧ B.adj q w = true ∧ B.adj r w = true) := by
  have hC : B.isC3 p q r = true := by unfold isC3; simp [h1, h2, h3]
  rcases sort3_isC3 B p q r hpq hqr hpr hC with ⟨a1, b1, c1, hab1, hbc1, hc1, ha1, hb1, hc1', _, _, _⟩
  have hno_other : ∀ x y : Fin m, (x = p ∨ x = q ∨ x = r) → (y = p ∨ y = q ∨ y = r) →
      x ≠ y → B.isC3 w x y = true → False := by
    intro x y hx hy hxy h3w
    have hwx : w ≠ x := by rcases hx with rfl | rfl | rfl <;> assumption
    have hwy : w ≠ y := by rcases hy with rfl | rfl | rfl <;> assumption
    rcases sort3_isC3 B w x y hwx hxy hwy h3w with ⟨a2, b2, c2, hab2, hbc2, hc2, _, _, _, hw_in, _, _⟩
    have hne : ¬(a1 = a2 ∧ b1 = b2 ∧ c1 = c2) := by
      intro ⟨ea, eb, ec⟩
      subst ea; subst eb; subst ec
      rcases hw_in with rfl | rfl | rfl
      · rcases ha1 with rfl | rfl | rfl <;> contradiction
      · rcases hb1 with rfl | rfl | rfl <;> contradiction
      · rcases hc1' with rfl | rfl | rfl <;> contradiction
    have hge2 := c3_ge_two_of_two_distinct_triples B a1 b1 c1 a2 b2 c2 ⟨hab1, hbc1⟩ hc1 ⟨hab2, hbc2⟩ hc2 hne
    omega
  rcases adj_total B w p hwp with hwp1 | hpw1
  · rcases adj_total B w q hwq with hwq1 | hqw1
    · rcases adj_total B w r hwr with hwr1 | hrw1
      · exact Or.inl ⟨hwp1, hwq1, hwr1⟩
      · exfalso
        -- Wait: `w → p`, `r → w`, `r → p` is transitive! Check `w → q → r → w`!
        have h3w' : B.isC3 w q r = true := by unfold isC3; simp [hwq1, h2, hrw1]
        exact hno_other q r (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hqr h3w'
    · exfalso
      have h3w' : B.isC3 w p q = true := by unfold isC3; simp [hwp1, h1, hqw1]
      exact hno_other p q (Or.inl rfl) (Or.inr (Or.inl rfl)) hpq h3w'
  · rcases adj_total B w q hwq with hwq1 | hqw1
    · rcases adj_total B w r hwr with hwr1 | hrw1
      · exfalso
        have h3w' : B.isC3 w r p = true := by unfold isC3; simp [hwr1, h3, hpw1]
        exact hno_other r p (Or.inr (Or.inr rfl)) (Or.inl rfl) hpr.symm h3w'
      · exfalso
        have h3w' : B.isC3 w q r = true := by unfold isC3; simp [hwq1, h2, hrw1]
        exact hno_other q r (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hqr h3w'
    · rcases adj_total B w r hwr with hwr1 | hrw1
      · exfalso
        have h3w' : B.isC3 w r p = true := by unfold isC3; simp [hwr1, h3, hpw1]
        exact hno_other r p (Or.inr (Or.inr rfl)) (Or.inl rfl) hpr.symm h3w'
      · exact Or.inr ⟨hpw1, hqw1, hrw1⟩

/-- Helper: Deleting two vertices `p, q` from `B` (`m ≥ 3`) yields a tournament on `m - 2` vertices.
    When `B.c3 = 1` with unique 3-cycle `{p, q, r}`, deleting `p` and `q` yields a transitive tournament. -/
private theorem delete_two_isTransitive {m : Nat} (B : Tournament (m + 2)) (hc3 : B.c3 = 1)
    (p q r : Fin (m + 2)) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (h1 : B.adj p q = true) (h2 : B.adj q r = true) (h3 : B.adj r p = true) :
    let B1 := B.deleteAt p
    let q' : Fin (m + 1) :=
      if h : q.val < p.val then ⟨q.val, by omega⟩ else ⟨q.val - 1, by omega⟩
    (B1.deleteAt q').IsTransitive := by
  intro B1 q'
  rw [← c3_eq_zero_iff_isTransitive]
  by_cases hpos : 0 < (B1.deleteAt q').c3
  · exfalso
    -- Any 3-cycle in `B1.deleteAt q'` embeds to a 3-cycle in `B` avoiding `p` and `q`,
    -- which is distinct from `{p, q, r}`, contradicting `B.c3 = 1`!
    rcases exists_c3_of_c3_pos (B1.deleteAt q') hpos with ⟨x, y, z, hxy, hyz, hxz, h1', h2', h3'⟩
    let emb : Fin m → Fin (m + 2) := fun i => embedSkip p (embedSkip q' i)
    have hemb_inj : ∀ i j : Fin m, emb i = emb j → i = j := by
      intro i j heq
      have h1e := embedSkip_inj p heq
      exact embedSkip_inj q' h1e
    have hemb_ne_p : ∀ i : Fin m, emb i ≠ p := fun i => embedSkip_ne p _
    have hemb_adj : ∀ i j : Fin m, (B1.deleteAt q').adj i j = B.adj (emb i) (emb j) := by
      intro i j; rfl
    have hC : B.isC3 p q r = true := by unfold isC3; simp [h1, h2, h3]
    rcases sort3_isC3 B p q r hpq hqr hpr hC with ⟨a1, b1, c1, hab1, hbc1, hc1, _, _, _, hp_in, _, _⟩
    have hC2 : B.isC3 (emb x) (emb y) (emb z) = true := by
      unfold isC3; rw [← hemb_adj x y, ← hemb_adj y z, ← hemb_adj z x]; simp [h1', h2', h3']
    have hxy' : emb x ≠ emb y := fun e => hxy (hemb_inj x y e)
    have hyz' : emb y ≠ emb z := fun e => hyz (hemb_inj y z e)
    have hxz' : emb x ≠ emb z := fun e => hxz (hemb_inj x z e)
    rcases sort3_isC3 B (emb x) (emb y) (emb z) hxy' hyz' hxz' hC2 with
      ⟨a2, b2, c2, hab2, hbc2, hc2, ha2, hb2, hc2', _, _, _⟩
    have hne : ¬(a1 = a2 ∧ b1 = b2 ∧ c1 = c2) := by
      intro ⟨ea, eb, ec⟩
      subst ea; subst eb; subst ec
      rcases hp_in with rfl | rfl | rfl
      · rcases ha2 with h | h | h <;> exact hemb_ne_p _ h.symm
      · rcases hb2 with h | h | h <;> exact hemb_ne_p _ h.symm
      · rcases hc2' with h | h | h <;> exact hemb_ne_p _ h.symm
    have hge2 := c3_ge_two_of_two_distinct_triples B a1 b1 c1 a2 b2 c2 ⟨hab1, hbc1⟩ hc1 ⟨hab2, hbc2⟩ hc2 hne
    omega
  · omega

/-- Helper: Deleting `p` and `q` strictly decreases `c3` by at least 1 when `{p, q, r}` is a 3-cycle. -/
private theorem c3_ge_one_add_delete_two {m : Nat} (T : Tournament (m + 2))
    (p q r : Fin (m + 2)) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (hC : T.isC3 p q r = true) :
    let q' : Fin (m + 1) :=
      if h : q.val < p.val then ⟨q.val, by omega⟩ else ⟨q.val - 1, by omega⟩
    1 + ((T.deleteAt p).deleteAt q').c3 ≤ T.c3 := by
  intro q'
  -- Step 1: `((T.deleteAt p).deleteAt q').c3 ≤ (T.deleteAt p).c3`
  -- Step 2: `1 + (T.deleteAt p).c3 ≤ T.c3` because `{p, q, r}` contains `p`!
  have hstep1 : ∀ {n : Nat} (U : Tournament (n + 1)) (s : Fin (n + 1)),
      (U.deleteAt s).c3 ≤ U.c3 := by
    intro n U s
    have hsplit : U.c3 =
        sumFin (fun a : Fin (n + 1) => sumFin (fun b : Fin (n + 1) => sumFin (fun c : Fin (n + 1) =>
          if a ≠ s ∧ b ≠ s ∧ c ≠ s then
            if a.val < b.val ∧ b.val < c.val then if U.isC3 a b c then 1 else 0 else 0
          else 0))) +
        sumFin (fun a : Fin (n + 1) => sumFin (fun b : Fin (n + 1) => sumFin (fun c : Fin (n + 1) =>
          if a = s ∨ b = s ∨ c = s then
            if a.val < b.val ∧ b.val < c.val then if U.isC3 a b c then 1 else 0 else 0
          else 0))) := by
      unfold c3
      have hadd3 : ∀ f g : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Nat,
          sumFin (fun a => sumFin (fun b => sumFin (fun c => f a b c))) +
          sumFin (fun a => sumFin (fun b => sumFin (fun c => g a b c))) =
          sumFin (fun a => sumFin (fun b => sumFin (fun c => f a b c + g a b c))) := by
        intro f g
        rw [← sumFin_add]; refine sumFin_congr fun a => ?_
        rw [← sumFin_add]; refine sumFin_congr fun b => ?_
        rw [← sumFin_add]
      rw [hadd3]
      refine sumFin_congr fun a => sumFin_congr fun b => sumFin_congr fun c => ?_
      by_cases h1 : a = s ∨ b = s ∨ c = s
      · have h2 : ¬(a ≠ s ∧ b ≠ s ∧ c ≠ s) := by
          intro ⟨ha, hb, hc⟩; rcases h1 with rfl | rfl | rfl <;> contradiction
        simp only [h1, h2, ↓reduceIte, Nat.zero_add]
      · have h2 : a ≠ s ∧ b ≠ s ∧ c ≠ s :=
          ⟨fun e => h1 (Or.inl e), fun e => h1 (Or.inr (Or.inl e)), fun e => h1 (Or.inr (Or.inr e))⟩
        rw [ite_pos h2, ite_neg h1]; exact (Nat.add_zero _).symm
    have havoid :
        sumFin (fun a : Fin (n + 1) => sumFin (fun b : Fin (n + 1) => sumFin (fun c : Fin (n + 1) =>
          if a ≠ s ∧ b ≠ s ∧ c ≠ s then
            if a.val < b.val ∧ b.val < c.val then if U.isC3 a b c then 1 else 0 else 0
          else 0))) = (U.deleteAt s).c3 := by
      -- Reuse `sumFin_skip` from `EqualityRigidity` via `sumFin_embedSkip`!
      unfold c3
      have hskip : ∀ (f : Fin (n + 1) → Nat), f s = 0 →
          sumFin f = sumFin (fun i : Fin n => f (embedSkip s i)) := by
        intro f hfs
        exact sumFin_eq_sumFin_embedSkip s f hfs
      rw [hskip _ (by simp [sumFin_zero])]
      refine sumFin_congr fun a => ?_
      rw [hskip _ (by simp [sumFin_zero])]
      refine sumFin_congr fun b => ?_
      rw [hskip _ (by simp)]
      refine sumFin_congr fun c => ?_
      have hne : embedSkip s a ≠ s ∧ embedSkip s b ≠ s ∧ embedSkip s c ≠ s :=
        ⟨embedSkip_ne s a, embedSkip_ne s b, embedSkip_ne s c⟩
      rw [ite_pos hne]
      have hlt1 : (embedSkip s a).val < (embedSkip s b).val ↔ a.val < b.val := embedSkip_lt_iff s a b
      have hlt2 : (embedSkip s b).val < (embedSkip s c).val ↔ b.val < c.val := embedSkip_lt_iff s b c
      by_cases hord : a.val < b.val ∧ b.val < c.val
      · rw [ite_pos ⟨hlt1.mpr hord.1, hlt2.mpr hord.2⟩, ite_pos hord]; rfl
      · have hord' : ¬((embedSkip s a).val < (embedSkip s b).val ∧ (embedSkip s b).val < (embedSkip s c).val) :=
          fun h => hord ⟨hlt1.mp h.1, hlt2.mp h.2⟩
        rw [ite_neg hord', ite_neg hord]
    rw [hsplit, havoid]; omega
  -- Now prove `1 + (T.deleteAt p).c3 ≤ T.c3` using the same split at `s = p`!
  have hstep2 : 1 + (T.deleteAt p).c3 ≤ T.c3 := by
    have hsplit : T.c3 =
        sumFin (fun a : Fin (m + 2) => sumFin (fun b : Fin (m + 2) => sumFin (fun c : Fin (m + 2) =>
          if a ≠ p ∧ b ≠ p ∧ c ≠ p then
            if a.val < b.val ∧ b.val < c.val then if T.isC3 a b c then 1 else 0 else 0
          else 0))) +
        sumFin (fun a : Fin (m + 2) => sumFin (fun b : Fin (m + 2) => sumFin (fun c : Fin (m + 2) =>
          if a = p ∨ b = p ∨ c = p then
            if a.val < b.val ∧ b.val < c.val then if T.isC3 a b c then 1 else 0 else 0
          else 0))) := by
      unfold c3
      have hadd3 : ∀ f g : Fin (m + 2) → Fin (m + 2) → Fin (m + 2) → Nat,
          sumFin (fun a => sumFin (fun b => sumFin (fun c => f a b c))) +
          sumFin (fun a => sumFin (fun b => sumFin (fun c => g a b c))) =
          sumFin (fun a => sumFin (fun b => sumFin (fun c => f a b c + g a b c))) := by
        intro f g
        rw [← sumFin_add]; refine sumFin_congr fun a => ?_
        rw [← sumFin_add]; refine sumFin_congr fun b => ?_
        rw [← sumFin_add]
      rw [hadd3]
      refine sumFin_congr fun a => sumFin_congr fun b => sumFin_congr fun c => ?_
      by_cases h1 : a = p ∨ b = p ∨ c = p
      · have h2 : ¬(a ≠ p ∧ b ≠ p ∧ c ≠ p) := by
          intro ⟨ha, hb, hc⟩; rcases h1 with rfl | rfl | rfl <;> contradiction
        simp only [h1, h2, ↓reduceIte, Nat.zero_add]
      · have h2 : a ≠ p ∧ b ≠ p ∧ c ≠ p :=
          ⟨fun e => h1 (Or.inl e), fun e => h1 (Or.inr (Or.inl e)), fun e => h1 (Or.inr (Or.inr e))⟩
        rw [ite_pos h2, ite_neg h1]; exact (Nat.add_zero _).symm
    have havoid :
        sumFin (fun a : Fin (m + 2) => sumFin (fun b : Fin (m + 2) => sumFin (fun c : Fin (m + 2) =>
          if a ≠ p ∧ b ≠ p ∧ c ≠ p then
            if a.val < b.val ∧ b.val < c.val then if T.isC3 a b c then 1 else 0 else 0
          else 0))) = (T.deleteAt p).c3 := by
      unfold c3
      rw [sumFin_eq_sumFin_embedSkip p _ (by simp [sumFin_zero])]
      refine sumFin_congr fun a => ?_
      rw [sumFin_eq_sumFin_embedSkip p _ (by simp [sumFin_zero])]
      refine sumFin_congr fun b => ?_
      rw [sumFin_eq_sumFin_embedSkip p _ (by simp)]
      refine sumFin_congr fun c => ?_
      have hne : embedSkip p a ≠ p ∧ embedSkip p b ≠ p ∧ embedSkip p c ≠ p :=
        ⟨embedSkip_ne p a, embedSkip_ne p b, embedSkip_ne p c⟩
      rw [ite_pos hne]
      have hlt1 : (embedSkip p a).val < (embedSkip p b).val ↔ a.val < b.val := embedSkip_lt_iff p a b
      have hlt2 : (embedSkip p b).val < (embedSkip p c).val ↔ b.val < c.val := embedSkip_lt_iff p b c
      by_cases hord : a.val < b.val ∧ b.val < c.val
      · rw [ite_pos ⟨hlt1.mpr hord.1, hlt2.mpr hord.2⟩, ite_pos hord]; rfl
      · have hord' : ¬((embedSkip p a).val < (embedSkip p b).val ∧ (embedSkip p b).val < (embedSkip p c).val) :=
          fun h => hord ⟨hlt1.mp h.1, hlt2.mp h.2⟩
        rw [ite_neg hord', ite_neg hord]
    rcases sort3_isC3 T p q r hpq hqr hpr hC with ⟨a1, b1, c1, hab1, hbc1, hc1, _, _, _, hp_in, _, _⟩
    have hwith_p : 1 ≤
        sumFin (fun a : Fin (m + 2) => sumFin (fun b : Fin (m + 2) => sumFin (fun c : Fin (m + 2) =>
          if a = p ∨ b = p ∨ c = p then
            if a.val < b.val ∧ b.val < c.val then if T.isC3 a b c then 1 else 0 else 0
          else 0))) := by
      have hp_or : a1 = p ∨ b1 = p ∨ c1 = p := by
        rcases hp_in with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h.symm)
      have s1 := sumFin_ge_of_elem
        (fun c : Fin (m + 2) => if a1 = p ∨ b1 = p ∨ c = p then
          if a1.val < b1.val ∧ b1.val < c.val then if T.isC3 a1 b1 c then 1 else 0 else 0 else 0) c1
      rw [ite_pos hp_or, ite_pos ⟨hab1, hbc1⟩, ite_pos hc1] at s1
      have s2 := sumFin_ge_of_elem
        (fun b : Fin (m + 2) => sumFin (fun c : Fin (m + 2) => if a1 = p ∨ b = p ∨ c = p then
          if a1.val < b.val ∧ b.val < c.val then if T.isC3 a1 b c then 1 else 0 else 0 else 0)) b1
      have s3 := sumFin_ge_of_elem
        (fun a : Fin (m + 2) => sumFin (fun b : Fin (m + 2) => sumFin (fun c : Fin (m + 2) =>
          if a = p ∨ b = p ∨ c = p then
            if a.val < b.val ∧ b.val < c.val then if T.isC3 a b c then 1 else 0 else 0 else 0))) a1
      omega
    rw [hsplit, havoid]; omega
  have h1 := hstep1 (T.deleteAt p) q'
  omega

/-- **Theorem 3(b) (Unique-`C_3` Switching-Class Gap)**:
    For every `m ≥ 5`, every tournament `B` on `m` vertices with `B.c3 = 1`, and every mask `X`,
    `(B.switch X).c3 = 1 ∨ m - 3 ≤ (B.switch X).c3`. -/
theorem c3_switch_unique_c3_gap {m : Nat} (hm : 5 ≤ m) (B : Tournament m) (hc3 : B.c3 = 1)
    (X : Fin m → Bool) :
    (B.switch X).c3 = 1 ∨ m - 3 ≤ (B.switch X).c3 := by
  have hpos : 0 < B.c3 := by omega
  rcases exists_c3_of_c3_pos B hpos with ⟨p, q, r, hpq, hqr, hpr, h1, h2, h3⟩
  have houter := outer_uniform_of_c3_eq_one B hc3 p q r hpq hqr hpr h1 h2 h3
  by_cases hconst : X p = X q ∧ X q = X r
  · -- Case 2: `X` is constant on `{p, q, r}`.
    -- Then `{p, q, r}` remains a 3-cycle in `B.switch X`!
    have hC_sw : (B.switch X).isC3 p q r = true := by
      have hprX : X p = X r := hconst.1.trans hconst.2
      unfold isC3 switch
      simp [hpq, hqr, hpr.symm, hconst.1, hconst.2, h1, h2, h3]
    -- Write `m = n + 2` (with `n ≥ 3`), delete `p` and `q` to get transitive `B'`.
    cases m with
    | zero => omega
    | succ m1 =>
      cases m1 with
      | zero => omega
      | succ n =>
        let q' : Fin (n + 1) :=
          if h : q.val < p.val then ⟨q.val, by omega⟩ else ⟨q.val - 1, by omega⟩
        let B' := (B.deleteAt p).deleteAt q'
        let X' : Fin n → Bool := fun i => X (embedSkip p (embedSkip q' i))
        have ht' : B'.IsTransitive := delete_two_isTransitive B hc3 p q r hpq hqr hpr h1 h2 h3
        have hsw_comm : ((B.switch X).deleteAt p).deleteAt q' = B'.switch X' := by
          rw [deleteAt_switch B X p, deleteAt_switch (B.deleteAt p) (fun i => X (embedSkip p i)) q']
        have hge := c3_ge_one_add_delete_two (B.switch X) p q r hpq hqr hpr hC_sw
        dsimp only at hge
        rw [hsw_comm] at hge
        by_cases hc3' : 0 < (B'.switch X').c3
        · -- By `c3_switch_transitive_ge` on `B'` (`n` vertices), `(B'.switch X').c3 ≥ n - 2`,
          -- so `(B.switch X).c3 ≥ 1 + (n - 2) = n - 1 = (n + 2) - 3`!
          have hlb := c3_switch_transitive_ge B' ht' X' hc3'
          right; omega
        · -- `(B'.switch X').c3 = 0`: show `(B.switch X).c3 = 1`!
          have hc3'_0 : (B'.switch X').c3 = 0 := by omega
          have htr_sw : (B'.switch X').IsTransitive := (c3_eq_zero_iff_isTransitive _).mp hc3'_0
          left
          -- Every 3-cycle in `B.switch X` must be `{p, q, r}`!
          rcases sort3_isC3 (B.switch X) p q r hpq hqr hpr hC_sw with
            ⟨a0, b0, c0, hab0, hbc0, hc0, ha0, hb0, hc0', hp0, hq0, hr0⟩
          have huniq_sw : ∀ a b c : Fin (n + 2), a.val < b.val → b.val < c.val →
              (B.switch X).isC3 a b c = true → a = a0 ∧ b = b0 ∧ c = c0 := by
            intro a b c hab hbc h3abc
            -- Find preimage in `Fin n` for any vertex `w ∉ {p, q}`!
            have hinv_emb : ∀ w : Fin (n + 2), w ≠ p → w ≠ q →
                ∃ i : Fin n, embedSkip p (embedSkip q' i) = w := by
              intro w hwp hwq
              have hw1 : ∃ j : Fin (n + 1), embedSkip p j = w := by
                by_cases hlt : w.val < p.val
                · refine ⟨⟨w.val, by omega⟩, Fin.ext ?_⟩
                  unfold embedSkip; simp [hlt]
                · have hgt : p.val < w.val := by
                    have : w.val ≠ p.val := fun e => hwp (Fin.ext e); omega
                  refine ⟨⟨w.val - 1, by omega⟩, Fin.ext ?_⟩
                  unfold embedSkip
                  have hnot : ¬(w.val - 1 < p.val) := by omega
                  simp [hnot]; omega
              rcases hw1 with ⟨j, hj⟩
              have hjq : j ≠ q' := by
                intro heq; subst heq
                have hq_emb : embedSkip p q' = q := by
                  dsimp only [q']
                  by_cases hlt : q.val < p.val
                  · simp only [hlt, ↓reduceDIte]; apply Fin.ext; unfold embedSkip; simp [hlt]
                  · simp only [hlt, ↓reduceDIte]; apply Fin.ext; unfold embedSkip
                    have hne : q.val ≠ p.val := fun e => hpq (Fin.ext e).symm
                    have hnot : ¬(q.val - 1 < p.val) := by omega
                    simp [hnot]; omega
                exact hwq (hj.symm.trans hq_emb)
              have hw2 : ∃ i : Fin n, embedSkip q' i = j := by
                by_cases hlt : j.val < q'.val
                · refine ⟨⟨j.val, by omega⟩, Fin.ext ?_⟩
                  unfold embedSkip; simp [hlt]
                · have hgt : q'.val < j.val := by
                    have : j.val ≠ q'.val := fun e => hjq (Fin.ext e); omega
                  refine ⟨⟨j.val - 1, by omega⟩, Fin.ext ?_⟩
                  unfold embedSkip
                  have hnot : ¬(j.val - 1 < q'.val) := by omega
                  simp [hnot]; omega
              rcases hw2 with ⟨i, hi⟩
              exact ⟨i, by rw [hi, hj]⟩
            -- Map any vertex `w` into `Fin n` by sending `p, q, r ↦ r_idx` and `w ∉ {p,q} ↦ preimage(w)`!
            rcases hinv_emb r hpr.symm hqr.symm with ⟨ir, hir⟩
            -- Notice: for any `u ∈ {p, q, r}` and `w ∉ {p, q, r}`,
            -- `(B.switch X).adj u w = (B.switch X).adj r w` and `(B.switch X).adj w u = (B.switch X).adj w r`!
            have hsame_out : ∀ u w : Fin (n + 2), (u = p ∨ u = q ∨ u = r) →
                w ≠ p → w ≠ q → w ≠ r →
                (B.switch X).adj u w = (B.switch X).adj r w ∧
                (B.switch X).adj w u = (B.switch X).adj w r := by
              intro u w hu hwp hwq hwr
              have hXu : X u = X r := by
                rcases hu with rfl | rfl | rfl
                · exact hconst.1.trans hconst.2
                · exact hconst.2
                · rfl
              have huw : u ≠ w := by rcases hu with rfl | rfl | rfl <;> exact Ne.symm ‹_›
              rcases houter w hwp hwq hwr with ⟨hwp', hwq', hwr'⟩ | ⟨hpw', hqw', hrw'⟩
              · have hwu : B.adj w u = true := by rcases hu with rfl | rfl | rfl <;> assumption
                have huw_f : B.adj u w = false := adj_false_of_rev B hwu
                have hrw_f : B.adj r w = false := adj_false_of_rev B hwr'
                unfold switch
                simp [huw, huw.symm, hwr, hwr.symm, hXu, hwu, hwr', huw_f, hrw_f]
              · have huw_t : B.adj u w = true := by rcases hu with rfl | rfl | rfl <;> assumption
                have hwu_f : B.adj w u = false := adj_false_of_rev B huw_t
                have hwr_f : B.adj w r = false := adj_false_of_rev B hrw'
                unfold switch
                simp [huw, huw.symm, hwr, hwr.symm, hXu, huw_t, hrw', hwu_f, hwr_f]
            -- Also no 3-cycle in `B.switch X` can have 2 vertices in `{p, q, r}` and 1 vertex `w ∉ {p, q, r}`!
            have hno_2_1 : ∀ u v w : Fin (n + 2),
                (u = p ∨ u = q ∨ u = r) → (v = p ∨ v = q ∨ v = r) →
                w ≠ p → w ≠ q → w ≠ r → (B.switch X).isC3 u v w = true → False := by
              intro u v w hu hv hwp hwq hwr h3uv
              have h1s := hsame_out u w hu hwp hwq hwr
              have h2s := hsame_out v w hv hwp hwq hwr
              have hrw_ne : r ≠ w := hwr.symm
              have hanti := (B.switch X).antisymm r w hrw_ne
              unfold isC3 at h3uv
              rw [h1s.1, h1s.2, h2s.1, h2s.2] at h3uv
              cases hrw : (B.switch X).adj r w <;> cases hwr' : (B.switch X).adj w r <;>
                rw [hrw, hwr'] at hanti h3uv <;> first | exact Bool.noConfusion hanti | exact Bool.noConfusion h3uv | simp at h3uv
            -- Also no 3-cycle in `B.switch X` can have ≤ 1 vertex in `{p, q, r}` (it would map to a 3-cycle in `B'.switch X'`)!
            have hno_le1 : ∀ u v w : Fin (n + 2),
                v ≠ p → v ≠ q → v ≠ r → w ≠ p → w ≠ q → w ≠ r →
                (B.switch X).isC3 u v w = true → False := by
              intro u v w hvp hvq hvr hwp hwq hwr h3uvw
              rcases hinv_emb v hvp hvq with ⟨iv, hiv⟩
              rcases hinv_emb w hwp hwq with ⟨iw, hiw⟩
              have hmap_u : ∃ iu : Fin n,
                  (B'.switch X').adj iu iv = (B.switch X).adj u v ∧
                  (B'.switch X').adj iv iu = (B.switch X).adj v u ∧
                  (B'.switch X').adj iu iw = (B.switch X).adj u w ∧
                  (B'.switch X').adj iw iu = (B.switch X).adj w u := by
                by_cases huC : u = p ∨ u = q ∨ u = r
                · refine ⟨ir, ?_, ?_, ?_, ?_⟩
                  · rw [← hsw_comm]; change (B.switch X).adj (embedSkip p (embedSkip q' ir)) (embedSkip p (embedSkip q' iv)) = _
                    rw [hir, hiv]; exact (hsame_out u v huC hvp hvq hvr).1.symm
                  · rw [← hsw_comm]; change (B.switch X).adj (embedSkip p (embedSkip q' iv)) (embedSkip p (embedSkip q' ir)) = _
                    rw [hir, hiv]; exact (hsame_out u v huC hvp hvq hvr).2.symm
                  · rw [← hsw_comm]; change (B.switch X).adj (embedSkip p (embedSkip q' ir)) (embedSkip p (embedSkip q' iw)) = _
                    rw [hir, hiw]; exact (hsame_out u w huC hwp hwq hwr).1.symm
                  · rw [← hsw_comm]; change (B.switch X).adj (embedSkip p (embedSkip q' iw)) (embedSkip p (embedSkip q' ir)) = _
                    rw [hir, hiw]; exact (hsame_out u w huC hwp hwq hwr).2.symm
                · have hup : u ≠ p := fun e => huC (Or.inl e)
                  have huq : u ≠ q := fun e => huC (Or.inr (Or.inl e))
                  rcases hinv_emb u hup huq with ⟨iu, hiu⟩
                  refine ⟨iu, ?_, ?_, ?_, ?_⟩ <;>
                    (rw [← hsw_comm]; change (B.switch X).adj _ _ = _; first | rw [hiu, hiv] | rw [hiu, hiw])
              rcases hmap_u with ⟨iu, h1u, h2u, h3u, h4u⟩
              have hvw1 : (B'.switch X').adj iv iw = (B.switch X).adj v w := by
                rw [← hsw_comm]; change (B.switch X).adj (embedSkip p (embedSkip q' iv)) (embedSkip p (embedSkip q' iw)) = _
                rw [hiv, hiw]
              have hvw2 : (B'.switch X').adj iw iv = (B.switch X).adj w v := by
                rw [← hsw_comm]; change (B.switch X).adj (embedSkip p (embedSkip q' iw)) (embedSkip p (embedSkip q' iv)) = _
                rw [hiv, hiw]
              have h3' : (B'.switch X').isC3 iu iv iw = true := by
                unfold isC3 at h3uvw ⊢
                rw [h1u, h2u, h3u, h4u, hvw1, hvw2]; exact h3uvw
              unfold isC3 at h3'
              rcases Bool.or_eq_true_iff.mp h3' with hA | hB
              · rcases Bool.and_eq_true_iff.mp hA with ⟨hA1, hwu'⟩
                rcases Bool.and_eq_true_iff.mp hA1 with ⟨huv', hvw'⟩
                have huw' := htr_sw iu iv iw huv' hvw'
                have hne : iu ≠ iw := fun e => by rw [e, (B'.switch X').irrefl iw] at huw'; exact Bool.noConfusion huw'
                have hanti := (B'.switch X').antisymm iu iw hne
                rw [huw', hwu'] at hanti; exact Bool.noConfusion hanti
              · rcases Bool.and_eq_true_iff.mp hB with ⟨hB1, huw'⟩
                rcases Bool.and_eq_true_iff.mp hB1 with ⟨hvu', hwv'⟩
                have hwu' := htr_sw iw iv iu hwv' hvu'
                have hne : iu ≠ iw := fun e => by rw [e, (B'.switch X').irrefl iw] at huw'; exact Bool.noConfusion huw'
                have hanti := (B'.switch X').antisymm iu iw hne
                rw [huw', hwu'] at hanti; exact Bool.noConfusion hanti
            -- Now show `{a, b, c} ⊆ {p, q, r}`!
            have hsym := fun x y z => (B.switch X).isC3_symm_perm x y z
            have hIn : ∀ x : Fin (n + 2), (x = a ∨ x = b ∨ x = c) → (x = p ∨ x = q ∨ x = r) := by
              intro x hx
              by_cases hxC : x = p ∨ x = q ∨ x = r
              · exact hxC
              · exfalso
                have hxp : x ≠ p := fun e => hxC (Or.inl e)
                have hxq : x ≠ q := fun e => hxC (Or.inr (Or.inl e))
                have hxr : x ≠ r := fun e => hxC (Or.inr (Or.inr e))
                -- Let `{y, z}` be the other two vertices of `{a, b, c}`
                have hcheck : ∀ y z : Fin (n + 2), (B.switch X).isC3 y z x = true → False := by
                  intro y z h3yzx
                  by_cases hyC : y = p ∨ y = q ∨ y = r
                  · by_cases hzC : z = p ∨ z = q ∨ z = r
                    · exact hno_2_1 y z x hyC hzC hxp hxq hxr h3yzx
                    · have hzp : z ≠ p := fun e => hzC (Or.inl e)
                      have hzq : z ≠ q := fun e => hzC (Or.inr (Or.inl e))
                      have hzr : z ≠ r := fun e => hzC (Or.inr (Or.inr e))
                      exact hno_le1 y z x hzp hzq hzr hxp hxq hxr h3yzx
                  · have hyp : y ≠ p := fun e => hyC (Or.inl e)
                    have hyq : y ≠ q := fun e => hyC (Or.inr (Or.inl e))
                    have hyr : y ≠ r := fun e => hyC (Or.inr (Or.inr e))
                    have h3zyx : (B.switch X).isC3 z y x = true := by
                      have hs1 := (hsym y z x).1
                      have hs2 := (hsym z x y).2
                      rw [← hs2, ← hs1]; exact h3yzx
                    exact hno_le1 z y x hyp hyq hyr hxp hxq hxr h3zyx
                rcases hx with hxa | hxb | hxc
                · subst hxa; exact hcheck b c ((hsym x b c).1.symm.trans h3abc)
                · subst hxb; exact hcheck c a ((hsym x c a).1.symm.trans ((hsym a x c).1.symm.trans h3abc))
                · subst hxc; exact hcheck a b h3abc
            have haC := hIn a (Or.inl rfl)
            have hbC := hIn b (Or.inr (Or.inl rfl))
            have hcC := hIn c (Or.inr (Or.inr rfl))
            -- Since `a < b < c` and `a0 < b0 < c0` are both strictly sorted triples of `{p, q, r}`, they are equal!
            have ha_in0 : a = a0 ∨ a = b0 ∨ a = c0 := by rcases haC with rfl | rfl | rfl <;> assumption
            have hb_in0 : b = a0 ∨ b = b0 ∨ b = c0 := by rcases hbC with rfl | rfl | rfl <;> assumption
            have hc_in0 : c = a0 ∨ c = b0 ∨ c = c0 := by rcases hcC with rfl | rfl | rfl <;> assumption
            rcases ha_in0 with rfl | rfl | rfl <;>
              rcases hb_in0 with hbb | hbb | hbb <;>
              rcases hc_in0 with hcc | hcc | hcc <;>
              (try subst hbb) <;> (try subst hcc) <;>
              first | exact ⟨rfl, rfl, rfl⟩ | omega
          -- Evaluate `(B.switch X).c3 = 1` using `huniq_sw`!
          unfold c3
          have heq1 : ∀ a : Fin (n + 2),
              sumFin (fun b : Fin (n + 2) => sumFin (fun c : Fin (n + 2) =>
                if a.val < b.val ∧ b.val < c.val then if (B.switch X).isC3 a b c then 1 else 0 else 0)) =
              if a = a0 then 1 else 0 := by
            intro a
            by_cases ha : a = a0
            · subst ha; rw [ite_pos rfl]
              have heq2 : ∀ b : Fin (n + 2),
                  sumFin (fun c : Fin (n + 2) =>
                    if a.val < b.val ∧ b.val < c.val then if (B.switch X).isC3 a b c then 1 else 0 else 0) =
                  if b = b0 then 1 else 0 := by
                intro b
                by_cases hb : b = b0
                · subst hb; rw [ite_pos rfl]
                  have heq3 : ∀ c : Fin (n + 2),
                      (if a.val < b.val ∧ b.val < c.val then if (B.switch X).isC3 a b c then 1 else 0 else 0) =
                      if c = c0 then 1 else 0 := by
                    intro c
                    by_cases hc : c = c0
                    · subst hc; rw [ite_pos ⟨hab0, hbc0⟩, ite_pos hc0, ite_pos rfl]
                    · rw [ite_neg hc]
                      by_cases hord : a.val < b.val ∧ b.val < c.val
                      · rw [ite_pos hord]
                        by_cases h3' : (B.switch X).isC3 a b c = true
                        · exact absurd (huniq_sw a b c hord.1 hord.2 h3').2.2 hc
                        · rw [ite_neg h3']
                      · rw [ite_neg hord]
                  rw [sumFin_congr heq3, sumFin_indicator_single c0]
                · rw [ite_neg hb]
                  have h0 : ∀ c : Fin (n + 2),
                      (if a.val < b.val ∧ b.val < c.val then if (B.switch X).isC3 a b c then 1 else 0 else 0) = 0 := by
                    intro c
                    by_cases hord : a.val < b.val ∧ b.val < c.val
                    · rw [ite_pos hord]
                      by_cases h3' : (B.switch X).isC3 a b c = true
                      · exact absurd (huniq_sw a b c hord.1 hord.2 h3').2.1 hb
                      · rw [ite_neg h3']
                    · rw [ite_neg hord]
                  rw [sumFin_congr h0, sumFin_zero]
              rw [sumFin_congr heq2, sumFin_indicator_single b0]
            · rw [ite_neg ha]
              have h0 : ∀ b : Fin (n + 2), sumFin (fun c : Fin (n + 2) =>
                  if a.val < b.val ∧ b.val < c.val then if (B.switch X).isC3 a b c then 1 else 0 else 0) = 0 := by
                intro b
                have h0' : ∀ c : Fin (n + 2),
                    (if a.val < b.val ∧ b.val < c.val then if (B.switch X).isC3 a b c then 1 else 0 else 0) = 0 := by
                  intro c
                  by_cases hord : a.val < b.val ∧ b.val < c.val
                  · rw [ite_pos hord]
                    by_cases h3' : (B.switch X).isC3 a b c = true
                    · exact absurd (huniq_sw a b c hord.1 hord.2 h3').1 ha
                    · rw [ite_neg h3']
                  · rw [ite_neg hord]
                rw [sumFin_congr h0', sumFin_zero]
              rw [sumFin_congr h0, sumFin_zero]
          rw [sumFin_congr heq1, sumFin_indicator_single a0]
  · -- Case 1: `X` is NOT constant on `{p, q, r}`.
    -- Then every outer vertex `w ∉ {p, q, r}` forms a 3-cycle in `B.switch X` with 2 vertices of `{p, q, r}`!
    right
    have hex_w : ∀ w : Fin m, w ≠ p → w ≠ q → w ≠ r →
        (B.switch X).isC3 w p q = true ∨ (B.switch X).isC3 w q r = true ∨ (B.switch X).isC3 w r p = true := by
      intro w hwp hwq hwr
      have h1f : B.adj q p = false := adj_false_of_rev B h1
      have h2f : B.adj r q = false := adj_false_of_rev B h2
      have h3f : B.adj p r = false := adj_false_of_rev B h3
      rcases houter w hwp hwq hwr with ⟨hwp1, hwq1, hwr1⟩ | ⟨hpw1, hqw1, hrw1⟩
      · have hpwf : B.adj p w = false := adj_false_of_rev B hwp1
        have hqwf : B.adj q w = false := adj_false_of_rev B hwq1
        have hrwf : B.adj r w = false := adj_false_of_rev B hwr1
        cases hXw : X w <;> cases hXp : X p <;> cases hXq : X q <;> cases hXr : X r
        all_goals first
          | (exfalso; exact hconst ⟨hXp.trans hXq.symm, hXq.trans hXr.symm⟩)
          | (left; unfold isC3 switch; simp [hwp, hwq, hpq, hwp.symm, hwq.symm, hpq.symm,
              hXw, hXp, hXq, hwp1, hwq1, hpwf, hqwf, h1, h1f]; done)
          | (right; left; unfold isC3 switch; simp [hwq, hwr, hqr, hwq.symm, hwr.symm, hqr.symm,
              hXw, hXq, hXr, hwq1, hwr1, hqwf, hrwf, h2, h2f]; done)
          | (right; right; unfold isC3 switch; simp [hwr, hwp, hpr, hwr.symm, hwp.symm, hpr.symm,
              hXw, hXr, hXp, hwr1, hwp1, hrwf, hpwf, h3, h3f]; done)
      · have hwpf : B.adj w p = false := adj_false_of_rev B hpw1
        have hwqf : B.adj w q = false := adj_false_of_rev B hqw1
        have hwrf : B.adj w r = false := adj_false_of_rev B hrw1
        cases hXw : X w <;> cases hXp : X p <;> cases hXq : X q <;> cases hXr : X r
        all_goals first
          | (exfalso; exact hconst ⟨hXp.trans hXq.symm, hXq.trans hXr.symm⟩)
          | (left; unfold isC3 switch; simp [hwp, hwq, hpq, hwp.symm, hwq.symm, hpq.symm,
              hXw, hXp, hXq, hpw1, hqw1, hwpf, hwqf, h1, h1f]; done)
          | (right; left; unfold isC3 switch; simp [hwq, hwr, hqr, hwq.symm, hwr.symm, hqr.symm,
              hXw, hXq, hXr, hqw1, hrw1, hwqf, hwrf, h2, h2f]; done)
          | (right; right; unfold isC3 switch; simp [hwr, hwp, hpr, hwr.symm, hwp.symm, hpr.symm,
              hXw, hXr, hXp, hrw1, hpw1, hwrf, hwpf, h3, h3f]; done)
    -- Count distinct triples with unique outer vertex `w ∉ {p, q, r}`!
    let T := B.switch X
    let isOuterTriple : Fin m → Fin m → Fin m → Fin m → Prop := fun w a b c =>
      w ≠ p ∧ w ≠ q ∧ w ≠ r ∧ a.val < b.val ∧ b.val < c.val ∧ T.isC3 a b c = true ∧
      ((a = w ∧ (b = p ∨ b = q ∨ b = r) ∧ (c = p ∨ c = q ∨ c = r)) ∨
       ((a = p ∨ a = q ∨ a = r) ∧ b = w ∧ (c = p ∨ c = q ∨ c = r)) ∨
       ((a = p ∨ a = q ∨ a = r) ∧ (b = p ∨ b = q ∨ b = r) ∧ c = w))
    -- For each `(a < b < c)`, at most one `w` satisfies `isOuterTriple w a b c`!
    have hw_uniq : ∀ w1 w2 a b c : Fin m,
        isOuterTriple w1 a b c → isOuterTriple w2 a b c → w1 = w2 := by
      intro w1 w2 a b c ⟨h1p, h1q, h1r, _, _, _, h1s⟩ ⟨h2p, h2q, h2r, _, _, _, h2s⟩
      rcases h1s with ⟨rfl, hb1, hc1⟩ | ⟨ha1, rfl, hc1⟩ | ⟨ha1, hb1, rfl⟩ <;>
        rcases h2s with ⟨rfl, hb2, hc2⟩ | ⟨ha2, rfl, hc2⟩ | ⟨ha2, hb2, rfl⟩
      all_goals first | rfl | (exfalso; rcases hb1 with rfl | rfl | rfl <;> contradiction) |
        (exfalso; rcases hc1 with rfl | rfl | rfl <;> contradiction) |
        (exfalso; rcases ha1 with rfl | rfl | rfl <;> contradiction)
    -- Double-sum bound: `m - 3 ≤ ∑_w ∑_a ∑_b ∑_c [isOuterTriple w a b c] ≤ T.c3`
    have hlow : m - 3 ≤
        sumFin (fun w : Fin m => sumFin (fun a : Fin m => sumFin (fun b : Fin m => sumFin (fun c : Fin m =>
          if a.val < b.val ∧ b.val < c.val ∧ T.isC3 a b c = true ∧
             w ≠ p ∧ w ≠ q ∧ w ≠ r ∧
             ((a = w ∧ (b = p ∨ b = q ∨ b = r) ∧ (c = p ∨ c = q ∨ c = r)) ∨
              ((a = p ∨ a = q ∨ a = r) ∧ b = w ∧ (c = p ∨ c = q ∨ c = r)) ∨
              ((a = p ∨ a = q ∨ a = r) ∧ (b = p ∨ b = q ∨ b = r) ∧ c = w)) then 1 else 0)))) := by
      rw [← sumFin_indicator_ne_three p q r hpq hqr hpr]
      refine sumFin_le_of_le fun w => ?_
      by_cases hw : w ≠ p ∧ w ≠ q ∧ w ≠ r
      · rw [ite_pos hw]
        have hex : ∃ x y : Fin m, (x = p ∨ x = q ∨ x = r) ∧ (y = p ∨ y = q ∨ y = r) ∧
            x ≠ y ∧ T.isC3 w x y = true := by
          rcases hex_w w hw.1 hw.2.1 hw.2.2 with hA | hB | hC
          · exact ⟨p, q, Or.inl rfl, Or.inr (Or.inl rfl), hpq, hA⟩
          · exact ⟨q, r, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hqr, hB⟩
          · exact ⟨r, p, Or.inr (Or.inr rfl), Or.inl rfl, hpr.symm, hC⟩
        rcases hex with ⟨x, y, hx, hy, hxy, h3xy⟩
        have hwx : w ≠ x := by rcases hx with rfl | rfl | rfl <;> first | exact hw.1 | exact hw.2.1 | exact hw.2.2
        have hwy : w ≠ y := by rcases hy with rfl | rfl | rfl <;> first | exact hw.1 | exact hw.2.1 | exact hw.2.2
        rcases sort3_isC3 T w x y hwx hxy hwy h3xy with
          ⟨a, b, c, hab, hbc, h3abc, ha, hb, hc, hw_in, _, _⟩
        have hslot : (a = w ∧ (b = p ∨ b = q ∨ b = r) ∧ (c = p ∨ c = q ∨ c = r)) ∨
            ((a = p ∨ a = q ∨ a = r) ∧ b = w ∧ (c = p ∨ c = q ∨ c = r)) ∨
            ((a = p ∨ a = q ∨ a = r) ∧ (b = p ∨ b = q ∨ b = r) ∧ c = w) := by
          have hxyC : ∀ t : Fin m, t = x ∨ t = y → t = p ∨ t = q ∨ t = r := by
            intro t ht; rcases ht with rfl | rfl <;> assumption
          rcases hw_in with rfl | rfl | rfl
          · left; refine ⟨rfl, ?_, ?_⟩
            · rcases hb with hbw | hbx | hby
              · exfalso; rw [hbw] at hab; omega
              · exact hxyC b (Or.inl hbx)
              · exact hxyC b (Or.inr hby)
            · rcases hc with hcw | hcx | hcy
              · exfalso; rw [hcw] at hbc; omega
              · exact hxyC c (Or.inl hcx)
              · exact hxyC c (Or.inr hcy)
          · right; left; refine ⟨?_, rfl, ?_⟩
            · rcases ha with haw | hax | hay
              · exfalso; rw [haw] at hab; omega
              · exact hxyC a (Or.inl hax)
              · exact hxyC a (Or.inr hay)
            · rcases hc with hcw | hcx | hcy
              · exfalso; rw [hcw] at hbc; omega
              · exact hxyC c (Or.inl hcx)
              · exact hxyC c (Or.inr hcy)
          · right; right; refine ⟨?_, ?_, rfl⟩
            · rcases ha with haw | hax | hay
              · exfalso; rw [haw] at hab; omega
              · exact hxyC a (Or.inl hax)
              · exact hxyC a (Or.inr hay)
            · rcases hb with hbw | hbx | hby
              · exfalso; rw [hbw] at hbc; omega
              · exact hxyC b (Or.inl hbx)
              · exact hxyC b (Or.inr hby)
        have s1 := sumFin_ge_of_elem
          (fun c' : Fin m => if a.val < b.val ∧ b.val < c'.val ∧ T.isC3 a b c' = true ∧
             w ≠ p ∧ w ≠ q ∧ w ≠ r ∧
             ((a = w ∧ (b = p ∨ b = q ∨ b = r) ∧ (c' = p ∨ c' = q ∨ c' = r)) ∨
              ((a = p ∨ a = q ∨ a = r) ∧ b = w ∧ (c' = p ∨ c' = q ∨ c' = r)) ∨
              ((a = p ∨ a = q ∨ a = r) ∧ (b = p ∨ b = q ∨ b = r) ∧ c' = w)) then 1 else 0) c
        rw [ite_pos ⟨hab, hbc, h3abc, hw.1, hw.2.1, hw.2.2, hslot⟩] at s1
        have s2 := sumFin_ge_of_elem (fun b' : Fin m => sumFin (fun c' : Fin m =>
          if a.val < b'.val ∧ b'.val < c'.val ∧ T.isC3 a b' c' = true ∧
             w ≠ p ∧ w ≠ q ∧ w ≠ r ∧
             ((a = w ∧ (b' = p ∨ b' = q ∨ b' = r) ∧ (c' = p ∨ c' = q ∨ c' = r)) ∨
              ((a = p ∨ a = q ∨ a = r) ∧ b' = w ∧ (c' = p ∨ c' = q ∨ c' = r)) ∨
              ((a = p ∨ a = q ∨ a = r) ∧ (b' = p ∨ b' = q ∨ b' = r) ∧ c' = w)) then 1 else 0)) b
        have s3 := sumFin_ge_of_elem (fun a' : Fin m => sumFin (fun b' : Fin m => sumFin (fun c' : Fin m =>
          if a'.val < b'.val ∧ b'.val < c'.val ∧ T.isC3 a' b' c' = true ∧
             w ≠ p ∧ w ≠ q ∧ w ≠ r ∧
             ((a' = w ∧ (b' = p ∨ b' = q ∨ b' = r) ∧ (c' = p ∨ c' = q ∨ c' = r)) ∨
              ((a' = p ∨ a' = q ∨ a' = r) ∧ b' = w ∧ (c' = p ∨ c' = q ∨ c' = r)) ∨
              ((a' = p ∨ a' = q ∨ a' = r) ∧ (b' = p ∨ b' = q ∨ b' = r) ∧ c' = w)) then 1 else 0))) a
        omega
      · rw [ite_neg hw]; omega
    -- Swap `w` to the innermost sum and bound by `T.c3`!
    have hswap :
        sumFin (fun w : Fin m => sumFin (fun a : Fin m => sumFin (fun b : Fin m => sumFin (fun c : Fin m =>
          if a.val < b.val ∧ b.val < c.val ∧ T.isC3 a b c = true ∧
             w ≠ p ∧ w ≠ q ∧ w ≠ r ∧
             ((a = w ∧ (b = p ∨ b = q ∨ b = r) ∧ (c = p ∨ c = q ∨ c = r)) ∨
              ((a = p ∨ a = q ∨ a = r) ∧ b = w ∧ (c = p ∨ c = q ∨ c = r)) ∨
              ((a = p ∨ a = q ∨ a = r) ∧ (b = p ∨ b = q ∨ b = r) ∧ c = w)) then 1 else 0)))) =
        sumFin (fun a : Fin m => sumFin (fun b : Fin m => sumFin (fun c : Fin m => sumFin (fun w : Fin m =>
          if a.val < b.val ∧ b.val < c.val ∧ T.isC3 a b c = true ∧
             w ≠ p ∧ w ≠ q ∧ w ≠ r ∧
             ((a = w ∧ (b = p ∨ b = q ∨ b = r) ∧ (c = p ∨ c = q ∨ c = r)) ∨
              ((a = p ∨ a = q ∨ a = r) ∧ b = w ∧ (c = p ∨ c = q ∨ c = r)) ∨
              ((a = p ∨ a = q ∨ a = r) ∧ (b = p ∨ b = q ∨ b = r) ∧ c = w)) then 1 else 0)))) := by
      have hsw2 : ∀ {n1 n2 : Nat} (g : Fin n1 → Fin n2 → Nat),
          sumFin (fun i => sumFin (fun j => g i j)) = sumFin (fun j => sumFin (fun i => g i j)) := by
        intro n1 n2 g
        induction n1 with
        | zero => simp [sumFin, sumFin_zero]
        | succ k ih =>
          change sumFin (fun i : Fin k => sumFin (fun j => g i.castSucc j)) +
                 sumFin (fun j => g ⟨k, Nat.lt_succ_self k⟩ j) =
                 sumFin (fun j => sumFin (fun i : Fin k => g i.castSucc j) + g ⟨k, Nat.lt_succ_self k⟩ j)
          rw [ih, sumFin_add]
      rw [hsw2]
      refine sumFin_congr fun a => ?_
      rw [hsw2]
      refine sumFin_congr fun b => ?_
      exact hsw2 _
    have hupper :
        sumFin (fun a : Fin m => sumFin (fun b : Fin m => sumFin (fun c : Fin m => sumFin (fun w : Fin m =>
          if a.val < b.val ∧ b.val < c.val ∧ T.isC3 a b c = true ∧
             w ≠ p ∧ w ≠ q ∧ w ≠ r ∧
             ((a = w ∧ (b = p ∨ b = q ∨ b = r) ∧ (c = p ∨ c = q ∨ c = r)) ∨
              ((a = p ∨ a = q ∨ a = r) ∧ b = w ∧ (c = p ∨ c = q ∨ c = r)) ∨
              ((a = p ∨ a = q ∨ a = r) ∧ (b = p ∨ b = q ∨ b = r) ∧ c = w)) then 1 else 0)))) ≤ T.c3 := by
      unfold c3
      refine sumFin_le_of_le fun a => sumFin_le_of_le fun b => sumFin_le_of_le fun c => ?_
      by_cases hord : a.val < b.val ∧ b.val < c.val
      · rw [ite_pos hord]
        by_cases h3abc : T.isC3 a b c = true
        · rw [ite_pos h3abc]
          by_cases hex : ∃ w0 : Fin m, isOuterTriple w0 a b c
          · rcases hex with ⟨w0, hw0⟩
            have hle1 : sumFin (fun w : Fin m =>
                if a.val < b.val ∧ b.val < c.val ∧ T.isC3 a b c = true ∧
                   w ≠ p ∧ w ≠ q ∧ w ≠ r ∧
                   ((a = w ∧ (b = p ∨ b = q ∨ b = r) ∧ (c = p ∨ c = q ∨ c = r)) ∨
                    ((a = p ∨ a = q ∨ a = r) ∧ b = w ∧ (c = p ∨ c = q ∨ c = r)) ∨
                    ((a = p ∨ a = q ∨ a = r) ∧ (b = p ∨ b = q ∨ b = r) ∧ c = w)) then 1 else 0) ≤
                sumFin (fun w : Fin m => if w = w0 then 1 else 0) := by
              refine sumFin_le_of_le fun w => ?_
              by_cases hc' : a.val < b.val ∧ b.val < c.val ∧ T.isC3 a b c = true ∧
                   w ≠ p ∧ w ≠ q ∧ w ≠ r ∧
                   ((a = w ∧ (b = p ∨ b = q ∨ b = r) ∧ (c = p ∨ c = q ∨ c = r)) ∨
                    ((a = p ∨ a = q ∨ a = r) ∧ b = w ∧ (c = p ∨ c = q ∨ c = r)) ∨
                    ((a = p ∨ a = q ∨ a = r) ∧ (b = p ∨ b = q ∨ b = r) ∧ c = w))
              · have heq : w = w0 := hw_uniq w w0 a b c
                  ⟨hc'.2.2.2.1, hc'.2.2.2.2.1, hc'.2.2.2.2.2.1, hc'.1, hc'.2.1, hc'.2.2.1, hc'.2.2.2.2.2.2⟩ hw0
                rw [ite_pos hc', ite_pos heq]; exact Nat.le_refl 1
              · rw [ite_neg hc']; omega
            rw [sumFin_indicator_single w0] at hle1; exact hle1
          · have h0 : ∀ w : Fin m,
                (if a.val < b.val ∧ b.val < c.val ∧ T.isC3 a b c = true ∧
                   w ≠ p ∧ w ≠ q ∧ w ≠ r ∧
                   ((a = w ∧ (b = p ∨ b = q ∨ b = r) ∧ (c = p ∨ c = q ∨ c = r)) ∨
                    ((a = p ∨ a = q ∨ a = r) ∧ b = w ∧ (c = p ∨ c = q ∨ c = r)) ∨
                    ((a = p ∨ a = q ∨ a = r) ∧ (b = p ∨ b = q ∨ b = r) ∧ c = w)) then 1 else 0) = 0 := by
              intro w
              apply ite_neg
              intro hc'
              exact hex ⟨w, hc'.2.2.2.1, hc'.2.2.2.2.1, hc'.2.2.2.2.2.1, hc'.1, hc'.2.1, hc'.2.2.1, hc'.2.2.2.2.2.2⟩
            rw [sumFin_congr h0, sumFin_zero]; omega
        · rw [ite_neg h3abc]
          rw [sumFin_congr fun w => ite_neg (fun hc' => h3abc hc'.2.2.1), sumFin_zero]; exact Nat.le_refl 0
      · rw [ite_neg hord]
        rw [sumFin_congr fun w => ite_neg (fun hc' => hord ⟨hc'.1, hc'.2.1⟩), sumFin_zero]; exact Nat.le_refl 0
    rw [hswap] at hlow
    exact Nat.le_trans hlow hupper

/-! ### Theorem 1: Sharp Second Quantitative Stability Gap (`k ≥ 6`) -/

/-- Helper: At `m = 5`, every tournament `B` has `B.delta = 0 ∨ B.delta = 2`. -/
theorem delta_five_dichotomy (B : Tournament 5) : B.delta = 0 ∨ B.delta = 2 := by
  -- Source-normalize `B` to `S` on 5 vertices with `B4 := S.deleteLast` on 4 vertices.
  -- `B4.delta ∈ {0, 1}` (since on 4 vertices `c3 ≤ 2`, `delta = c3 - 2 c4`, and `deltaDirect ≤ 1`).
  -- Actually `delta_sourceLast_decomp` + `delta_five_dichotomy` follows from `delta_parity` (`2 | B.delta`)
  -- and `B.delta ≤ 2`? Wait: on 5 vertices `B4` has `c3 ≤ 2` and `delta4 ≤ 1`:
  -- Wait: if `B4 = S_4`, `c3(B4) = 2, delta(B4) = 0 => delta(S) = 2 + 0 = 2`!
  -- If `B4 = U_4`, `c3(B4) = 0, delta(B4) = 0 => delta(S) = 0`!
  -- If `B4 = C_3^±`, `c3(B4) = 1, delta(B4) = 1 => delta(S) = 1 + 1 = 2`!
  -- So `c3(B4) + delta(B4)` is ALWAYS `0` or `2`!
  let X : Fin 5 → Bool := fun i => B.adj i ⟨4, by omega⟩
  let S := B.switch X
  have hS_delta : S.delta = B.delta := delta_switch B X
  have hs : S.IsSourceLast := by
    intro i
    change (B.switch X).adj ⟨4, by omega⟩ i.castSucc = true
    have hne : (⟨4, by omega⟩ : Fin 5) ≠ i.castSucc := by
      intro e; have hv := congrArg Fin.val e; dsimp at hv; omega
    have hX4 : B.adj ⟨4, by omega⟩ ⟨4, by omega⟩ = false := B.irrefl ⟨4, by omega⟩
    unfold switch
    dsimp only [X]
    have hbeq : ((⟨4, by omega⟩ : Fin 5) == i.castSucc) = false := beq_false_of_ne hne
    by_cases h : B.adj i.castSucc ⟨4, by omega⟩ = true
    · have h4i : B.adj ⟨4, by omega⟩ i.castSucc = false := adj_false_of_rev B h
      simp only [hbeq, hX4, h, h4i]; rfl
    · have hif : B.adj i.castSucc ⟨4, by omega⟩ = false := by
        cases h' : B.adj i.castSucc ⟨4, by omega⟩ <;> simp_all
      have h4i : B.adj ⟨4, by omega⟩ i.castSucc = true := by
        rcases adj_total B ⟨4, by omega⟩ i.castSucc hne with h1 | h2
        · exact h1
        · rw [h2] at hif; exact Bool.noConfusion hif
      simp only [hbeq, hX4, hif, h4i]; rfl
  have hdec := delta_sourceLast_decomp S hs
  let B4 := S.deleteLast
  let v0 : Fin 4 := ⟨0, by omega⟩
  let v1 : Fin 4 := ⟨1, by omega⟩
  let v2 : Fin 4 := ⟨2, by omega⟩
  let v3 : Fin 4 := ⟨3, by omega⟩
  have hB4_c3 : B4.c3 = B4.c3On4 v0 v1 v2 v3 := by
    unfold c3 c3On4
    simp [sumFin, v0, v1, v2, v3]
  have hB4_dd : B4.deltaDirect = if B4.isC3pm4 v0 v1 v2 v3 then 1 else 0 := by
    unfold deltaDirect
    simp [sumFin, v0, v1, v2, v3]
  have h4 := c3On4_decomp B4 v0 v1 v2 v3
    (by intro e; have hv := congrArg Fin.val e; dsimp [v0, v1] at hv; omega)
    (by intro e; have hv := congrArg Fin.val e; dsimp [v0, v2] at hv; omega)
    (by intro e; have hv := congrArg Fin.val e; dsimp [v0, v3] at hv; omega)
    (by intro e; have hv := congrArg Fin.val e; dsimp [v1, v2] at hv; omega)
    (by intro e; have hv := congrArg Fin.val e; dsimp [v1, v3] at hv; omega)
    (by intro e; have hv := congrArg Fin.val e; dsimp [v2, v3] at hv; omega)
  have hB4_d : B4.delta = B4.deltaDirect := delta_eq_deltaDirect B4
  rw [hB4_d, hB4_dd, hB4_c3] at hdec
  have hnotboth : ¬(B4.isStrong4 v0 v1 v2 v3 = true ∧ B4.isC3pm4 v0 v1 v2 v3 = true) := by
    unfold isStrong4 isC3pm4
    intro ⟨hA, hB⟩
    have hA' : B4.c3On4 v0 v1 v2 v3 = 2 := by simp at hA; exact hA
    have hB' : B4.c3On4 v0 v1 v2 v3 = 1 := by simp at hB; exact hB
    omega
  rw [h4] at hdec
  cases hS4 : B4.isStrong4 v0 v1 v2 v3 <;> cases hC3 : B4.isC3pm4 v0 v1 v2 v3
  · rw [hS4, hC3] at hdec; simp at hdec; left; omega
  · rw [hS4, hC3] at hdec; simp at hdec; right; omega
  · rw [hS4, hC3] at hdec; simp at hdec; right; omega
  · exact absurd ⟨hS4, hC3⟩ hnotboth

/-- **Theorem 1 (Sharp Second Quantitative Stability Gap)**:
    For every `k ≥ 6` and every `k`-vertex tournament `T`,
    `T.delta = 0 ∨ T.delta = k - 3 ∨ 2 * (k - 4) ≤ T.delta`. -/
theorem delta_second_stability_gap :
    ∀ (k : Nat), 6 ≤ k → ∀ (T : Tournament k),
      T.delta = 0 ∨ T.delta = k - 3 ∨ 2 * (k - 4) ≤ T.delta := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    intro T
    have hm5 : 5 ≤ m := by omega
    -- Source-normalize `T` to `S` with source `m` and `B := S.deleteLast` on `m` vertices.
    let X : Fin (m + 1) → Bool := fun i => T.adj i ⟨m, Nat.lt_succ_self m⟩
    let S := T.switch X
    have hS_delta : S.delta = T.delta := delta_switch T X
    have hs : S.IsSourceLast := by
      intro i
      change (T.switch X).adj ⟨m, Nat.lt_succ_self m⟩ i.castSucc = true
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ i.castSucc := by
        intro e; have hv := congrArg Fin.val e; dsimp at hv; omega
      have hXm : T.adj ⟨m, Nat.lt_succ_self m⟩ ⟨m, Nat.lt_succ_self m⟩ = false := T.irrefl ⟨m, Nat.lt_succ_self m⟩
      unfold switch
      dsimp only [X]
      have hbeq : ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) == i.castSucc) = false := beq_false_of_ne hne
      by_cases h : T.adj i.castSucc ⟨m, Nat.lt_succ_self m⟩ = true
      · have hmi : T.adj ⟨m, Nat.lt_succ_self m⟩ i.castSucc = false := adj_false_of_rev T h
        simp [hbeq, hXm, h, hmi]
      · have hif : T.adj i.castSucc ⟨m, Nat.lt_succ_self m⟩ = false := by
          cases h' : T.adj i.castSucc ⟨m, Nat.lt_succ_self m⟩ <;> simp_all
        have hmi : T.adj ⟨m, Nat.lt_succ_self m⟩ i.castSucc = true := by
          rcases adj_total T ⟨m, Nat.lt_succ_self m⟩ i.castSucc hne with h1 | h2
          · exact h1
          · rw [h2] at hif; exact Bool.noConfusion hif
        simp [hbeq, hXm, hif, hmi]
    have hdec := delta_sourceLast_decomp S hs
    let B := S.deleteLast
    have hdec' : T.delta = B.c3 + B.delta := by rw [← hS_delta]; exact hdec
    by_cases hB0 : B.delta = 0
    · -- Case 1: `B.delta = 0`, so `B = U.switch Y` for transitive `U` on `m ≥ 5` vertices.
      rcases (delta_eq_zero_iff_switching_transitive B).mp hB0 with ⟨Y, hUY⟩
      have hBY : (B.switch Y).switch Y = B := switch_involutive B Y
      rcases c3_switch_transitive_second_gap m hm5 (B.switch Y) hUY Y with h0 | h1 | h2
      · rw [hBY] at h0; left; omega
      · rw [hBY] at h1; right; left; omega
      · rw [hBY] at h2; right; right; omega
    · by_cases hB1 : B.delta = m - 3
      · -- Case 2: `B.delta = m - 3`, so `B = B0.switch Y` with `B0.c3 = 1`.
        have hm4 : 4 ≤ m := by omega
        rcases (delta_eq_gap_iff_switching_unique_c3 hm4 B).mp hB1 with ⟨Y, hB0c3⟩
        have hBY : (B.switch Y).switch Y = B := switch_involutive B Y
        rcases c3_switch_unique_c3_gap hm5 (B.switch Y) hB0c3 Y with h1 | h2
        · rw [hBY] at h1; right; left; omega
        · rw [hBY] at h2; right; right; omega
      · -- Case 3: `B.delta ≠ 0` and `B.delta ≠ m - 3` (only possible for `m ≥ 6`!).
        by_cases hm6 : 6 ≤ m
        · rcases ih hm6 B with h0 | h1 | h2
          · exact absurd h0 hB0
          · exact absurd h1 hB1
          · -- `B.delta ≥ 2 * (m - 4)` and `B.c3 ≥ 2` (since `c3 ≤ 1` forces `delta ≤ m - 3`).
            have hBc3_ge2 : 2 ≤ B.c3 := by
              have hid := delta_identity_add B
              have hdd := delta_eq_deltaDirect B
              by_cases h0c : B.c3 = 0
              · rw [h0c, ← hdd] at hid; omega
              · by_cases h1c : B.c3 = 1
                · rw [h1c, ← hdd] at hid; omega
                · omega
            right; right; omega
        · -- `m = 5`: impossible by `delta_five_dichotomy`!
          have hm_eq5 : m = 5 := by omega
          subst hm_eq5
          rcases delta_five_dichotomy B with h0 | h2
          · exact absurd h0 hB0
          · exact absurd h2 hB1

/-- **Corollary (Third-Maximum Skew-Doubling Barrier)**:
    If `k ≥ 6` and `T` is neither switching-transitive (`Δ = 0`) nor switching-unique-`C_3` (`Δ = k - 3`),
    then `16 * (k - 4) ≤ 8 * T.delta`, corresponding to `c_4(D(T)) ≤ c_4(D(U_k)) - 16*(k - 4)`. -/
theorem skew_doubling_third_max_barrier {k : Nat} (hk : 6 ≤ k) (T : Tournament k)
    (h0 : ¬ ∃ X, (T.switch X).IsTransitive)
    (h1 : ¬ ∃ X, (T.switch X).c3 = 1) :
    16 * (k - 4) ≤ 8 * T.delta := by
  have hk4 : 4 ≤ k := by omega
  have hd0 : T.delta ≠ 0 := fun h => h0 ((delta_eq_zero_iff_switching_transitive T).mp h)
  have hd1 : T.delta ≠ k - 3 := fun h => h1 ((delta_eq_gap_iff_switching_unique_c3 hk4 T).mp h)
  rcases delta_second_stability_gap k hk T with e0 | e1 | hge
  · exact absurd e0 hd0
  · exact absurd e1 hd1
  · omega

/-- **Theorem 2 (Sufficiency direction)**:
    Any tournament switching-equivalent to a `(c3 = 2, c4 = 1)` tournament satisfies `Δ(T) = 2*(k - 4)`. -/
theorem delta_eq_second_gap_of_switching_s4 {k : Nat} (hk : 4 ≤ k) (T : Tournament k)
    (h : ∃ X, (T.switch X).c3 = 2 ∧ (T.switch X).c4 = 1) :
    T.delta = 2 * (k - 4) := by
  rcases h with ⟨X, hc3, hc4⟩
  have hsw := delta_switch T X
  have hid := delta_identity_add (T.switch X)
  have hdd := delta_eq_deltaDirect (T.switch X)
  rw [hc3, hc4, ← hdd] at hid
  omega

/-- **Exact Single-Arc-Reversal Second-Gap Witness**:
    For `k ≥ 6` and `0 ≤ i < j < k`, `Δ(U_k^{(i,j)}) = 2*(k - 4)` iff `j - i = 3 ∨ j - i = k - 3`. -/
theorem singleArcRev_delta_eq_second_gap_iff (k : Nat) (hk : 6 ≤ k)
    (i j : Fin k) (hij : i.val < j.val) :
    (singleArcRev k i j hij).delta = 2 * (k - 4) ↔
      j.val - i.val = 3 ∨ j.val - i.val = k - 3 := by
  rw [singleArcRev_delta k i j hij]
  have hd_lo : 1 ≤ j.val - i.val := by omega
  have hd_hi : j.val - i.val ≤ k - 1 := by omega
  generalize hd : j.val - i.val = d at hd_lo hd_hi ⊢
  constructor
  · intro h
    by_cases h1 : d = 1
    · rw [h1] at h; omega
    · by_cases h2 : d = 2
      · rw [h2] at h; omega
      · by_cases h3 : d = 3
        · exact Or.inl h3
        · by_cases hk3 : d = k - 3
          · exact Or.inr hk3
          · by_cases hk2 : d = k - 2
            · rw [hk2] at h
              have : k - 1 - (k - 2) = 1 := by omega
              rw [this] at h; omega
            · by_cases hk1 : d = k - 1
              · rw [hk1] at h; simp at h; omega
              · -- `4 ≤ d ≤ k - 4`: `(d - 1) * (k - 1 - d) ≥ 3 * (k - 5) > 2 * (k - 4)` for `k ≥ 8`!
                have hlo : 4 ≤ d := by omega
                have hhi : d ≤ k - 4 := by omega
                have hprod : (d - 1) * (k - 1 - d) =
                    (d - 4) * (k - 4 - d) + 3 * (k - 4 - d) + 3 * (d - 4) + 9 := by
                  have ha : d - 1 = (d - 4) + 3 := by omega
                  have hb : k - 1 - d = (k - 4 - d) + 3 := by omega
                  rw [ha, hb, Nat.add_mul, Nat.mul_add, Nat.mul_add]
                  omega
                omega
  · intro h
    rcases h with h3 | hk3
    · rw [h3]
      have : k - 1 - 3 = k - 4 := by omega
      rw [this]
    · rw [hk3]
      have h1 : k - 3 - 1 = k - 4 := by omega
      have h2 : k - 1 - (k - 3) = 2 := by omega
      rw [h1, h2, Nat.mul_comm]

end Tournament
end TournamentSecondStability
