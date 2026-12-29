/-
  EqualityRigidity.lean — Theorem 3: Complete characterization of the sharp
  equality case `Delta(T) = k - 3` (for all `k >= 4`) as Seidel-switching
  equivalence to a tournament with a unique directed 3-cycle (`c_3 = 1`),
  plus exact enumeration witnesses at `k = 4` in pure-Init Lean 4.37.1.
-/
import Stability

namespace TournamentSwitchingStability
namespace Tournament

/-! ### Helper lemmas for `c_3 = 1`, sink extraction, and inversion counts -/

private theorem sumFin_succ_eq {n : Nat} (f : Fin (n + 1) → Nat) :
    sumFin f = sumFin (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ := rfl

/-- Any 4-vertex strong tournament (`c3On4 = 2`) contributes at least 2 to `T.c3`. -/
theorem c3_ge_two_of_isStrong4 {k : Nat} (T : Tournament k)
    (a b c d : Fin k) (hab : a.val < b.val) (hbc : b.val < c.val) (hcd : c.val < d.val)
    (hstrong : T.isStrong4 a b c d = true) :
    2 ≤ T.c3 := by
  have hc34 : T.c3On4 a b c d = 2 := by
    unfold isStrong4 at hstrong
    exact beq_iff_eq.mp hstrong
  -- Restrict `T.c3` to triples contained in `{a, b, c, d}`.
  let inQuad (x y z : Fin k) : Bool :=
    (x == a && y == b && z == c) ||
    (x == a && y == b && z == d) ||
    (x == a && y == c && z == d) ||
    (x == b && y == c && z == d)
  have hle :
      sumFin (fun x : Fin k => sumFin (fun y : Fin k => sumFin (fun z : Fin k =>
        if x.val < y.val ∧ y.val < z.val then
          if T.isC3 x y z && inQuad x y z then 1 else 0
        else 0))) ≤ T.c3 := by
    unfold c3
    refine sumFin_le_sumFin _ _ fun x => sumFin_le_sumFin _ _ fun y => sumFin_le_sumFin _ _ fun z => ?_
    by_cases hord : x.val < y.val ∧ y.val < z.val
    · simp only [hord.1, hord.2, and_self, ↓reduceIte]
      cases T.isC3 x y z <;> cases inQuad x y z <;> simp
    · simp [hord]
  -- Decompose the restricted sum into the 4 individual triples.
  have hsplit :
      sumFin (fun x : Fin k => sumFin (fun y : Fin k => sumFin (fun z : Fin k =>
        if x.val < y.val ∧ y.val < z.val then
          if T.isC3 x y z && inQuad x y z then 1 else 0
        else 0))) = T.c3On4 a b c d := by
    have hpt : ∀ x y z : Fin k,
        (if x.val < y.val ∧ y.val < z.val then
          if T.isC3 x y z && inQuad x y z then 1 else 0
        else 0) =
        (if x = a ∧ y = b ∧ z = c then if T.isC3 a b c then 1 else 0 else 0) +
        (if x = a ∧ y = b ∧ z = d then if T.isC3 a b d then 1 else 0 else 0) +
        (if x = a ∧ y = c ∧ z = d then if T.isC3 a c d then 1 else 0 else 0) +
        (if x = b ∧ y = c ∧ z = d then if T.isC3 b c d then 1 else 0 else 0) := by
      intro x y z
      have hne_ab : a ≠ b := fun e => by subst e; omega
      have hne_ac : a ≠ c := fun e => by subst e; omega
      have hne_ad : a ≠ d := fun e => by subst e; omega
      have hne_bc : b ≠ c := fun e => by subst e; omega
      have hne_bd : b ≠ d := fun e => by subst e; omega
      have hne_cd : c ≠ d := fun e => by subst e; omega
      have hbd : b.val < d.val := Nat.lt_trans hbc hcd
      have hac : a.val < c.val := Nat.lt_trans hab hbc
      by_cases h1 : x = a ∧ y = b ∧ z = c
      · rcases h1 with ⟨rfl, rfl, rfl⟩
        simp only [hab, hbc, and_self, ↓reduceIte, inQuad, beq_self_eq_true, Bool.and_true,
          Bool.true_or, hne_cd, hne_bc, hne_ab, and_false, Nat.add_zero]
      · by_cases h2 : x = a ∧ y = b ∧ z = d
        · rcases h2 with ⟨rfl, rfl, rfl⟩
          simp only [hab, hbd, and_self, ↓reduceIte, inQuad, beq_self_eq_true, Bool.and_true,
            Bool.true_or, Bool.or_true, hne_cd.symm, hne_bc, hne_ab, and_false, false_and,
            Nat.zero_add, Nat.add_zero]
        · by_cases h3 : x = a ∧ y = c ∧ z = d
          · rcases h3 with ⟨rfl, rfl, rfl⟩
            simp only [hac, hcd, and_self, ↓reduceIte, inQuad, beq_self_eq_true, Bool.and_true,
              Bool.true_or, Bool.or_true, hne_bc.symm, hne_ab, and_false, false_and,
              Nat.zero_add, Nat.add_zero]
          · by_cases h4 : x = b ∧ y = c ∧ z = d
            · rcases h4 with ⟨rfl, rfl, rfl⟩
              simp only [hbc, hcd, and_self, ↓reduceIte, inQuad, beq_self_eq_true, Bool.and_true,
                Bool.or_true, hne_ab.symm, false_and, Nat.zero_add]
            · have hin : inQuad x y z = false := by
                unfold inQuad
                cases hxa : x == a <;> cases hxb : x == b <;>
                  cases hyb : y == b <;> cases hyc : y == c <;>
                  cases hzc : z == c <;> cases hzd : z == d <;> simp_all
              simp only [h1, h2, h3, h4, ↓reduceIte, hin, Bool.and_false, Bool.false_eq_true,
                Nat.add_zero]
              split <;> rfl
    have hsum_single3 : ∀ (p q r : Fin k) (v : Nat),
        sumFin (fun x : Fin k => sumFin (fun y : Fin k => sumFin (fun z : Fin k =>
          if x = p ∧ y = q ∧ z = r then v else 0))) = v := by
      intro p q r v
      have h1 : ∀ x y : Fin k,
          sumFin (fun z : Fin k => if x = p ∧ y = q ∧ z = r then v else 0) =
          if x = p ∧ y = q then v else 0 := by
        intro x y
        by_cases h : x = p ∧ y = q
        · simp only [h.1, h.2, true_and, ↓reduceIte]
          exact sumFin_single r v
        · simp only [h, ↓reduceIte]
          rw [sumFin_eq_zero_iff]; intro z
          have : ¬(x = p ∧ y = q ∧ z = r) := fun ⟨a, b, _⟩ => h ⟨a, b⟩
          simp [this]
      rw [sumFin_congr fun x => sumFin_congr fun y => h1 x y]
      have h2 : ∀ x : Fin k,
          sumFin (fun y : Fin k => if x = p ∧ y = q then v else 0) =
          if x = p then v else 0 := by
        intro x
        by_cases h : x = p
        · simp only [h, true_and, ↓reduceIte]
          exact sumFin_single q v
        · simp only [h, false_and, ↓reduceIte]
          rw [sumFin_eq_zero_iff]; intro y; rfl
      rw [sumFin_congr fun x => h2 x]
      exact sumFin_single p v
    have hadd3 : ∀ f g : Fin k → Fin k → Fin k → Nat,
        sumFin (fun x => sumFin (fun y => sumFin (fun z => f x y z + g x y z))) =
        sumFin (fun x => sumFin (fun y => sumFin (fun z => f x y z))) +
        sumFin (fun x => sumFin (fun y => sumFin (fun z => g x y z))) := by
      intro f g
      rw [← sumFin_add]; refine sumFin_congr fun x => ?_
      rw [← sumFin_add]; refine sumFin_congr fun y => ?_
      rw [← sumFin_add]
    have heq := sumFin_congr fun x => sumFin_congr fun y => sumFin_congr fun z => hpt x y z
    rw [heq, hadd3, hadd3, hadd3,
      hsum_single3 a b c _, hsum_single3 a b d _, hsum_single3 a c d _, hsum_single3 b c d _]
    unfold c3On4
    rfl
  omega

/-- If `T.c3 = 1`, then `T.c4 = 0`. -/
theorem c4_eq_zero_of_c3_eq_one {k : Nat} (T : Tournament k) (h : T.c3 = 1) : T.c4 = 0 := by
  unfold c4
  rw [sumFin_eq_zero_iff]; intro a
  rw [sumFin_eq_zero_iff]; intro b
  rw [sumFin_eq_zero_iff]; intro c
  rw [sumFin_eq_zero_iff]; intro d
  by_cases hord : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val
  · simp only [hord.1, hord.2.1, hord.2.2, and_self, ↓reduceIte]
    cases hs : T.isStrong4 a b c d
    · rfl
    · exfalso
      have hge := c3_ge_two_of_isStrong4 T a b c d hord.1 hord.2.1 hord.2.2 hs
      omega
  · simp [hord]

/-- Reverse direction of Theorem 3: any tournament switching-equivalent to a unique-3-cycle
    tournament has `Delta(T) = k - 3`. -/
theorem delta_eq_gap_of_switching_unique_c3 {k : Nat} (T : Tournament k)
    (h : ∃ X : Fin k → Bool, (T.switch X).c3 = 1) :
    T.delta = k - 3 := by
  rcases h with ⟨X, hc3⟩
  have hsw : (T.switch X).delta = T.delta := delta_switch T X
  have hc4 : (T.switch X).c4 = 0 := c4_eq_zero_of_c3_eq_one (T.switch X) hc3
  have hid := delta_identity_add (T.switch X)
  rw [hc3, hc4, Nat.mul_one, ← delta_eq_deltaDirect, hsw] at hid
  omega

/-- If vertex `k` is a source in `T : Tournament (k + 1)`, then `T.c3 = T.deleteLast.c3`. -/
theorem c3_of_sourceLast {k : Nat} (T : Tournament (k + 1)) (hs : T.IsSourceLast) :
    T.c3 = T.deleteLast.c3 := by
  unfold c3
  have hno_k : ∀ a b : Fin (k + 1), a.val < b.val → b.val < k →
      T.isC3 a b ⟨k, Nat.lt_succ_self k⟩ = false := by
    intro a b hab hbk
    have hka := hs ⟨a.val, Nat.lt_trans hab hbk⟩
    have hkb := hs ⟨b.val, hbk⟩
    have ha_eq : a = (⟨a.val, Nat.lt_trans hab hbk⟩ : Fin k).castSucc := Fin.ext rfl
    have hb_eq : b = (⟨b.val, hbk⟩ : Fin k).castSucc := Fin.ext rfl
    have hne_a : a ≠ ⟨k, Nat.lt_succ_self k⟩ := fun e => by
      have : a.val = k := congrArg Fin.val e; omega
    have hne_b : b ≠ ⟨k, Nat.lt_succ_self k⟩ := fun e => by
      have : b.val = k := congrArg Fin.val e; omega
    have hak : T.adj a ⟨k, Nat.lt_succ_self k⟩ = false := by
      rw [T.antisymm _ _ hne_a]
      have hka' : T.adj ⟨k, Nat.lt_succ_self k⟩ a = true := by rw [ha_eq]; exact hka
      rw [hka']; rfl
    have hbk' : T.adj b ⟨k, Nat.lt_succ_self k⟩ = false := by
      rw [T.antisymm _ _ hne_b, hb_eq, hkb]; rfl
    unfold isC3
    rw [hak, hbk']
    simp
  rw [sumFin_succ_eq]
  have hz_a : sumFin (fun b : Fin (k + 1) => sumFin (fun c : Fin (k + 1) =>
      if k < b.val ∧ b.val < c.val then if T.isC3 ⟨k, Nat.lt_succ_self k⟩ b c then 1 else 0 else 0)) = 0 := by
    rw [sumFin_eq_zero_iff]; intro b; rw [sumFin_eq_zero_iff]; intro c
    have := c.isLt; have : ¬(k < b.val ∧ b.val < c.val) := by omega
    simp only [this, ↓reduceIte]
  rw [hz_a, Nat.add_zero]
  refine sumFin_congr fun a => ?_
  rw [sumFin_succ_eq]
  have hz_b : sumFin (fun c : Fin (k + 1) =>
      if a.castSucc.val < k ∧ k < c.val then
        if T.isC3 a.castSucc ⟨k, Nat.lt_succ_self k⟩ c then 1 else 0
      else 0) = 0 := by
    rw [sumFin_eq_zero_iff]; intro c
    have := c.isLt; have : ¬(a.castSucc.val < k ∧ k < c.val) := by omega
    simp only [this, ↓reduceIte]
  rw [hz_b, Nat.add_zero]
  refine sumFin_congr fun b => ?_
  rw [sumFin_succ_eq]
  have hz_c : (if a.castSucc.val < b.castSucc.val ∧ b.castSucc.val < k then
      if T.isC3 a.castSucc b.castSucc ⟨k, Nat.lt_succ_self k⟩ then 1 else 0 else 0) = 0 := by
    by_cases h : a.castSucc.val < b.castSucc.val ∧ b.castSucc.val < k
    · simp only [h.1, h.2, and_self, ↓reduceIte, hno_k a.castSucc b.castSucc h.1 h.2,
        Bool.false_eq_true]
    · simp only [h, ↓reduceIte]
  rw [hz_c, Nat.add_zero]
  refine sumFin_congr fun c => ?_
  simp only [Fin.val_castSucc]
  rfl

/-- If vertex `k` is a source in `T : Tournament (k + 1)`, then `T.c4 = T.deleteLast.c4`. -/
theorem c4_eq_zero_of_sourceLast_four (T : Tournament 4) (hs : T.IsSourceLast) : T.c4 = 0 := by
  unfold c4
  rw [sumFin_eq_zero_iff]; intro a
  rw [sumFin_eq_zero_iff]; intro b
  rw [sumFin_eq_zero_iff]; intro c
  rw [sumFin_eq_zero_iff]; intro d
  by_cases hord : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val
  · have ha : a.val = 0 := by have := d.isLt; omega
    have hb : b.val = 1 := by have := d.isLt; omega
    have hc : c.val = 2 := by have := d.isLt; omega
    have hd : d.val = 3 := by have := d.isLt; omega
    have hd_eq : d = ⟨3, Nat.lt_succ_self 3⟩ := Fin.ext hd
    subst hd_eq
    have h3a := hs ⟨a.val, by omega⟩
    have h3b := hs ⟨b.val, by omega⟩
    have h3c := hs ⟨c.val, by omega⟩
    have ha' : a = (⟨a.val, by omega⟩ : Fin 3).castSucc := Fin.ext rfl
    have hb' : b = (⟨b.val, by omega⟩ : Fin 3).castSucc := Fin.ext rfl
    have hc' : c = (⟨c.val, by omega⟩ : Fin 3).castSucc := Fin.ext rfl
    have hne_a : a ≠ ⟨3, Nat.lt_succ_self 3⟩ := fun e => by have := congrArg Fin.val e; omega
    have hne_b : b ≠ ⟨3, Nat.lt_succ_self 3⟩ := fun e => by have := congrArg Fin.val e; omega
    have hne_c : c ≠ ⟨3, Nat.lt_succ_self 3⟩ := fun e => by have := congrArg Fin.val e; omega
    have ha3 : T.adj a ⟨3, Nat.lt_succ_self 3⟩ = false := by rw [T.antisymm _ _ hne_a, ha', h3a]; rfl
    have hb3 : T.adj b ⟨3, Nat.lt_succ_self 3⟩ = false := by rw [T.antisymm _ _ hne_b, hb', h3b]; rfl
    have hc3 : T.adj c ⟨3, Nat.lt_succ_self 3⟩ = false := by rw [T.antisymm _ _ hne_c, hc', h3c]; rfl
    have hns : T.isStrong4 a b c ⟨3, Nat.lt_succ_self 3⟩ = false := by
      unfold isStrong4 c3On4 isC3
      simp only [ha3, hb3, hc3, Bool.and_false, Bool.false_and, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      cases ((T.adj a b && T.adj b c && T.adj c a) || (T.adj b a && T.adj c b && T.adj a c)) <;> rfl
    simp only [hord.1, hord.2.1, hord.2.2, and_self, hns, Bool.false_eq_true, ↓reduceIte]
  · simp only [hord, ↓reduceIte]

/-! ### Sink extraction & deletion in a transitive tournament -/

/-- Delete an arbitrary vertex `s : Fin (n + 1)` from a tournament. -/
private def embedSkip {n : Nat} (s : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < s.val then ⟨i.val, Nat.lt_trans h s.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private theorem embedSkip_ne {n : Nat} (s : Fin (n + 1)) (i : Fin n) :
    embedSkip s i ≠ s := by
  unfold embedSkip
  split
  · intro h; have : i.val = s.val := congrArg Fin.val h; omega
  · intro h; have : i.val + 1 = s.val := congrArg Fin.val h; omega

private theorem embedSkip_inj {n : Nat} (s : Fin (n + 1)) {i j : Fin n}
    (h : embedSkip s i = embedSkip s j) : i = j := by
  unfold embedSkip at h
  split at h <;> split at h
  · have hv : i.val = j.val := congrArg (fun x : Fin (n + 1) => x.val) h; exact Fin.ext hv
  · have : i.val = j.val + 1 := congrArg Fin.val h; omega
  · have : i.val + 1 = j.val := congrArg Fin.val h; omega
  · have : i.val + 1 = j.val + 1 := congrArg Fin.val h; exact Fin.ext (by omega)

private theorem embedSkip_lt_iff {n : Nat} (s : Fin (n + 1)) (i j : Fin n) :
    (embedSkip s i).val < (embedSkip s j).val ↔ i.val < j.val := by
  unfold embedSkip
  split <;> split <;> dsimp <;> omega

private theorem embedSkip_surj {n : Nat} (s : Fin (n + 1)) (u : Fin (n + 1)) (hu : u ≠ s) :
    ∃ i : Fin n, embedSkip s i = u := by
  have hne : u.val ≠ s.val := fun e => hu (Fin.ext e)
  by_cases h : u.val < s.val
  · refine ⟨⟨u.val, by have := s.isLt; omega⟩, ?_⟩
    unfold embedSkip; simp only [h, ↓reduceDIte]
  · refine ⟨⟨u.val - 1, by have := u.isLt; omega⟩, ?_⟩
    have hge : ¬(u.val - 1 < s.val) := by omega
    unfold embedSkip; simp only [hge, ↓reduceDIte]
    exact Fin.ext (by dsimp; omega)

private def deleteAt {n : Nat} (T : Tournament (n + 1)) (s : Fin (n + 1)) : Tournament n where
  adj i j := T.adj (embedSkip s i) (embedSkip s j)
  irrefl i := T.irrefl (embedSkip s i)
  antisymm _ _ hij := T.antisymm _ _ (fun h => hij (embedSkip_inj s h))

private theorem deleteAt_isTransitive {n : Nat} (U : Tournament (n + 1))
    (ht : U.IsTransitive) (s : Fin (n + 1)) : (U.deleteAt s).IsTransitive := by
  intro a b c hab hbc
  exact ht (embedSkip s a) (embedSkip s b) (embedSkip s c) hab hbc

private theorem deleteAt_switch {n : Nat} (U : Tournament (n + 1)) (X : Fin (n + 1) → Bool)
    (s : Fin (n + 1)) :
    (U.switch X).deleteAt s = (U.deleteAt s).switch (fun i => X (embedSkip s i)) := by
  cases U
  unfold deleteAt switch
  congr 1; funext i j
  by_cases h : i = j
  · subst h; simp
  · have hne : embedSkip s i ≠ embedSkip s j := fun e => h (embedSkip_inj s e)
    simp [beq_false_of_ne h, beq_false_of_ne hne]

/-- Every non-empty finite transitive tournament has a unique sink (beaten by all other vertices). -/
theorem exists_sink_of_isTransitive :
    ∀ {n : Nat} (U : Tournament (n + 1)), U.IsTransitive →
      ∃ s : Fin (n + 1), ∀ u : Fin (n + 1), u ≠ s → U.adj u s = true
  | 0, U, _ => ⟨⟨0, Nat.lt_succ_self 0⟩, fun u hu => by
      exfalso; apply hu; exact Fin.ext (by have := u.isLt; omega)⟩
  | n + 1, U, ht => by
      let U' := U.deleteLast
      have ht' : U'.IsTransitive := fun a b c hab hbc => ht a.castSucc b.castSucc c.castSucc hab hbc
      rcases exists_sink_of_isTransitive U' ht' with ⟨s', hs'⟩
      let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      by_cases h : U.adj s'.castSucc last = true
      · refine ⟨last, fun u hu => ?_⟩
        have hu_lt : u.val < n + 1 := by
          have := u.isLt; have : u.val ≠ n + 1 := fun e => hu (Fin.ext e); omega
        let u' : Fin (n + 1) := ⟨u.val, hu_lt⟩
        have hu_eq : u = u'.castSucc := Fin.ext rfl
        rw [hu_eq]
        by_cases hus : u' = s'
        · subst hus; exact h
        · exact ht u'.castSucc s'.castSucc last (hs' u' hus) h
      · refine ⟨s'.castSucc, fun u hu => ?_⟩
        have hne_ls : last ≠ s'.castSucc := fun e => by
          have : n + 1 = s'.val := congrArg Fin.val e; omega
        have hls : U.adj last s'.castSucc = true := by
          rw [U.antisymm last s'.castSucc hne_ls]; cases h1 : U.adj s'.castSucc last <;> simp_all
        by_cases hul : u = last
        · subst hul; exact hls
        · have hu_lt : u.val < n + 1 := by
            have := u.isLt; have : u.val ≠ n + 1 := fun e => hul (Fin.ext e); omega
          let u' : Fin (n + 1) := ⟨u.val, hu_lt⟩
          have hu_eq : u = u'.castSucc := Fin.ext rfl
          rw [hu_eq]
          have hus : u' ≠ s' := fun e => hu (by rw [hu_eq, e])
          exact hs' u' hus

/-- Inversion count `inv(U, X, c)`: number of directed edges `u → v` in `U` with `X u = c` and `X v = !c`. -/
def invCount {m : Nat} (U : Tournament m) (X : Fin m → Bool) (c : Bool) : Nat :=
  sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
    if U.adj u v = true ∧ X u = c ∧ X v = !c then 1 else 0))

/-- Helper: reindexing `sumFin` by `embedSkip s` drops only the `s` term. -/
private theorem sumFin_split_at {n : Nat} (s : Fin (n + 1)) (f : Fin (n + 1) → Nat) :
    sumFin f = sumFin (fun i : Fin n => f (embedSkip s i)) + f s := by
  -- Prove by induction on `n` using `sumFin_succ_eq`.
  induction n with
  | zero =>
    have hs : s = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (by have := s.isLt; omega)
    subst hs; rfl
  | succ k ih =>
    by_cases hsl : s.val = k + 1
    · have hs : s = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hsl
      subst hs
      rw [sumFin_succ_eq]
      congr 1
      refine sumFin_congr fun i => ?_
      have hi : i.val < k + 1 := i.isLt
      unfold embedSkip; simp only [hi, ↓reduceDIte]; rfl
    · have hs_lt : s.val < k + 1 := by have := s.isLt; omega
      let s' : Fin (k + 1) := ⟨s.val, hs_lt⟩
      have hs_eq : s = s'.castSucc := Fin.ext rfl
      rw [sumFin_succ_eq (f := f)]
      rw [ih s' (fun i => f i.castSucc)]
      rw [sumFin_succ_eq (f := fun i : Fin (k + 1) => f (embedSkip s i))]
      have hlast : embedSkip s ⟨k, Nat.lt_succ_self k⟩ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
        unfold embedSkip
        have hnot : ¬(k < s.val) := by omega
        simp only [hnot, ↓reduceDIte]
      have hcast : ∀ i : Fin k, embedSkip s i.castSucc = (embedSkip s' i).castSucc := by
        intro i
        unfold embedSkip
        by_cases h : i.val < s.val
        · have h' : i.val < s'.val := h
          simp only [Fin.val_castSucc, h, h', ↓reduceDIte]; rfl
        · have h' : ¬(i.val < s'.val) := h
          simp only [Fin.val_castSucc, h, h', ↓reduceDIte]; rfl
      have hcongr : sumFin (fun i : Fin k => f (embedSkip s' i).castSucc) =
                    sumFin (fun i : Fin k => f (embedSkip s i.castSucc)) :=
        sumFin_congr fun i => by rw [hcast i]
      rw [hlast, hcongr, hs_eq]
      omega

/-- Exact decomposition of `(U.switch X).c3` when `s` is a sink of transitive `U`:
    `(U.switch X).c3 = ((U.deleteAt s).switch (X ∘ embedSkip s)).c3 + invCount (U.deleteAt s) (X ∘ embedSkip s) (X s)`. -/
theorem c3_switch_sink_decomp {n : Nat} (U : Tournament (n + 1)) (_ht : U.IsTransitive)
    (X : Fin (n + 1) → Bool) (s : Fin (n + 1)) (hs : ∀ u, u ≠ s → U.adj u s = true) :
    (U.switch X).c3 =
    ((U.deleteAt s).switch (fun i => X (embedSkip s i))).c3 +
    invCount (U.deleteAt s) (fun i => X (embedSkip s i)) (X s) := by
  let T := U.switch X
  -- Split `T.c3` into triples avoiding `s` and triples containing `s`.
  have hsplit :
      T.c3 =
      sumFin (fun a : Fin (n + 1) => sumFin (fun b : Fin (n + 1) => sumFin (fun c : Fin (n + 1) =>
        if a ≠ s ∧ b ≠ s ∧ c ≠ s then
          if a.val < b.val ∧ b.val < c.val then if T.isC3 a b c then 1 else 0 else 0
        else 0))) +
      sumFin (fun a : Fin (n + 1) => sumFin (fun b : Fin (n + 1) => sumFin (fun c : Fin (n + 1) =>
        if a = s ∨ b = s ∨ c = s then
          if a.val < b.val ∧ b.val < c.val then if T.isC3 a b c then 1 else 0 else 0
        else 0))) := by
    have hadd3 : ∀ f g : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Nat,
        sumFin (fun a => sumFin (fun b => sumFin (fun c => f a b c))) +
        sumFin (fun a => sumFin (fun b => sumFin (fun c => g a b c))) =
        sumFin (fun a => sumFin (fun b => sumFin (fun c => f a b c + g a b c))) := by
      intro f g
      rw [← sumFin_add]; refine sumFin_congr fun a => ?_
      rw [← sumFin_add]; refine sumFin_congr fun b => ?_
      rw [← sumFin_add]
    rw [hadd3]; unfold c3
    refine sumFin_congr fun a => sumFin_congr fun b => sumFin_congr fun c => ?_
    by_cases ha : a = s
    · simp [ha]
    · by_cases hb : b = s
      · simp [ha, hb]
      · by_cases hc : c = s
        · simp [ha, hb, hc]
        · simp [ha, hb, hc]
  rw [hsplit]
  congr 1
  · -- Part 1: triples avoiding `s` equal `((U.deleteAt s).switch X').c3`.
    rw [← deleteAt_switch]
    rw [sumFin_split_at s]
    have hz1 : sumFin (fun b : Fin (n + 1) => sumFin (fun c : Fin (n + 1) =>
        if s ≠ s ∧ b ≠ s ∧ c ≠ s then
          if s.val < b.val ∧ b.val < c.val then if T.isC3 s b c then 1 else 0 else 0
        else 0)) = 0 := by
      rw [sumFin_eq_zero_iff]; intro b; rw [sumFin_eq_zero_iff]; intro c; simp
    rw [hz1, Nat.add_zero]
    unfold c3
    refine sumFin_congr fun i => ?_
    rw [sumFin_split_at s]
    have hz2 : sumFin (fun c : Fin (n + 1) =>
        if embedSkip s i ≠ s ∧ s ≠ s ∧ c ≠ s then
          if (embedSkip s i).val < s.val ∧ s.val < c.val then
            if T.isC3 (embedSkip s i) s c then 1 else 0
          else 0
        else 0) = 0 := by
      rw [sumFin_eq_zero_iff]; intro c; simp
    rw [hz2, Nat.add_zero]
    refine sumFin_congr fun j => ?_
    rw [sumFin_split_at s]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, Nat.add_zero]
    refine sumFin_congr fun l => ?_
    have hi := embedSkip_ne s i
    have hj := embedSkip_ne s j
    have hl := embedSkip_ne s l
    simp only [hi, hj, hl, not_false_eq_true, and_self, ↓reduceIte, embedSkip_lt_iff]
    rfl
  · -- Part 2: triples containing `s` equal `invCount (U.deleteAt s) X' (X s)`.
    -- Each unordered pair `{i, j}` (`i ≠ j` in `Fin n`) corresponds to a unique sorted triple
    -- `{embedSkip s i, embedSkip s j, s}`, which is a 3-cycle in `U.switch X` iff the `U`-ordered
    -- pair `(u, v)` has `X u = X s ∧ X v = !X s`.
    have htriple_s : ∀ i j : Fin n, i ≠ j →
        T.isC3 (embedSkip s i) (embedSkip s j) s =
        ((U.deleteAt s).adj i j && (X (embedSkip s i) == X s) && (X (embedSkip s j) == !X s) ||
         (U.deleteAt s).adj j i && (X (embedSkip s j) == X s) && (X (embedSkip s i) == !X s)) := by
      intro i j hij
      have hi := embedSkip_ne s i
      have hj := embedSkip_ne s j
      have hne : embedSkip s i ≠ embedSkip s j := fun e => hij (embedSkip_inj s e)
      have his := hs (embedSkip s i) hi
      have hjs := hs (embedSkip s j) hj
      cases hdir : (U.deleteAt s).adj i j
      · have hji : (U.deleteAt s).adj j i = true := by
          rw [(U.deleteAt s).antisymm j i hij.symm, hdir]; rfl
        have hji' : U.adj (embedSkip s j) (embedSkip s i) = true := hji
        have hperm := (isC3_symm_perm T (embedSkip s j) (embedSkip s i) s).2
        -- `isC3 i j s = isC3 j i s` via permutation symmetry
        have hswap : T.isC3 (embedSkip s i) (embedSkip s j) s =
                     T.isC3 (embedSkip s j) (embedSkip s i) s := by
          have p1 := (isC3_symm_perm T (embedSkip s i) (embedSkip s j) s).1
          have p2 := (isC3_symm_perm T (embedSkip s j) s (embedSkip s i)).2
          have p3 := (isC3_symm_perm T (embedSkip s j) (embedSkip s i) s).1
          rw [p1, p2]
        rw [hswap]
        have hch := isC3_switch_of_chain U X (embedSkip s j) (embedSkip s i) s hji' his hjs
        rw [show T = U.switch X from rfl, hch]
        simp only [hji, Bool.false_and, Bool.false_or, Bool.true_and]
        cases X (embedSkip s j) <;> cases X (embedSkip s i) <;> cases X s <;> rfl
      · have hji : (U.deleteAt s).adj j i = false := by
          rw [(U.deleteAt s).antisymm j i hij.symm, hdir]; rfl
        have hij' : U.adj (embedSkip s i) (embedSkip s j) = true := hdir
        have hch := isC3_switch_of_chain U X (embedSkip s i) (embedSkip s j) s hij' hjs his
        rw [show T = U.switch X from rfl, hch]
        simp only [hji, Bool.false_and, Bool.or_false, Bool.true_and]
        cases X (embedSkip s i) <;> cases X (embedSkip s j) <;> cases X s <;> rfl
    -- Now rewrite Part 2 by splitting each of `a, b, c` at `s`.
    have hsplit_abc :
        sumFin (fun a : Fin (n + 1) => sumFin (fun b : Fin (n + 1) => sumFin (fun c : Fin (n + 1) =>
          if a = s ∨ b = s ∨ c = s then
            if a.val < b.val ∧ b.val < c.val then if T.isC3 a b c then 1 else 0 else 0
          else 0))) =
        sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
          if i.val < j.val then if T.isC3 (embedSkip s i) (embedSkip s j) s then 1 else 0 else 0)) := by
      -- For each sorted triple `(a, b, c)` containing `s`, exactly one of `a=s`, `b=s`, `c=s` holds.
      -- Split `a` at `s`, `b` at `s`, `c` at `s`:
      rw [sumFin_split_at s]
      -- When `a = s`: `b, c` must be `> s` (`embedSkip s i`, `embedSkip s j` with `s < i < j`).
      -- When `a ≠ s`, split `b` at `s`: either `b = s` (`i < s < j`) or `c = s` (`i < j < s`).
      -- Combine all 3 disjoint ranges of `(i < j)`!
      have hpart_a_eq_s :
          sumFin (fun b : Fin (n + 1) => sumFin (fun c : Fin (n + 1) =>
            if s = s ∨ b = s ∨ c = s then
              if s.val < b.val ∧ b.val < c.val then if T.isC3 s b c then 1 else 0 else 0
            else 0)) =
          sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
            if i.val < j.val ∧ s.val < (embedSkip s i).val then
              if T.isC3 (embedSkip s i) (embedSkip s j) s then 1 else 0
            else 0)) := by
        rw [sumFin_split_at s]
        have hz : sumFin (fun c : Fin (n + 1) =>
            if s = s ∨ s = s ∨ c = s then
              if s.val < s.val ∧ s.val < c.val then if T.isC3 s s c then 1 else 0 else 0
            else 0) = 0 := by
          rw [sumFin_eq_zero_iff]; intro c; simp
        rw [hz, Nat.add_zero]
        refine sumFin_congr fun i => ?_
        rw [sumFin_split_at s]
        have hz2 : (if s = s ∨ embedSkip s i = s ∨ s = s then
            if s.val < (embedSkip s i).val ∧ (embedSkip s i).val < s.val then
              if T.isC3 s (embedSkip s i) s then 1 else 0
            else 0 else 0) = 0 := by
          have : ¬(s.val < (embedSkip s i).val ∧ (embedSkip s i).val < s.val) := by omega
          simp [this]
        rw [hz2, Nat.add_zero]
        refine sumFin_congr fun j => ?_
        have hperm := (isC3_symm_perm T s (embedSkip s i) (embedSkip s j)).1
        simp only [true_or, ↓reduceIte, embedSkip_lt_iff, hperm]
        by_cases h1 : i.val < j.val
        · by_cases h2 : s.val < (embedSkip s i).val
          · simp [h1, h2]
          · simp [h1, h2]
        · simp [h1]
      rw [hpart_a_eq_s]
      have hpart_a_ne_s :
          sumFin (fun i : Fin n => sumFin (fun b : Fin (n + 1) => sumFin (fun c : Fin (n + 1) =>
            if embedSkip s i = s ∨ b = s ∨ c = s then
              if (embedSkip s i).val < b.val ∧ b.val < c.val then
                if T.isC3 (embedSkip s i) b c then 1 else 0
              else 0
            else 0))) =
          sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
            if i.val < j.val ∧ (embedSkip s i).val < s.val ∧ s.val < (embedSkip s j).val then
              if T.isC3 (embedSkip s i) (embedSkip s j) s then 1 else 0
            else 0)) +
          sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
            if i.val < j.val ∧ (embedSkip s j).val < s.val then
              if T.isC3 (embedSkip s i) (embedSkip s j) s then 1 else 0
            else 0)) := by
        have hadd2 : ∀ f g : Fin n → Fin n → Nat,
            sumFin (fun i => sumFin (fun j => f i j)) +
            sumFin (fun i => sumFin (fun j => g i j)) =
            sumFin (fun i => sumFin (fun j => f i j + g i j)) := by
          intro f g; rw [← sumFin_add]; refine sumFin_congr fun i => (sumFin_add _ _).symm
        rw [hadd2]
        refine sumFin_congr fun i => ?_
        rw [sumFin_split_at s, Nat.add_comm]
        have h1 : sumFin (fun c : Fin (n + 1) =>
            if embedSkip s i = s ∨ s = s ∨ c = s then
              if (embedSkip s i).val < s.val ∧ s.val < c.val then
                if T.isC3 (embedSkip s i) s c then 1 else 0
              else 0
            else 0) =
          sumFin (fun j : Fin n =>
            if i.val < j.val ∧ (embedSkip s i).val < s.val ∧ s.val < (embedSkip s j).val then
              if T.isC3 (embedSkip s i) (embedSkip s j) s then 1 else 0
            else 0) := by
          rw [sumFin_split_at s]
          have hz : (if embedSkip s i = s ∨ s = s ∨ s = s then
              if (embedSkip s i).val < s.val ∧ s.val < s.val then
                if T.isC3 (embedSkip s i) s s then 1 else 0
              else 0 else 0) = 0 := by simp
          rw [hz, Nat.add_zero]
          refine sumFin_congr fun j => ?_
          have hperm := (isC3_symm_perm T (embedSkip s i) s (embedSkip s j)).2
          simp only [true_or, or_true, ↓reduceIte, hperm]
          by_cases hcond : (embedSkip s i).val < s.val ∧ s.val < (embedSkip s j).val
          · have hij : i.val < j.val := (embedSkip_lt_iff s i j).mp (Nat.lt_trans hcond.1 hcond.2)
            simp [hcond.1, hcond.2, hij]
          · have hnot : ¬(i.val < j.val ∧ (embedSkip s i).val < s.val ∧ s.val < (embedSkip s j).val) :=
              fun h => hcond ⟨h.2.1, h.2.2⟩
            simp [hcond]
        have h2 : sumFin (fun j : Fin n => sumFin (fun c : Fin (n + 1) =>
            if embedSkip s i = s ∨ embedSkip s j = s ∨ c = s then
              if (embedSkip s i).val < (embedSkip s j).val ∧ (embedSkip s j).val < c.val then
                if T.isC3 (embedSkip s i) (embedSkip s j) c then 1 else 0
              else 0
            else 0)) =
          sumFin (fun j : Fin n =>
            if i.val < j.val ∧ (embedSkip s j).val < s.val then
              if T.isC3 (embedSkip s i) (embedSkip s j) s then 1 else 0
            else 0) := by
          refine sumFin_congr fun j => ?_
          rw [sumFin_split_at s]
          have hz : sumFin (fun l : Fin n =>
              if embedSkip s i = s ∨ embedSkip s j = s ∨ embedSkip s l = s then
                if (embedSkip s i).val < (embedSkip s j).val ∧ (embedSkip s j).val < (embedSkip s l).val then
                  if T.isC3 (embedSkip s i) (embedSkip s j) (embedSkip s l) then 1 else 0
                else 0
              else 0) = 0 := by
            rw [sumFin_eq_zero_iff]; intro l
            simp [embedSkip_ne s i, embedSkip_ne s j, embedSkip_ne s l]
          rw [hz, Nat.zero_add]
          simp only [or_true, ↓reduceIte, embedSkip_lt_iff]
        rw [h1, h2, ← sumFin_add]
      rw [hpart_a_ne_s]
      have hadd2 : ∀ f g : Fin n → Fin n → Nat,
          sumFin (fun i => sumFin (fun j => f i j)) +
          sumFin (fun i => sumFin (fun j => g i j)) =
          sumFin (fun i => sumFin (fun j => f i j + g i j)) := by
        intro f g; rw [← sumFin_add]; refine sumFin_congr fun i => (sumFin_add _ _).symm
      rw [hadd2, hadd2]
      refine sumFin_congr fun i => sumFin_congr fun j => ?_
      by_cases hij : i.val < j.val
      · have hlt_es : (embedSkip s i).val < (embedSkip s j).val := (embedSkip_lt_iff s i j).mpr hij
        have hne_i : (embedSkip s i).val ≠ s.val := fun e => embedSkip_ne s i (Fin.ext e)
        have hne_j : (embedSkip s j).val ≠ s.val := fun e => embedSkip_ne s j (Fin.ext e)
        by_cases h1 : s.val < (embedSkip s i).val
        · have h2 : ¬((embedSkip s i).val < s.val) := by omega
          have h3 : ¬((embedSkip s j).val < s.val) := by omega
          simp [hij, h1, h2, h3]
        · have h1' : (embedSkip s i).val < s.val := by omega
          by_cases h2 : s.val < (embedSkip s j).val
          · have h3 : ¬((embedSkip s j).val < s.val) := by omega
            simp [hij, h1, h1', h2, h3]
          · have h3 : (embedSkip s j).val < s.val := by omega
            simp [hij, h1, h1', h2, h3]
      · simp [hij]
    rw [hsplit_abc]
    -- Finally, `∑_{i < j} isC3(i, j, s) = invCount (U.deleteAt s) X' (X s)`.
    unfold invCount
    -- Split `invCount` into `i < j` and `j < i` (diagonal `i = j` is 0 by irrefl).
    have hdiag : ∀ i j : Fin n,
        (if (U.deleteAt s).adj i j = true ∧ X (embedSkip s i) = X s ∧ X (embedSkip s j) = !X s then 1 else 0) =
        (if i.val < j.val then
          if (U.deleteAt s).adj i j = true ∧ X (embedSkip s i) = X s ∧ X (embedSkip s j) = !X s then 1 else 0
         else 0) +
        (if j.val < i.val then
          if (U.deleteAt s).adj i j = true ∧ X (embedSkip s i) = X s ∧ X (embedSkip s j) = !X s then 1 else 0
         else 0) := by
      intro i j
      by_cases hij : i.val < j.val
      · have hji : ¬(j.val < i.val) := by omega
        simp [hij, hji]
      · by_cases hji : j.val < i.val
        · simp [hij, hji]
        · have heq : i = j := Fin.ext (by omega)
          subst heq
          simp [(U.deleteAt s).irrefl i]
    have hinv_split :
        sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
          if (U.deleteAt s).adj i j = true ∧ X (embedSkip s i) = X s ∧ X (embedSkip s j) = !X s then 1 else 0)) =
        sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
          if i.val < j.val then
            if (U.deleteAt s).adj i j = true ∧ X (embedSkip s i) = X s ∧ X (embedSkip s j) = !X s then 1 else 0
          else 0)) +
        sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
          if i.val < j.val then
            if (U.deleteAt s).adj j i = true ∧ X (embedSkip s j) = X s ∧ X (embedSkip s i) = !X s then 1 else 0
          else 0)) := by
      have h1 := sumFin_congr fun i => sumFin_congr fun j => hdiag i j
      rw [h1]
      have hadd2 : ∀ f g : Fin n → Fin n → Nat,
          sumFin (fun i => sumFin (fun j => f i j + g i j)) =
          sumFin (fun i => sumFin (fun j => f i j)) +
          sumFin (fun i => sumFin (fun j => g i j)) := by
        intro f g; rw [← sumFin_add]; refine sumFin_congr fun i => sumFin_add _ _
      rw [hadd2]; congr 1
      exact sumFin_comm _
    rw [hinv_split]
    have hadd2 : ∀ f g : Fin n → Fin n → Nat,
        sumFin (fun i => sumFin (fun j => f i j)) +
        sumFin (fun i => sumFin (fun j => g i j)) =
        sumFin (fun i => sumFin (fun j => f i j + g i j)) := by
      intro f g; rw [← sumFin_add]; refine sumFin_congr fun i => (sumFin_add _ _).symm
    rw [hadd2]
    refine sumFin_congr fun i => sumFin_congr fun j => ?_
    by_cases hij : i.val < j.val
    · have hne : i ≠ j := fun e => by subst e; omega
      simp only [hij, ↓reduceIte, htriple_s i j hne]
      have hanti := (U.deleteAt s).antisymm i j hne
      rw [hanti]
      cases (U.deleteAt s).adj j i <;> cases X (embedSkip s i) <;> cases X (embedSkip s j) <;> cases X s <;> rfl
    · simp [hij]

/-- Appending a sink `s` of color `c = X s` does not change `invCount U X (X s)`. -/
theorem invCount_sink_eq {n : Nat} (U : Tournament (n + 1)) (X : Fin (n + 1) → Bool)
    (s : Fin (n + 1)) (hs : ∀ u, u ≠ s → U.adj u s = true) :
    invCount U X (X s) = invCount (U.deleteAt s) (fun i => X (embedSkip s i)) (X s) := by
  unfold invCount
  rw [sumFin_split_at s]
  have hz1 : sumFin (fun v : Fin (n + 1) =>
      if U.adj s v = true ∧ X s = X s ∧ X v = !X s then 1 else 0) = 0 := by
    rw [sumFin_eq_zero_iff]; intro v
    by_cases hv : v = s
    · rw [hv]; simp [U.irrefl s]
    · have hvs := hs v hv
      have hsv : U.adj s v = false := by rw [U.antisymm s v (Ne.symm hv), hvs]; rfl
      simp [hsv]
  rw [hz1, Nat.add_zero]
  refine sumFin_congr fun i => ?_
  rw [sumFin_split_at s]
  have hz2 : (if U.adj (embedSkip s i) s = true ∧ X (embedSkip s i) = X s ∧ X s = !X s then 1 else 0) = 0 := by
    have : X s ≠ !X s := by cases X s <;> simp
    simp [this]
  rw [hz2, Nat.add_zero]
  rfl

/-- If `U` is transitive and `(U.switch X).c3 > 0`, then `1 ≤ invCount U X c` for BOTH colors `c`. -/
theorem invCount_pos_of_c3_pos {m : Nat} (U : Tournament m) (ht : U.IsTransitive)
    (X : Fin m → Bool) (hpos : 0 < (U.switch X).c3) (c : Bool) :
    1 ≤ invCount U X c := by
  have hex : ∃ a b c0 : Fin m, a.val < b.val ∧ b.val < c0.val ∧ (U.switch X).isC3 a b c0 = true := by
    apply Classical.byContradiction; intro hnone
    have hz : (U.switch X).c3 = 0 := by
      unfold c3
      rw [sumFin_eq_zero_iff]; intro a; rw [sumFin_eq_zero_iff]; intro b; rw [sumFin_eq_zero_iff]; intro c0
      by_cases h : a.val < b.val ∧ b.val < c0.val
      · simp only [h.1, h.2, and_self, ↓reduceIte]
        cases hc : (U.switch X).isC3 a b c0
        · rfl
        · exfalso; exact hnone ⟨a, b, c0, h.1, h.2, hc⟩
      · simp [h]
    omega
  rcases hex with ⟨a0, b0, c0, hab0, hbc0, hc3_0⟩
  have hne_ab : a0 ≠ b0 := fun e => by subst e; omega
  have hne_bc : b0 ≠ c0 := fun e => by subst e; omega
  have hne_ac : a0 ≠ c0 := fun e => by subst e; omega
  -- Extract `p → q → r` in `U` with `(U.switch X).isC3 p q r = true`.
  have hsort : ∃ p q r : Fin m,
      U.adj p q = true ∧ U.adj q r = true ∧ U.adj p r = true ∧ (U.switch X).isC3 p q r = true := by
    have hperm := isC3_symm_perm (U.switch X)
    cases h1 : U.adj a0 b0 <;> cases h2 : U.adj b0 c0 <;> cases h3 : U.adj a0 c0
    · have hba : U.adj b0 a0 = true := by rw [U.antisymm b0 a0 hne_ab.symm, h1]; rfl
      have hcb : U.adj c0 b0 = true := by rw [U.antisymm c0 b0 hne_bc.symm, h2]; rfl
      have hca : U.adj c0 a0 = true := by rw [U.antisymm c0 a0 hne_ac.symm, h3]; rfl
      refine ⟨c0, b0, a0, hcb, hba, hca, ?_⟩
      rw [← (hperm c0 a0 b0).2, ← (hperm b0 c0 a0).1, ← (hperm a0 b0 c0).1]; exact hc3_0
    · have hba : U.adj b0 a0 = true := by rw [U.antisymm b0 a0 hne_ab.symm, h1]; rfl
      have hcb : U.adj c0 b0 = true := by rw [U.antisymm c0 b0 hne_bc.symm, h2]; rfl
      have := ht c0 b0 a0 hcb hba
      have : U.adj a0 c0 = false := by rw [U.antisymm a0 c0 hne_ac, this]; rfl
      rw [this] at h3; exact Bool.noConfusion h3
    · have hba : U.adj b0 a0 = true := by rw [U.antisymm b0 a0 hne_ab.symm, h1]; rfl
      have hca : U.adj c0 a0 = true := by rw [U.antisymm c0 a0 hne_ac.symm, h3]; rfl
      refine ⟨b0, c0, a0, h2, hca, hba, ?_⟩
      rw [← (hperm a0 b0 c0).1]; exact hc3_0
    · have hba : U.adj b0 a0 = true := by rw [U.antisymm b0 a0 hne_ab.symm, h1]; rfl
      refine ⟨b0, a0, c0, hba, h3, h2, ?_⟩
      rw [← (hperm b0 c0 a0).2, ← (hperm a0 b0 c0).1]; exact hc3_0
    · have hcb : U.adj c0 b0 = true := by rw [U.antisymm c0 b0 hne_bc.symm, h2]; rfl
      have hca : U.adj c0 a0 = true := by rw [U.antisymm c0 a0 hne_ac.symm, h3]; rfl
      refine ⟨c0, a0, b0, hca, h1, hcb, ?_⟩
      rw [← (hperm b0 c0 a0).1, ← (hperm a0 b0 c0).1]; exact hc3_0
    · have hcb : U.adj c0 b0 = true := by rw [U.antisymm c0 b0 hne_bc.symm, h2]; rfl
      refine ⟨a0, c0, b0, h3, hcb, h1, ?_⟩
      rw [← (hperm a0 b0 c0).2]; exact hc3_0
    · have := ht a0 b0 c0 h1 h2; rw [this] at h3; exact Bool.noConfusion h3
    · exact ⟨a0, b0, c0, h1, h2, h3, hc3_0⟩
  rcases hsort with ⟨p, q, r, hpq, hqr, hpr, hc3_pqr⟩
  have hch := isC3_switch_of_chain U X p q r hpq hqr hpr
  rw [hc3_pqr] at hch
  have hX : X p = X r ∧ X q ≠ X p := by
    cases hp : X p <;> cases hq : X q <;> cases hr : X r <;> rw [hp, hq, hr] at hch <;>
      first | exact ⟨rfl, Bool.noConfusion⟩ | exact Bool.noConfusion hch
  have witness : ∀ u v : Fin m, U.adj u v = true → X u = c → X v = !c → 1 ≤ invCount U X c := by
    intro u v huv hxu hxv
    unfold invCount
    have h1 := sumFin_ge_of_witness (fun v : Fin m =>
      if U.adj u v = true ∧ X u = c ∧ X v = !c then 1 else 0) v
    have h2 := sumFin_ge_of_witness (fun u : Fin m => sumFin (fun v : Fin m =>
      if U.adj u v = true ∧ X u = c ∧ X v = !c then 1 else 0)) u
    have h0 : 1 ≤ (if U.adj u v = true ∧ X u = c ∧ X v = !c then 1 else 0) := by
      simp [huv, hxu, hxv]
    exact Nat.le_trans h0 (Nat.le_trans h1 h2)
  by_cases hpc : X p = c
  · have hqc : X q = !c := by
      rw [hpc] at hX; cases hq : X q <;> cases hc : c <;> rw [hq, hc] at hX <;>
        first | rfl | exact absurd rfl hX.2
    exact witness p q hpq hpc hqc
  · have hqc : X q = c := by
      cases hp : X p <;> cases hq : X q <;> cases hc : c <;>
        first | rfl | (exfalso; rw [hp, hc] at hpc; exact hpc rfl) | (exfalso; rw [hp, hq] at hX; exact hX.2 rfl)
    have hrc : X r = !c := by
      rw [← hX.1]; cases hp : X p <;> cases hc : c <;>
        first | rfl | (exfalso; rw [hp, hc] at hpc; exact hpc rfl)
    exact witness q r hqr hqc hrc

/-! ### Switching a source-last tournament to achieve `c_3 = invCount` or Pattern 4 `c_3 = 1` -/

/-- If `S : Tournament (m + 1)` has `S.IsSourceLast` and `S.deleteLast = U.switch X` with `U`
    transitive, then switching `S` by `Z(i.castSucc) = X i`, `Z(m) = c` yields `c3 = invCount U X c`. -/
theorem c3_switch_sourceLast_eq_invCount {m : Nat} (S : Tournament (m + 1)) (hs : S.IsSourceLast)
    (U : Tournament m) (ht : U.IsTransitive) (X : Fin m → Bool)
    (hB : S.deleteLast = U.switch X) (c : Bool) :
    (S.switch (fun u : Fin (m + 1) =>
      if h : u.val < m then X ⟨u.val, h⟩ else c)).c3 = invCount U X c := by
  let Z : Fin (m + 1) → Bool := fun u => if h : u.val < m then X ⟨u.val, h⟩ else c
  let S' := S.switch Z
  -- `S'.deleteLast = U` (transitive), so `S'` has 0 3-cycles avoiding vertex `m`.
  have hdel : S'.deleteLast = U := by
    have h1 : S'.deleteLast = S.deleteLast.switch X := by
      cases S; unfold S' deleteLast switch Z
      congr 1; funext i j
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.castSucc ≠ j.castSucc := fun e => hij (Fin.castSucc_inj.mp e)
        simp [beq_false_of_ne hij, beq_false_of_ne hne, i.isLt, j.isLt]
    rw [h1, hB, U.switch_involutive X]
  have hz_del : S'.deleteLast.c3 = 0 := (c3_eq_zero_iff_isTransitive _).mpr (by rw [hdel]; exact ht)
  -- Split `S'.c3` at the last vertex `m`.
  unfold c3
  rw [sumFin_succ_eq]
  have hz_a : sumFin (fun b : Fin (m + 1) => sumFin (fun d : Fin (m + 1) =>
      if m < b.val ∧ b.val < d.val then if S'.isC3 ⟨m, Nat.lt_succ_self m⟩ b d then 1 else 0 else 0)) = 0 := by
    rw [sumFin_eq_zero_iff]; intro b; rw [sumFin_eq_zero_iff]; intro d
    have := d.isLt; have : ¬(m < b.val ∧ b.val < d.val) := by omega
    simp only [this, ↓reduceIte]
  rw [hz_a, Nat.add_zero]
  have hsplit_a :
      sumFin (fun a : Fin m => sumFin (fun b : Fin (m + 1) => sumFin (fun d : Fin (m + 1) =>
        if a.castSucc.val < b.val ∧ b.val < d.val then
          if S'.isC3 a.castSucc b d then 1 else 0
        else 0))) =
      S'.deleteLast.c3 +
      sumFin (fun a : Fin m => sumFin (fun b : Fin m =>
        if a.val < b.val then if S'.isC3 a.castSucc b.castSucc ⟨m, Nat.lt_succ_self m⟩ then 1 else 0 else 0)) := by
    have hadd2 : ∀ f g : Fin m → Fin m → Nat,
        sumFin (fun a => sumFin (fun b => f a b)) + sumFin (fun a => sumFin (fun b => g a b)) =
        sumFin (fun a => sumFin (fun b => f a b + g a b)) := by
      intro f g; rw [← sumFin_add]; refine sumFin_congr fun a => (sumFin_add _ _).symm
    unfold c3
    rw [hadd2]
    refine sumFin_congr fun a => ?_
    rw [sumFin_succ_eq]
    have hz_b : sumFin (fun d : Fin (m + 1) =>
        if a.castSucc.val < m ∧ m < d.val then
          if S'.isC3 a.castSucc ⟨m, Nat.lt_succ_self m⟩ d then 1 else 0
        else 0) = 0 := by
      rw [sumFin_eq_zero_iff]; intro d
      have := d.isLt; have : ¬(a.castSucc.val < m ∧ m < d.val) := by omega
      simp only [this, ↓reduceIte]
    rw [hz_b, Nat.add_zero]
    refine sumFin_congr fun b => ?_
    rw [sumFin_succ_eq]
    have hb_lt : b.val < m := b.isLt
    simp only [Fin.val_castSucc, hb_lt, and_true]
    rfl
  rw [hsplit_a, hz_del, Nat.zero_add]
  -- Evaluate `S'.isC3 a.castSucc b.castSucc ⟨m, _⟩` for `a < b`.
  have htriple : ∀ a b : Fin m, a ≠ b →
      S'.isC3 a.castSucc b.castSucc ⟨m, Nat.lt_succ_self m⟩ =
      ((U.adj a b && (X a == c) && (X b == !c)) ||
       (U.adj b a && (X b == c) && (X a == !c))) := by
    intro a b hab
    have h_ab : S'.adj a.castSucc b.castSucc = U.adj a b := by
      change S'.deleteLast.adj a b = U.adj a b; rw [hdel]
    have h_ba : S'.adj b.castSucc a.castSucc = U.adj b a := by
      change S'.deleteLast.adj b a = U.adj b a; rw [hdel]
    have hne_a : a.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := fun e => by
      have : a.val = m := congrArg Fin.val e; omega
    have hne_b : b.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := fun e => by
      have : b.val = m := congrArg Fin.val e; omega
    have hma : S'.adj ⟨m, Nat.lt_succ_self m⟩ a.castSucc = (c == X a) := by
      unfold S' switch Z
      have hbeq : ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) == a.castSucc) = false :=
        beq_false_of_ne hne_a.symm
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hs a, Nat.lt_irrefl, ↓reduceDIte,
        Fin.val_castSucc, a.isLt]
      cases c <;> cases X a <;> rfl
    have hmb : S'.adj ⟨m, Nat.lt_succ_self m⟩ b.castSucc = (c == X b) := by
      unfold S' switch Z
      have hbeq : ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) == b.castSucc) = false :=
        beq_false_of_ne hne_b.symm
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hs b, Nat.lt_irrefl, ↓reduceDIte,
        Fin.val_castSucc, b.isLt]
      cases c <;> cases X b <;> rfl
    have ham : S'.adj a.castSucc ⟨m, Nat.lt_succ_self m⟩ = !(c == X a) := by
      rw [S'.antisymm _ _ hne_a, hma]
    have hbm : S'.adj b.castSucc ⟨m, Nat.lt_succ_self m⟩ = !(c == X b) := by
      rw [S'.antisymm _ _ hne_b, hmb]
    unfold isC3
    rw [h_ab, h_ba, hma, hmb, ham, hbm]
    have hanti := U.antisymm a b hab
    rw [hanti]
    cases U.adj b a <;> cases X a <;> cases X b <;> cases c <;> rfl
  -- Match `∑_{a < b} isC3(a, b, m)` to `invCount U X c` by splitting `invCount` into `a < b` and `b < a`.
  unfold invCount
  have hdiag : ∀ a b : Fin m,
      (if U.adj a b = true ∧ X a = c ∧ X b = !c then 1 else 0) =
      (if a.val < b.val then if U.adj a b = true ∧ X a = c ∧ X b = !c then 1 else 0 else 0) +
      (if b.val < a.val then if U.adj a b = true ∧ X a = c ∧ X b = !c then 1 else 0 else 0) := by
    intro a b
    by_cases h1 : a.val < b.val
    · have h2 : ¬(b.val < a.val) := by omega
      simp [h1, h2]
    · by_cases h2 : b.val < a.val
      · simp [h1, h2]
      · have heq : a = b := Fin.ext (by omega); subst heq; simp [U.irrefl a]
  have hinv_split :
      sumFin (fun a : Fin m => sumFin (fun b : Fin m =>
        if U.adj a b = true ∧ X a = c ∧ X b = !c then 1 else 0)) =
      sumFin (fun a : Fin m => sumFin (fun b : Fin m =>
        if a.val < b.val then if U.adj a b = true ∧ X a = c ∧ X b = !c then 1 else 0 else 0)) +
      sumFin (fun a : Fin m => sumFin (fun b : Fin m =>
        if a.val < b.val then if U.adj b a = true ∧ X b = c ∧ X a = !c then 1 else 0 else 0)) := by
    rw [sumFin_congr fun a => sumFin_congr fun b => hdiag a b]
    have hadd2 : ∀ f g : Fin m → Fin m → Nat,
        sumFin (fun a => sumFin (fun b => f a b + g a b)) =
        sumFin (fun a => sumFin (fun b => f a b)) + sumFin (fun a => sumFin (fun b => g a b)) := by
      intro f g; rw [← sumFin_add]; refine sumFin_congr fun a => sumFin_add _ _
    rw [hadd2]; congr 1; exact sumFin_comm _
  rw [hinv_split]
  have hadd2 : ∀ f g : Fin m → Fin m → Nat,
      sumFin (fun a => sumFin (fun b => f a b)) + sumFin (fun a => sumFin (fun b => g a b)) =
      sumFin (fun a => sumFin (fun b => f a b + g a b)) := by
    intro f g; rw [← sumFin_add]; refine sumFin_congr fun a => (sumFin_add _ _).symm
  rw [hadd2]
  refine sumFin_congr fun a => sumFin_congr fun b => ?_
  by_cases hab : a.val < b.val
  · have hne : a ≠ b := fun e => by subst e; omega
    simp only [hab, ↓reduceIte, htriple a b hne]
    have hanti := U.antisymm a b hne
    rw [hanti]
    cases U.adj b a <;> cases X a <;> cases X b <;> cases c <;> rfl
  · simp [hab]

/-- Pattern 4 witness: when `U` is transitive with sink `s` and source `u0 ≠ s`, and `X u0 = X s = c`
    while `X w = !c` for all `w ∉ {u0, s}`, switching `S` (source-last over `U.switch X`) at the
    single vertex `u0.castSucc` yields `(S.switch (· == u0.castSucc)).c3 = 1`. -/
theorem c3_switch_pattern4_eq_one {m : Nat} (S : Tournament (m + 1)) (hs : S.IsSourceLast)
    (U : Tournament m) (ht : U.IsTransitive) (X : Fin m → Bool)
    (hB : S.deleteLast = U.switch X)
    (s u0 : Fin m) (hne_su : u0 ≠ s)
    (hsink : ∀ w, w ≠ s → U.adj w s = true)
    (hsrc : ∀ w, w ≠ u0 → U.adj u0 w = true)
    (hX_u0 : X u0 = X s) (hX_mid : ∀ w, w ≠ u0 → w ≠ s → X w = !X s) :
    (S.switch (fun u : Fin (m + 1) => u == u0.castSucc)).c3 = 1 := by
  let Z : Fin (m + 1) → Bool := fun u => u == u0.castSucc
  let S' := S.switch Z
  -- On `Fin m`, `S'.deleteLast = U.switch (fun w => w == s)` (which makes `s` a source and keeps `U \ {s}` transitive!).
  have hdel_eq : S'.deleteLast = U.switch (fun w : Fin m => w == s) := by
    have h1 : S'.deleteLast = (U.switch X).switch (fun w : Fin m => w == u0) := by
      rw [← hB]; rfl
    rw [h1, U.switch_comp]
    cases hxs : X s
    · have hfun : (fun w : Fin m => xor (X w) (w == u0)) = (fun w : Fin m => !(w == s)) := by
        funext w
        by_cases hw0 : w = u0
        · rw [hw0, hX_u0, hxs, beq_self_eq_true, beq_false_of_ne hne_su]; rfl
        · by_cases hws : w = s
          · rw [hws, hxs, beq_self_eq_true, beq_false_of_ne hne_su.symm]; rfl
          · rw [hX_mid w hw0 hws, hxs, beq_false_of_ne hw0, beq_false_of_ne hws]; rfl
      rw [hfun]; exact U.switch_compl (fun w => w == s)
    · have hfun : (fun w : Fin m => xor (X w) (w == u0)) = (fun w : Fin m => w == s) := by
        funext w
        by_cases hw0 : w = u0
        · rw [hw0, hX_u0, hxs, beq_self_eq_true, beq_false_of_ne hne_su]; rfl
        · by_cases hws : w = s
          · rw [hws, hxs, beq_self_eq_true, beq_false_of_ne hne_su.symm]; rfl
          · rw [hX_mid w hw0 hws, hxs, beq_false_of_ne hw0, beq_false_of_ne hws]; rfl
      rw [hfun]
  -- `S'.deleteLast` is transitive (since `s` is a source in `U.switch (· == s)` and `U \ {s}` is unchanged).
  have hdel_trans : S'.deleteLast.IsTransitive := by
    rw [hdel_eq]
    intro a b c hab hbc
    by_cases ha : a = s
    · rw [ha] at hab ⊢
      by_cases hc : c = s
      · rw [hc] at hbc
        have hne_bs : b ≠ s := fun e => by rw [e, (U.switch _).irrefl] at hab; exact Bool.noConfusion hab
        rw [(U.switch _).antisymm b s hne_bs, hab] at hbc; exact Bool.noConfusion hbc
      · unfold switch
        simp only [beq_false_of_ne (Ne.symm hc), Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          beq_false_of_ne hc]
        rw [U.antisymm s c (Ne.symm hc), hsink c hc]; rfl
    · by_cases hb : b = s
      · rw [hb] at hab
        unfold switch at hab
        simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hsink a ha] at hab
        exact Bool.noConfusion hab
      · by_cases hc : c = s
        · rw [hc] at hbc
          unfold switch at hbc
          simp only [beq_false_of_ne hb, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hsink b hb] at hbc
          exact Bool.noConfusion hbc
        · unfold switch at hab hbc ⊢
          simp only [beq_false_of_ne ha, beq_false_of_ne hb, beq_false_of_ne hc, beq_self_eq_true,
            ↓reduceIte] at hab hbc ⊢
          by_cases h1 : a = b
          · rw [h1, beq_self_eq_true] at hab; exact Bool.noConfusion hab
          · by_cases h2 : b = c
            · rw [h2, beq_self_eq_true] at hbc; exact Bool.noConfusion hbc
            · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hab
              simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at hbc
              have hac : U.adj a c = true := ht a b c hab hbc
              have h3 : a ≠ c := fun e => by rw [e, U.irrefl c] at hac; exact Bool.noConfusion hac
              simp only [beq_false_of_ne h3, Bool.false_eq_true, ↓reduceIte, hac]
  have hz_del : S'.deleteLast.c3 = 0 := (c3_eq_zero_iff_isTransitive _).mpr hdel_trans
  -- Split `S'.c3` at vertex `m` (same as above).
  unfold c3
  rw [sumFin_succ_eq]
  have hz_a : sumFin (fun b : Fin (m + 1) => sumFin (fun d : Fin (m + 1) =>
      if m < b.val ∧ b.val < d.val then if S'.isC3 ⟨m, Nat.lt_succ_self m⟩ b d then 1 else 0 else 0)) = 0 := by
    rw [sumFin_eq_zero_iff]; intro b; rw [sumFin_eq_zero_iff]; intro d
    have := d.isLt; have : ¬(m < b.val ∧ b.val < d.val) := by omega
    simp only [this, ↓reduceIte]
  rw [hz_a, Nat.add_zero]
  have hsplit_a :
      sumFin (fun a : Fin m => sumFin (fun b : Fin (m + 1) => sumFin (fun d : Fin (m + 1) =>
        if a.castSucc.val < b.val ∧ b.val < d.val then
          if S'.isC3 a.castSucc b d then 1 else 0
        else 0))) =
      S'.deleteLast.c3 +
      sumFin (fun a : Fin m => sumFin (fun b : Fin m =>
        if a.val < b.val then if S'.isC3 a.castSucc b.castSucc ⟨m, Nat.lt_succ_self m⟩ then 1 else 0 else 0)) := by
    have hadd2 : ∀ f g : Fin m → Fin m → Nat,
        sumFin (fun a => sumFin (fun b => f a b)) + sumFin (fun a => sumFin (fun b => g a b)) =
        sumFin (fun a => sumFin (fun b => f a b + g a b)) := by
      intro f g; rw [← sumFin_add]; refine sumFin_congr fun a => (sumFin_add _ _).symm
    unfold c3; rw [hadd2]
    refine sumFin_congr fun a => ?_
    rw [sumFin_succ_eq]
    have hz_b : sumFin (fun d : Fin (m + 1) =>
        if a.castSucc.val < m ∧ m < d.val then
          if S'.isC3 a.castSucc ⟨m, Nat.lt_succ_self m⟩ d then 1 else 0
        else 0) = 0 := by
      rw [sumFin_eq_zero_iff]; intro d
      have := d.isLt; have : ¬(a.castSucc.val < m ∧ m < d.val) := by omega
      simp only [this, ↓reduceIte]
    rw [hz_b, Nat.add_zero]
    refine sumFin_congr fun b => ?_
    rw [sumFin_succ_eq]
    have hb_lt : b.val < m := b.isLt
    simp only [Fin.val_castSucc, hb_lt, and_true]; rfl
  rw [hsplit_a, hz_del, Nat.zero_add]
  -- Show that for `a < b`, `S'.isC3 a.castSucc b.castSucc ⟨m, _⟩ = true ↔ (a = u0 ∧ b = s) ∨ (a = s ∧ b = u0)`.
  have hchar : ∀ a b : Fin m, a.val < b.val →
      S'.isC3 a.castSucc b.castSucc ⟨m, Nat.lt_succ_self m⟩ =
      ((a == u0 && b == s) || (a == s && b == u0)) := by
    intro a b hab
    have hne : a ≠ b := fun e => by subst e; omega
    have hne_a : a.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := fun e => by
      have : a.val = m := congrArg Fin.val e; omega
    have hne_b : b.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := fun e => by
      have : b.val = m := congrArg Fin.val e; omega
    have hma : S'.adj ⟨m, Nat.lt_succ_self m⟩ a.castSucc = !(a == u0) := by
      unfold S' switch Z
      have hne_mu : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ u0.castSucc := fun e => by
        have : m = u0.val := congrArg Fin.val e; omega
      have ba : (a.castSucc == u0.castSucc) = (a == u0) := by
        by_cases e : a = u0
        · subst e; simp
        · simp [beq_false_of_ne e, beq_false_of_ne (fun h => e (Fin.castSucc_inj.mp h))]
      simp only [beq_false_of_ne hne_a.symm, Bool.false_eq_true, ↓reduceIte, hs a,
        beq_false_of_ne hne_mu, ba]
      cases a == u0 <;> rfl
    have hmb : S'.adj ⟨m, Nat.lt_succ_self m⟩ b.castSucc = !(b == u0) := by
      unfold S' switch Z
      have hne_mu : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ u0.castSucc := fun e => by
        have : m = u0.val := congrArg Fin.val e; omega
      have bb : (b.castSucc == u0.castSucc) = (b == u0) := by
        by_cases e : b = u0
        · subst e; simp
        · simp [beq_false_of_ne e, beq_false_of_ne (fun h => e (Fin.castSucc_inj.mp h))]
      simp only [beq_false_of_ne hne_b.symm, Bool.false_eq_true, ↓reduceIte, hs b,
        beq_false_of_ne hne_mu, bb]
      cases b == u0 <;> rfl
    have ham : S'.adj a.castSucc ⟨m, Nat.lt_succ_self m⟩ = (a == u0) := by
      rw [S'.antisymm _ _ hne_a, hma, Bool.not_not]
    have hbm : S'.adj b.castSucc ⟨m, Nat.lt_succ_self m⟩ = (b == u0) := by
      rw [S'.antisymm _ _ hne_b, hmb, Bool.not_not]
    have h_ab : S'.adj a.castSucc b.castSucc = (U.switch (fun w => w == s)).adj a b := by
      change S'.deleteLast.adj a b = _; rw [hdel_eq]
    have h_ba : S'.adj b.castSucc a.castSucc = (U.switch (fun w => w == s)).adj b a := by
      change S'.deleteLast.adj b a = _; rw [hdel_eq]
    unfold isC3
    rw [h_ab, h_ba, hma, hmb, ham, hbm]
    by_cases hau : a = u0
    · rw [hau]
      have hbu : b ≠ u0 := fun e => hne (hau.trans e.symm)
      have h1 : (U.switch (fun w => w == s)).adj b u0 = (b == s) := by
        unfold switch
        simp only [beq_false_of_ne hbu, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hne_su]
        by_cases hbs : b = s
        · rw [hbs, beq_self_eq_true]
          have hsu : U.adj s u0 = false := by
            rw [U.antisymm s u0 hne_su.symm, hsrc s hne_su.symm]; rfl
          simp [hsu]
        · have hbu_f : U.adj b u0 = false := by
            rw [U.antisymm b u0 hbu, hsrc b hbu]; rfl
          simp [beq_false_of_ne hbs, hbu_f]
      simp [beq_false_of_ne hbu, beq_false_of_ne hne_su, h1]
    · by_cases hbu : b = u0
      · rw [hbu]
        have h1 : (U.switch (fun w => w == s)).adj a u0 = (a == s) := by
          unfold switch
          simp only [beq_false_of_ne hau, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hne_su]
          by_cases has : a = s
          · rw [has, beq_self_eq_true]
            have hsu : U.adj s u0 = false := by
              rw [U.antisymm s u0 hne_su.symm, hsrc s hne_su.symm]; rfl
            simp [hsu]
          · have hau_f : U.adj a u0 = false := by
              rw [U.antisymm a u0 hau, hsrc a hau]; rfl
            simp [beq_false_of_ne has, hau_f]
        simp [beq_false_of_ne hau, beq_false_of_ne hne_su, h1]
      · simp [beq_false_of_ne hau, beq_false_of_ne hbu]
  -- Evaluate the sum: exactly one pair `(min u0 s, max u0 s)` contributes 1.
  have hsum_pair : ∀ (p q : Fin m), p.val < q.val →
      sumFin (fun a : Fin m => sumFin (fun b : Fin m =>
        if a.val < b.val then if (a == p && b == q) || (a == q && b == p) then 1 else 0 else 0)) = 1 := by
    intro p q hpq
    have hpt : ∀ a b : Fin m,
        (if a.val < b.val then if (a == p && b == q) || (a == q && b == p) then 1 else 0 else 0) =
        if a = p ∧ b = q then 1 else 0 := by
      intro a b
      by_cases h : a = p ∧ b = q
      · rcases h with ⟨rfl, rfl⟩; simp [hpq]
      · by_cases hab : a.val < b.val
        · have hnot : ((a == p && b == q) || (a == q && b == p)) = false := by
            cases hap : a == p <;> cases hbq : b == q <;> cases haq : a == q <;> cases hbp : b == p <;> simp_all
            · omega
          simp [h, hab, hnot]
        · simp [h, hab]
    rw [sumFin_congr fun a => sumFin_congr fun b => hpt a b]
    have hinner : ∀ a : Fin m, sumFin (fun b : Fin m => if a = p ∧ b = q then 1 else 0) =
        if a = p then 1 else 0 := by
      intro a
      by_cases ha : a = p
      · simp only [ha, true_and, ↓reduceIte]; exact sumFin_single q 1
      · simp only [ha, false_and, ↓reduceIte]; rw [sumFin_eq_zero_iff]; intro b; rfl
    rw [sumFin_congr fun a => hinner a]
    exact sumFin_single p 1
  have hrew :
      sumFin (fun a : Fin m => sumFin (fun b : Fin m =>
        if a.val < b.val then if S'.isC3 a.castSucc b.castSucc ⟨m, Nat.lt_succ_self m⟩ then 1 else 0 else 0)) =
      sumFin (fun a : Fin m => sumFin (fun b : Fin m =>
        if a.val < b.val then if (a == u0 && b == s) || (a == s && b == u0) then 1 else 0 else 0)) := by
    refine sumFin_congr fun a => sumFin_congr fun b => ?_
    by_cases hab : a.val < b.val
    · simp only [hab, ↓reduceIte, hchar a b hab]
    · simp only [hab, ↓reduceIte]
  rw [hrew]
  by_cases hlt : u0.val < s.val
  · exact hsum_pair u0 s hlt
  · have hgt : s.val < u0.val := by
      have : u0.val ≠ s.val := fun e => hne_su (Fin.ext e); omega
    have hcomm :
        sumFin (fun a : Fin m => sumFin (fun b : Fin m =>
          if a.val < b.val then if (a == u0 && b == s) || (a == s && b == u0) then 1 else 0 else 0)) =
        sumFin (fun a : Fin m => sumFin (fun b : Fin m =>
          if a.val < b.val then if (a == s && b == u0) || (a == u0 && b == s) then 1 else 0 else 0)) := by
      refine sumFin_congr fun a => sumFin_congr fun b => ?_
      by_cases hab : a.val < b.val
      · simp only [hab, ↓reduceIte, Bool.or_comm]
      · simp only [hab, ↓reduceIte]
    rw [hcomm]
    exact hsum_pair s u0 hgt

/-! ### Core Dichotomy for `(U.switch X).c3 = m - 2` -/

/-- Structural dichotomy for the equality case of the alternating-triple lower bound:
    If `U : Tournament m` (`m >= 4`) is transitive and `(U.switch X).c3 = m - 2`, then either
    `invCount U X false = 1`, or `invCount U X true = 1`, or `X` is a Pattern-4 boundary mask
    (taking value `c` only on the unique source `u0` and unique sink `s` of `U`, and `!c` elsewhere). -/
theorem transitive_switch_c3_eq_dichotomy {m : Nat} (hm : 4 ≤ m) (U : Tournament m)
    (ht : U.IsTransitive) (X : Fin m → Bool) (hc3 : (U.switch X).c3 = m - 2) :
    invCount U X false = 1 ∨ invCount U X true = 1 ∨
    ∃ s u0 : Fin m, u0 ≠ s ∧
      (∀ w, w ≠ s → U.adj w s = true) ∧
      (∀ w, w ≠ u0 → U.adj u0 w = true) ∧
      X u0 = X s ∧
      (∀ w, w ≠ u0 → w ≠ s → X w = !X s) := by
  cases m with
  | zero => omega
  | succ n =>
    have hn3 : 3 ≤ n := by omega
    rcases exists_sink_of_isTransitive U ht with ⟨s, hs⟩
    let U' := U.deleteAt s
    let X' : Fin n → Bool := fun i => X (embedSkip s i)
    have ht' : U'.IsTransitive := deleteAt_isTransitive U ht s
    have hdecomp := c3_switch_sink_decomp U ht X s hs
    have hinv_eq := invCount_sink_eq U X s hs
    have hdecomp' : (U.switch X).c3 = (U'.switch X').c3 + invCount U' X' (X s) := hdecomp
    have hinv_eq' : invCount U X (X s) = invCount U' X' (X s) := hinv_eq
    by_cases hc3' : (U'.switch X').c3 = 0
    · -- Case A: `(U'.switch X').c3 = 0`, so `invCount U' X' (X s) = n - 1`.
      have hinv_val : invCount U' X' (X s) = n - 1 := by omega
      -- Since `U'.switch X'` has NO 3-cycles, every `c`-vertex beats every `!c`-vertex in `U'`.
      have hno_c3 : ∀ p q r : Fin n,
          U'.adj p q = true → U'.adj q r = true → U'.adj p r = true →
          ¬(X' p = X' r ∧ X' q ≠ X' p) := by
        intro p q r hpq hqr hpr ⟨hprX, hqpX⟩
        have hch : (U'.switch X').isC3 p q r = true := by
          rw [isC3_switch_of_chain U' X' p q r hpq hqr hpr]
          cases hp : X' p <;> cases hq : X' q <;> cases hr : X' r <;>
            rw [hp, hr] at hprX <;> rw [hp, hq] at hqpX <;>
            first | rfl | exact Bool.noConfusion hprX | exact absurd rfl hqpX
        have hne_pr : p ≠ r := fun e => by rw [e, U'.irrefl r] at hpr; exact Bool.noConfusion hpr
        have htr := (c3_eq_zero_iff_isTransitive (U'.switch X')).mp hc3'
        unfold isC3 at hch
        rcases Bool.or_eq_true_iff.mp hch with h1 | h2
        · rcases Bool.and_eq_true_iff.mp h1 with ⟨h12, hrp⟩
          rcases Bool.and_eq_true_iff.mp h12 with ⟨hpq', hqr'⟩
          have hpr' := htr p q r hpq' hqr'
          rw [(U'.switch X').antisymm r p (Ne.symm hne_pr), hpr'] at hrp
          exact Bool.noConfusion hrp
        · rcases Bool.and_eq_true_iff.mp h2 with ⟨h12, hpr'⟩
          rcases Bool.and_eq_true_iff.mp h12 with ⟨hqp', hrq'⟩
          have hrp := htr r q p hrq' hqp'
          rw [(U'.switch X').antisymm r p (Ne.symm hne_pr), hpr'] at hrp
          exact Bool.noConfusion hrp
      -- There exists at least one `(u0, v0)` with `U'.adj u0 v0 = true`, `X' u0 = X s`, `X' v0 = !X s`.
      have hex_pair : ∃ u0 v0 : Fin n, U'.adj u0 v0 = true ∧ X' u0 = X s ∧ X' v0 = !X s := by
        apply Classical.byContradiction; intro hnone
        have hz : invCount U' X' (X s) = 0 := by
          unfold invCount
          rw [sumFin_eq_zero_iff]; intro u; rw [sumFin_eq_zero_iff]; intro v
          by_cases h : U'.adj u v = true ∧ X' u = X s ∧ X' v = !X s
          · exfalso; exact hnone ⟨u, v, h.1, h.2.1, h.2.2⟩
          · simp [h]
        omega
      rcases hex_pair with ⟨u0, v0, hu0v0, hXu0, hXv0⟩
      -- Every `u` with `X' u = X s` beats every `v` with `X' v = !X s` in `U'`.
      have hall_beats : ∀ u v : Fin n, X' u = X s → X' v = !X s → U'.adj u v = true := by
        intro u v hXu hXv
        have hne_uv : u ≠ v := fun e => by rw [← e, hXu] at hXv; cases hxs : X s <;> rw [hxs] at hXv <;> exact Bool.noConfusion hXv
        apply Classical.byContradiction; intro hnot
        have hvu : U'.adj v u = true := by
          rw [U'.antisymm v u hne_uv.symm, Bool.eq_false_iff.mpr hnot]; rfl
        have hne_v0u : v0 ≠ u := fun e => by have h1 := hXv0; rw [e, hXu] at h1; cases hxs : X s <;> rw [hxs] at h1 <;> exact Bool.noConfusion h1
        have huv0 : U'.adj u v0 = true := by
          by_cases h : U'.adj v0 u = true
          · exfalso
            exact hno_c3 u0 v0 u hu0v0 h (ht' u0 v0 u hu0v0 h)
              ⟨hXu0.trans hXu.symm, by rw [hXv0, hXu0]; cases X s <;> simp⟩
          · rw [U'.antisymm u v0 hne_v0u.symm, Bool.eq_false_iff.mpr h]; rfl
        have hne_u0v : u0 ≠ v := fun e => by rw [e, hXv] at hXu0; cases hxs : X s <;> rw [hxs] at hXu0 <;> exact Bool.noConfusion hXu0
        have hvu0 : U'.adj v u0 = true := by
          by_cases h : U'.adj u0 v = true
          · exfalso
            exact hno_c3 u0 v u h hvu (ht' u0 v u h hvu)
              ⟨hXu0.trans hXu.symm, by rw [hXv, hXu0]; cases X s <;> simp⟩
          · rw [U'.antisymm v u0 hne_u0v.symm, Bool.eq_false_iff.mpr h]; rfl
        exact hno_c3 v u0 v0 hvu0 hu0v0 (ht' v u0 v0 hvu0 hu0v0)
          ⟨hXv.trans hXv0.symm, by rw [hXu0, hXv]; cases X s <;> simp⟩
      -- Count `a = #{u : X' u = X s}` and `b = #{v : X' v = !X s}`.
      let a := sumFin (fun u : Fin n => if X' u = X s then 1 else 0)
      let b := sumFin (fun v : Fin n => if X' v = !X s then 1 else 0)
      have hab_sum : a + b = n := by
        unfold a b; rw [← sumFin_add]
        have h1 : sumFin (fun u : Fin n => (if X' u = X s then 1 else 0) + (if X' u = !X s then 1 else 0)) =
                  sumFin (fun _ : Fin n => 1) := by
          refine sumFin_congr fun u => ?_
          cases X' u <;> cases X s <;> rfl
        rw [h1, sumFin_const 1, Nat.mul_one]
      have hinv_prod : invCount U' X' (X s) = a * b := by
        unfold invCount a b
        have hinner : ∀ u : Fin n,
            sumFin (fun v : Fin n => if U'.adj u v = true ∧ X' u = X s ∧ X' v = !X s then 1 else 0) =
            (if X' u = X s then 1 else 0) * sumFin (fun v : Fin n => if X' v = !X s then 1 else 0) := by
          intro u
          by_cases hXu : X' u = X s
          · simp only [hXu, ↓reduceIte, Nat.one_mul]
            refine sumFin_congr fun v => ?_
            by_cases hXv : X' v = !X s
            · simp [hall_beats u v hXu hXv, hXv]
            · simp [hXv]
          · simp only [hXu, ↓reduceIte, Nat.zero_mul]
            rw [sumFin_eq_zero_iff]; intro v; simp
        rw [sumFin_congr fun u => hinner u]
        -- Pull constant `sumFin (fun v => ...)` out of `sumFin u`.
        have hmul_out : ∀ {k : Nat} (f : Fin k → Nat) (c : Nat),
            sumFin (fun i => f i * c) = sumFin f * c := by
          intro k f c
          induction k with
          | zero => simp [sumFin]
          | succ k ih =>
            rw [sumFin_succ_eq, sumFin_succ_eq, ih, Nat.add_mul]
        exact hmul_out _ _
      -- From `a * b = n - 1` and `a + b = n`, we have `a = 1 ∨ b = 1`!
      have ha_pos : 1 ≤ a := by
        have := sumFin_ge_of_witness (fun u : Fin n => if X' u = X s then 1 else 0) u0
        simp [hXu0] at this; exact this
      have hb_pos : 1 ≤ b := by
        have := sumFin_ge_of_witness (fun v : Fin n => if X' v = !X s then 1 else 0) v0
        simp [hXv0] at this; exact this
      have hab_eq : a = 1 ∨ b = 1 := by
        apply Classical.byContradiction; intro hneither
        have ha2 : 2 ≤ a := by omega
        have hb2 : 2 ≤ b := by omega
        have hge : a + b ≤ a * b := by
          have h1 : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha2
          have h2 : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb2
          omega
        omega
      rcases hab_eq with ha1 | hb1
      · -- `a = 1`: `u0` is the UNIQUE vertex in `U'` with `X' u0 = X s`, so Pattern 4 holds!
        right; right
        have hu0_uniq : ∀ u : Fin n, X' u = X s → u = u0 := by
          intro u hXu
          apply Classical.byContradiction; intro hne
          have hge2 : 2 ≤ a := by
            unfold a
            have hle : sumFin (fun w : Fin n => (if w = u then 1 else 0) + (if w = u0 then 1 else 0)) ≤
                       sumFin (fun w : Fin n => if X' w = X s then 1 else 0) := by
              refine sumFin_le_sumFin _ _ fun w => ?_
              by_cases h1 : w = u
              · subst h1; simp [hne, hXu]
              · by_cases h2 : w = u0
                · subst h2; simp [h1, hXu0]
                · simp [h1, h2]
            rw [sumFin_add, sumFin_single u 1, sumFin_single u0 1] at hle
            exact hle
          omega
        refine ⟨s, embedSkip s u0, embedSkip_ne s u0, hs, ?_, hXu0, ?_⟩
        · intro w hwu
          by_cases hws : w = s
          · rw [hws]; exact hs (embedSkip s u0) (embedSkip_ne s u0)
          · rcases embedSkip_surj s w hws with ⟨i, rfl⟩
            have hi_ne : i ≠ u0 := fun e => hwu (by rw [e])
            have hXi : X' i = !X s := by
              cases h : X' i <;> cases hxs : X s
              · exfalso; exact hi_ne (hu0_uniq i (by rw [h, hxs]))
              · rfl
              · rfl
              · exfalso; exact hi_ne (hu0_uniq i (by rw [h, hxs]))
            exact hall_beats u0 i hXu0 hXi
        · intro w hwu hws
          rcases embedSkip_surj s w hws with ⟨i, rfl⟩
          have hi_ne : i ≠ u0 := fun e => hwu (by rw [e])
          cases h : X' i <;> cases hxs : X s
          · exfalso; exact hi_ne (hu0_uniq i (by rw [h, hxs]))
          · exact h
          · exact h
          · exfalso; exact hi_ne (hu0_uniq i (by rw [h, hxs]))
      · -- `b = 1`: `v0` is the UNIQUE vertex in `U'` with `X' v0 = !X s`, so `invCount U X (!X s) = 1`!
        have hv0_uniq : ∀ v : Fin n, X' v = !X s → v = v0 := by
          intro v hXv
          apply Classical.byContradiction; intro hne
          have hge2 : 2 ≤ b := by
            unfold b
            have hle : sumFin (fun w : Fin n => (if w = v then 1 else 0) + (if w = v0 then 1 else 0)) ≤
                       sumFin (fun w : Fin n => if X' w = !X s then 1 else 0) := by
              refine sumFin_le_sumFin _ _ fun w => ?_
              by_cases h1 : w = v
              · subst h1; simp [hne, hXv]
              · by_cases h2 : w = v0
                · subst h2; simp [h1, hXv0]
                · simp [h1, h2]
            rw [sumFin_add, sumFin_single v 1, sumFin_single v0 1] at hle
            exact hle
          omega
        have hinv_not : invCount U X (!X s) = 1 := by
          unfold invCount
          -- Only `(embedSkip s v0, s)` satisfies `U.adj x y ∧ X x = !X s ∧ X y = X s`!
          have hpt : ∀ x y : Fin (n + 1),
              (if U.adj x y = true ∧ X x = !X s ∧ X y = !(!X s) then 1 else 0) =
              if x = embedSkip s v0 ∧ y = s then 1 else 0 := by
            intro x y
            rw [Bool.not_not]
            by_cases hxy : x = embedSkip s v0 ∧ y = s
            · rcases hxy with ⟨hx_eq, hy_eq⟩
              rw [hx_eq, hy_eq]
              have hXv0' : X (embedSkip s v0) = !X s := hXv0
              simp only [hs (embedSkip s v0) (embedSkip_ne s v0), hXv0', and_self, ↓reduceIte]
            · simp only [hxy, ↓reduceIte]
              by_cases hcond : U.adj x y = true ∧ X x = !X s ∧ X y = X s
              · exfalso
                have hxs : x ≠ s := fun e => by
                  have h1 := hcond.2.1; rw [e] at h1; cases h2 : X s <;> rw [h2] at h1 <;> exact Bool.noConfusion h1
                rcases embedSkip_surj s x hxs with ⟨ix, hx_es⟩
                have hix : ix = v0 := hv0_uniq ix (by change X (embedSkip s ix) = !X s; rw [hx_es]; exact hcond.2.1)
                have hx_v0 : x = embedSkip s v0 := by rw [← hx_es, hix]
                have hys : y ≠ s := fun e => hxy ⟨hx_v0, e⟩
                rcases embedSkip_surj s y hys with ⟨iy, hy_es⟩
                have hbeat : U'.adj iy v0 = true := hall_beats iy v0 (by change X (embedSkip s iy) = X s; rw [hy_es]; exact hcond.2.2) hXv0
                have hne_iy : iy ≠ v0 := fun e => by
                  have h1 : X' iy = X s := by change X (embedSkip s iy) = X s; rw [hy_es]; exact hcond.2.2
                  rw [e] at h1; rw [h1] at hXv0; cases h2 : X s <;> rw [h2] at hXv0 <;> exact Bool.noConfusion hXv0
                have hxy_adj : U.adj (embedSkip s v0) (embedSkip s iy) = true := by
                  rw [← hx_v0, hy_es]; exact hcond.1
                have hanti := U.antisymm (embedSkip s v0) (embedSkip s iy)
                  (fun e => hne_iy (embedSkip_inj s e).symm)
                rw [hanti] at hxy_adj
                have hiy_v0 : U.adj (embedSkip s iy) (embedSkip s v0) = true := hbeat
                rw [hiy_v0] at hxy_adj; exact Bool.noConfusion hxy_adj
              · simp [hcond]
          rw [sumFin_congr fun x => sumFin_congr fun y => hpt x y]
          have hinner : ∀ x : Fin (n + 1),
              sumFin (fun y : Fin (n + 1) => if x = embedSkip s v0 ∧ y = s then 1 else 0) =
              if x = embedSkip s v0 then 1 else 0 := by
            intro x
            by_cases hx : x = embedSkip s v0
            · simp only [hx, true_and, ↓reduceIte]; exact sumFin_single s 1
            · simp only [hx, false_and, ↓reduceIte]; rw [sumFin_eq_zero_iff]; intro y; rfl
          rw [sumFin_congr fun u => hinner u]
          exact sumFin_single (embedSkip s v0) 1
        cases hxs : X s
        · right; left; rw [hxs] at hinv_not; exact hinv_not
        · left; rw [hxs] at hinv_not; exact hinv_not
    · -- Case B: `(U'.switch X').c3 > 0`, so `invCount U X (X s) = 1`!
      have hc3'_pos : 0 < (U'.switch X').c3 := by omega
      have hge := c3_switch_transitive_ge U' ht' X' hc3'_pos
      have hinv_pos := invCount_pos_of_c3_pos U' ht' X' hc3'_pos (X s)
      have hinv1 : invCount U X (X s) = 1 := by rw [hinv_eq']; omega
      cases hxs : X s
      · left; rw [hxs] at hinv1; exact hinv1
      · right; left; rw [hxs] at hinv1; exact hinv1

/-! ### Theorem 3: Complete Equality-Rigidity Characterization -/

/-- Forward direction of Theorem 3: for all `k >= 4`, if `T.delta = k - 3`, then `T` is
    Seidel-switching-equivalent to a tournament with a unique directed 3-cycle (`c_3 = 1`). -/
theorem switching_unique_c3_of_delta_eq_gap {k : Nat} (hk : 4 ≤ k) (T : Tournament k)
    (hdelta : T.delta = k - 3) :
    ∃ X : Fin k → Bool, (T.switch X).c3 = 1 := by
  cases k with
  | zero => omega
  | succ m =>
    have hs := T.sourceNorm_isSourceLast
    have hsw : T.sourceNorm.delta = T.delta := by
      unfold sourceNorm; exact delta_switch T T.sourceNormSet
    by_cases hm3 : m = 3
    · -- Base case `k = 4`: `T.sourceNorm` has vertex 3 as a source, so `c4 = 0` and `c3 = Delta = 1`.
      subst hm3
      refine ⟨T.sourceNormSet, ?_⟩
      have hc4 := c4_eq_zero_of_sourceLast_four T.sourceNorm hs
      have hid := delta_identity_add T.sourceNorm
      rw [hc4, ← delta_eq_deltaDirect, hsw, hdelta] at hid
      have h1 : 3 + 1 - 3 = 1 := rfl
      rw [h1, Nat.one_mul, Nat.mul_zero, Nat.zero_add] at hid
      exact hid
    · -- Inductive case `m >= 4`: decompose `T.sourceNorm` via `B := T.sourceNorm.deleteLast`.
      have hm4 : 4 ≤ m := by omega
      have hdecomp := T.sourceNorm.delta_sourceLast_decomp hs
      rw [hsw, hdelta] at hdecomp
      -- `m - 2 = B.c3 + B.delta`
      by_cases hBd : T.sourceNorm.deleteLast.delta = 0
      · -- Case 1: `B.delta = 0`, so `B.c3 = m - 2` and `B` is switching-equivalent to transitive `U`.
        have hBc3 : T.sourceNorm.deleteLast.c3 = m - 2 := by omega
        rcases (delta_eq_zero_iff_switching_transitive T.sourceNorm.deleteLast).mp hBd with ⟨X, hUX⟩
        let U := T.sourceNorm.deleteLast.switch X
        have hB_eq : T.sourceNorm.deleteLast = U.switch X :=
          (T.sourceNorm.deleteLast.switch_involutive X).symm
        have hUc3 : (U.switch X).c3 = m - 2 := by rw [← hB_eq]; exact hBc3
        rcases transitive_switch_c3_eq_dichotomy hm4 U hUX X hUc3 with hinv0 | hinv1 | hpat4
        · -- `invCount U X false = 1`
          let Z : Fin (m + 1) → Bool := fun u => if h : u.val < m then X ⟨u.val, h⟩ else false
          refine ⟨fun u => xor (T.sourceNormSet u) (Z u), ?_⟩
          rw [← T.switch_comp]
          change (T.sourceNorm.switch Z).c3 = 1
          rw [c3_switch_sourceLast_eq_invCount T.sourceNorm hs U hUX X hB_eq false, hinv0]
        · -- `invCount U X true = 1`
          let Z : Fin (m + 1) → Bool := fun u => if h : u.val < m then X ⟨u.val, h⟩ else true
          refine ⟨fun u => xor (T.sourceNormSet u) (Z u), ?_⟩
          rw [← T.switch_comp]
          change (T.sourceNorm.switch Z).c3 = 1
          rw [c3_switch_sourceLast_eq_invCount T.sourceNorm hs U hUX X hB_eq true, hinv1]
        · -- Pattern 4: switch `T.sourceNorm` at single vertex `u0.castSucc`.
          rcases hpat4 with ⟨s, u0, hne_su, hsink, hsrc, hXu0, hXmid⟩
          let Z : Fin (m + 1) → Bool := fun u => u == u0.castSucc
          refine ⟨fun u => xor (T.sourceNormSet u) (Z u), ?_⟩
          rw [← T.switch_comp]
          change (T.sourceNorm.switch Z).c3 = 1
          exact c3_switch_pattern4_eq_one T.sourceNorm hs U hUX X hB_eq s u0 hne_su hsink hsrc hXu0 hXmid
      · -- Case 2: `B.delta > 0`, so by Theorem 2 `B.delta >= m - 3`, hence `B.c3 = 1` and `T.sourceNorm.c3 = 1`.
        have hgap := delta_stability_gap m hm4 T.sourceNorm.deleteLast
        have hBd_ge : m - 3 ≤ T.sourceNorm.deleteLast.delta := by omega
        have hBc3_pos : 1 ≤ T.sourceNorm.deleteLast.c3 := by
          have hid := delta_identity_add T.sourceNorm.deleteLast
          have hne0 : T.sourceNorm.deleteLast.c3 ≠ 0 := by
            intro hc0
            rw [hc0, Nat.mul_zero, ← delta_eq_deltaDirect] at hid
            exact hBd (by omega)
          omega
        have hBc3_eq : T.sourceNorm.deleteLast.c3 = 1 := by omega
        refine ⟨T.sourceNormSet, ?_⟩
        change T.sourceNorm.c3 = 1
        rw [c3_of_sourceLast T.sourceNorm hs, hBc3_eq]

/-- **Theorem 3 (Equality Rigidity)**: For every `k >= 4` and every `k`-vertex tournament `T`,
    `Delta(T) = k - 3` if and only if `T` is Seidel-switching-equivalent to a tournament with a
    unique directed 3-cycle (`c_3 = 1`). -/
theorem delta_eq_gap_iff_switching_unique_c3 {k : Nat} (hk : 4 ≤ k) (T : Tournament k) :
    T.delta = k - 3 ↔ ∃ X : Fin k → Bool, (T.switch X).c3 = 1 :=
  ⟨switching_unique_c3_of_delta_eq_gap hk T, delta_eq_gap_of_switching_unique_c3 T⟩

end Tournament
end TournamentSwitchingStability
