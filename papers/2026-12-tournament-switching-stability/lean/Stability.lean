/-
  Stability.lean — Source-normalization decomposition, Theorem 1
  (switching-transitive characterization of Delta = 0), alternating-triple
  lower bound, and Theorem 2 (sharp quantitative stability gap Delta >= k - 3
  and the second-maximum c_4(D(A)) barrier) in pure-Init Lean 4.37.1.
-/
import Statement

namespace TournamentSwitchingStability
namespace Tournament

/-! ### Deletion of last vertex & source-normalization -/

/-- Delete the last vertex `k` from a `(k + 1)`-vertex tournament. -/
def deleteLast {k : Nat} (T : Tournament (k + 1)) : Tournament k where
  adj u v := T.adj u.castSucc v.castSucc
  irrefl u := T.irrefl u.castSucc
  antisymm u v huv := T.antisymm u.castSucc v.castSucc (fun h => huv (Fin.castSucc_inj.mp h))

/-- Predicate that the last vertex `k` is a source in `T : Tournament (k + 1)`. -/
def IsSourceLast {k : Nat} (T : Tournament (k + 1)) : Prop :=
  ∀ i : Fin k, T.adj ⟨k, Nat.lt_succ_self k⟩ i.castSucc = true

/-- Switching set that normalizes the last vertex `k` into a source. -/
def sourceNormSet {k : Nat} (T : Tournament (k + 1)) : Fin (k + 1) → Bool :=
  fun u => if u.val == k then false else T.adj u ⟨k, Nat.lt_succ_self k⟩

/-- Source-normalized tournament `T.switch (sourceNormSet T)` where vertex `k` is a source. -/
def sourceNorm {k : Nat} (T : Tournament (k + 1)) : Tournament (k + 1) :=
  T.switch (T.sourceNormSet)

theorem sourceNorm_switchingEquiv {k : Nat} (T : Tournament (k + 1)) :
    SwitchingEquiv T T.sourceNorm :=
  ⟨T.sourceNormSet, rfl⟩

theorem sourceNorm_isSourceLast {k : Nat} (T : Tournament (k + 1)) :
    T.sourceNorm.IsSourceLast := by
  intro i
  unfold sourceNorm switch sourceNormSet
  have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i.castSucc := by
    intro h; have hv : k = i.val := congrArg Fin.val h; omega
  have hbeq : ((⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) == i.castSucc) = false := beq_false_of_ne hne
  have hi_ne_k : (i.castSucc.val == k) = false := by
    have : i.castSucc.val ≠ k := by have := i.isLt; simp; omega
    exact beq_false_of_ne this
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hi_ne_k]
  have hanti := T.antisymm ⟨k, Nat.lt_succ_self k⟩ i.castSucc hne
  cases h : T.adj i.castSucc ⟨k, Nat.lt_succ_self k⟩
  · simp [hanti, h]
  · simp [hanti, h]

/-! ### Source-normalization decomposition: `Delta(T) = c3(B) + Delta(B)` -/

theorem isC3pm4_of_sourceLast {k : Nat} (T : Tournament (k + 1)) (hs : T.IsSourceLast)
    (a b c : Fin k) :
    T.isC3pm4 a.castSucc b.castSucc c.castSucc ⟨k, Nat.lt_succ_self k⟩ =
    T.deleteLast.isC3 a b c := by
  have hka := hs a
  have hkb := hs b
  have hkc := hs c
  have hne_a : a.castSucc ≠ ⟨k, Nat.lt_succ_self k⟩ := fun h => by
    have : a.val = k := congrArg Fin.val h; omega
  have hne_b : b.castSucc ≠ ⟨k, Nat.lt_succ_self k⟩ := fun h => by
    have : b.val = k := congrArg Fin.val h; omega
  have hne_c : c.castSucc ≠ ⟨k, Nat.lt_succ_self k⟩ := fun h => by
    have : c.val = k := congrArg Fin.val h; omega
  have hak : T.adj a.castSucc ⟨k, Nat.lt_succ_self k⟩ = false := by
    rw [T.antisymm _ _ hne_a, hka]; rfl
  have hbk : T.adj b.castSucc ⟨k, Nat.lt_succ_self k⟩ = false := by
    rw [T.antisymm _ _ hne_b, hkb]; rfl
  have hck : T.adj c.castSucc ⟨k, Nat.lt_succ_self k⟩ = false := by
    rw [T.antisymm _ _ hne_c, hkc]; rfl
  unfold isC3pm4 c3On4 isC3 deleteLast
  simp only [hka, hkb, hkc, hak, hbk, hck, Bool.and_false, Bool.false_and, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  cases ((T.adj a.castSucc b.castSucc && T.adj b.castSucc c.castSucc && T.adj c.castSucc a.castSucc) ||
         (T.adj b.castSucc a.castSucc && T.adj c.castSucc b.castSucc && T.adj a.castSucc c.castSucc)) <;> rfl

private theorem sumFin_succ {n : Nat} (f : Fin (n + 1) → Nat) :
    sumFin f = sumFin (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ := rfl

/-- Exact decomposition `Delta(T) = c3(deleteLast T) + Delta(deleteLast T)` whenever vertex `k` is a source. -/
theorem delta_sourceLast_decomp {k : Nat} (T : Tournament (k + 1)) (hs : T.IsSourceLast) :
    T.delta = T.deleteLast.c3 + T.deleteLast.delta := by
  rw [delta_eq_deltaDirect, delta_eq_deltaDirect]
  unfold deltaDirect c3
  -- Split the `d` sum into `d < k` (which gives `deleteLast.deltaDirect`) and `d = k` (which gives `deleteLast.c3`).
  have hsplit_d : ∀ a b c : Fin (k + 1),
      sumFin (fun d : Fin (k + 1) =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then
          if T.isC3pm4 a b c d then 1 else 0
        else 0) =
      sumFin (fun d : Fin k =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then
          if T.isC3pm4 a b c d.castSucc then 1 else 0
        else 0) +
      (if a.val < b.val ∧ b.val < c.val ∧ c.val < k then
        if T.isC3pm4 a b c ⟨k, Nat.lt_succ_self k⟩ then 1 else 0
       else 0) := by
    intro a b c; rfl
  have houter :
      sumFin (fun a : Fin (k + 1) => sumFin (fun b : Fin (k + 1) => sumFin (fun c : Fin (k + 1) =>
        sumFin (fun d : Fin (k + 1) =>
          if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then
            if T.isC3pm4 a b c d then 1 else 0
          else 0)))) =
      sumFin (fun a : Fin (k + 1) => sumFin (fun b : Fin (k + 1) => sumFin (fun c : Fin (k + 1) =>
        sumFin (fun d : Fin k =>
          if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then
            if T.isC3pm4 a b c d.castSucc then 1 else 0
          else 0)))) +
      sumFin (fun a : Fin (k + 1) => sumFin (fun b : Fin (k + 1) => sumFin (fun c : Fin (k + 1) =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < k then
          if T.isC3pm4 a b c ⟨k, Nat.lt_succ_self k⟩ then 1 else 0
        else 0))) := by
    have hadd3 : ∀ f g : Fin (k + 1) → Fin (k + 1) → Fin (k + 1) → Nat,
        sumFin (fun a => sumFin (fun b => sumFin (fun c => f a b c + g a b c))) =
        sumFin (fun a => sumFin (fun b => sumFin (fun c => f a b c))) +
        sumFin (fun a => sumFin (fun b => sumFin (fun c => g a b c))) := by
      intro f g
      rw [← sumFin_add]; refine sumFin_congr fun a => ?_
      rw [← sumFin_add]; refine sumFin_congr fun b => ?_
      rw [← sumFin_add]
    rw [← hadd3]
    exact sumFin_congr fun a => sumFin_congr fun b => sumFin_congr fun c => hsplit_d a b c
  rw [houter, Nat.add_comm]
  congr 1
  · -- Term with `d = k`: equals `T.deleteLast.c3`
    rw [sumFin_succ]
    -- When a = k, b = k, or c = k, `a < b < c < k` is impossible.
    have hz_a : sumFin (fun b : Fin (k + 1) => sumFin (fun c : Fin (k + 1) =>
        if k < b.val ∧ b.val < c.val ∧ c.val < k then
          if T.isC3pm4 ⟨k, Nat.lt_succ_self k⟩ b c ⟨k, Nat.lt_succ_self k⟩ then 1 else 0
        else 0)) = 0 := by
      rw [sumFin_eq_zero_iff]; intro b; rw [sumFin_eq_zero_iff]; intro c
      have : ¬(k < b.val ∧ b.val < c.val ∧ c.val < k) := by omega
      simp only [this, ↓reduceIte]
    rw [hz_a, Nat.add_zero]
    refine sumFin_congr fun a => ?_
    rw [sumFin_succ]
    have hz_b : sumFin (fun c : Fin (k + 1) =>
        if a.castSucc.val < k ∧ k < c.val ∧ c.val < k then
          if T.isC3pm4 a.castSucc ⟨k, Nat.lt_succ_self k⟩ c ⟨k, Nat.lt_succ_self k⟩ then 1 else 0
        else 0) = 0 := by
      rw [sumFin_eq_zero_iff]; intro c
      have : ¬(a.castSucc.val < k ∧ k < c.val ∧ c.val < k) := by omega
      simp only [this, ↓reduceIte]
    rw [hz_b, Nat.add_zero]
    refine sumFin_congr fun b => ?_
    rw [sumFin_succ]
    have hz_c : (if a.castSucc.val < b.castSucc.val ∧ b.castSucc.val < k ∧ k < k then
        if T.isC3pm4 a.castSucc b.castSucc ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩ then 1 else 0
        else 0) = 0 := by simp
    rw [hz_c, Nat.add_zero]
    refine sumFin_congr fun c => ?_
    have hc_lt : c.val < k := c.isLt
    simp only [Fin.val_castSucc, hc_lt, and_true, isC3pm4_of_sourceLast T hs a b c]
  · -- Term with `d < k`: equals `T.deleteLast.deltaDirect`
    rw [sumFin_succ]
    have hz_a : sumFin (fun b : Fin (k + 1) => sumFin (fun c : Fin (k + 1) => sumFin (fun d : Fin k =>
        if k < b.val ∧ b.val < c.val ∧ c.val < d.val then
          if T.isC3pm4 ⟨k, Nat.lt_succ_self k⟩ b c d.castSucc then 1 else 0
        else 0))) = 0 := by
      rw [sumFin_eq_zero_iff]; intro b; rw [sumFin_eq_zero_iff]; intro c; rw [sumFin_eq_zero_iff]; intro d
      have := d.isLt; have : ¬(k < b.val ∧ b.val < c.val ∧ c.val < d.val) := by omega
      simp only [this, ↓reduceIte]
    rw [hz_a, Nat.add_zero]
    refine sumFin_congr fun a => ?_
    rw [sumFin_succ]
    have hz_b : sumFin (fun c : Fin (k + 1) => sumFin (fun d : Fin k =>
        if a.castSucc.val < k ∧ k < c.val ∧ c.val < d.val then
          if T.isC3pm4 a.castSucc ⟨k, Nat.lt_succ_self k⟩ c d.castSucc then 1 else 0
        else 0)) = 0 := by
      rw [sumFin_eq_zero_iff]; intro c; rw [sumFin_eq_zero_iff]; intro d
      have := d.isLt; have : ¬(a.castSucc.val < k ∧ k < c.val ∧ c.val < d.val) := by omega
      simp only [this, ↓reduceIte]
    rw [hz_b, Nat.add_zero]
    refine sumFin_congr fun b => ?_
    rw [sumFin_succ]
    have hz_c : sumFin (fun d : Fin k =>
        if a.castSucc.val < b.castSucc.val ∧ b.castSucc.val < k ∧ k < d.val then
          if T.isC3pm4 a.castSucc b.castSucc ⟨k, Nat.lt_succ_self k⟩ d.castSucc then 1 else 0
        else 0) = 0 := by
      rw [sumFin_eq_zero_iff]; intro d
      have := d.isLt; have : ¬(a.castSucc.val < b.castSucc.val ∧ b.castSucc.val < k ∧ k < d.val) := by omega
      simp only [this, ↓reduceIte]
    rw [hz_c, Nat.add_zero]
    refine sumFin_congr fun c => sumFin_congr fun d => ?_
    simp only [Fin.val_castSucc]
    rfl

/-! ### Theorem 1: `Delta(T) = 0 ↔ ∃ X, (T.switch X).IsTransitive` -/

/-- Adding a source vertex to a transitive tournament yields a transitive tournament. -/
theorem isTransitive_of_sourceLast {k : Nat} (T : Tournament (k + 1))
    (hs : T.IsSourceLast) (ht : T.deleteLast.IsTransitive) :
    T.IsTransitive := by
  intro a b c hab hbc
  by_cases ha : a.val < k
  · by_cases hb : b.val < k
    · by_cases hc : c.val < k
      · exact ht ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ hab hbc
      · have hck : c = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := c.isLt; omega)
        subst hck
        have hkb := hs ⟨b.val, hb⟩
        have hne : (⟨b.val, hb⟩ : Fin k).castSucc ≠ ⟨k, Nat.lt_succ_self k⟩ := by
          intro h; have hv : _ = k := congrArg Fin.val h; simp at hv; omega
        have hbk : T.adj b ⟨k, Nat.lt_succ_self k⟩ = false := by
          have hb_eq : b = (⟨b.val, hb⟩ : Fin k).castSucc := Fin.ext rfl
          rw [hb_eq, T.antisymm _ _ hne, hkb]; rfl
        rw [hbk] at hbc; exact Bool.noConfusion hbc
    · have hbk : b = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := b.isLt; omega)
      subst hbk
      have hka := hs ⟨a.val, ha⟩
      have hne : (⟨a.val, ha⟩ : Fin k).castSucc ≠ ⟨k, Nat.lt_succ_self k⟩ := by
        intro h; have hv : _ = k := congrArg Fin.val h; simp at hv; omega
      have hak : T.adj a ⟨k, Nat.lt_succ_self k⟩ = false := by
        have ha_eq : a = (⟨a.val, ha⟩ : Fin k).castSucc := Fin.ext rfl
        rw [ha_eq, T.antisymm _ _ hne, hka]; rfl
      rw [hak] at hab; exact Bool.noConfusion hab
  · have hak : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := a.isLt; omega)
    subst hak
    by_cases hc : c.val < k
    · exact hs ⟨c.val, hc⟩
    · have hck : c = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := c.isLt; omega)
      subst hck
      by_cases hb : b.val < k
      · have hkb := hs ⟨b.val, hb⟩
        have hne : (⟨b.val, hb⟩ : Fin k).castSucc ≠ ⟨k, Nat.lt_succ_self k⟩ := by
          intro h; have hv : _ = k := congrArg Fin.val h; simp at hv; omega
        have hbk : T.adj b ⟨k, Nat.lt_succ_self k⟩ = false := by
          have hb_eq : b = (⟨b.val, hb⟩ : Fin k).castSucc := Fin.ext rfl
          rw [hb_eq, T.antisymm _ _ hne, hkb]; rfl
        rw [hbk] at hbc; exact Bool.noConfusion hbc
      · have hbk : b = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := b.isLt; omega)
        subst hbk; rw [T.irrefl] at hab; exact Bool.noConfusion hab

/-- Theorem 1 (Switching-Class Rigidity): For every `k` and every `k`-vertex tournament `T`,
    `T.delta = 0 ↔ ∃ X, (T.switch X).IsTransitive`. -/
theorem delta_eq_zero_iff_switching_transitive {k : Nat} (T : Tournament k) :
    T.delta = 0 ↔ ∃ X : Fin k → Bool, (T.switch X).IsTransitive := by
  constructor
  · intro hd
    cases k with
    | zero =>
      exact ⟨fun _ => false, fun a => Fin.elim0 a⟩
    | succ m =>
      have hs := T.sourceNorm_isSourceLast
      have hdecomp := T.sourceNorm.delta_sourceLast_decomp hs
      have hsw : T.sourceNorm.delta = 0 := by
        unfold sourceNorm; rw [delta_switch, hd]
      rw [hsw] at hdecomp
      have hc3 : T.sourceNorm.deleteLast.c3 = 0 := by omega
      have ht_del : T.sourceNorm.deleteLast.IsTransitive :=
        (c3_eq_zero_iff_isTransitive _).mp hc3
      exact ⟨T.sourceNormSet, isTransitive_of_sourceLast T.sourceNorm hs ht_del⟩
  · rintro ⟨X, ht⟩
    rw [← delta_switch T X]
    have hc3 : (T.switch X).c3 = 0 := (c3_eq_zero_iff_isTransitive _).mpr ht
    unfold delta
    rw [hc3, Nat.mul_zero, Nat.zero_sub]

/-! ### Alternating-triple lower bound for switched transitive tournaments -/

/-- A triple `{p, q, r}` linearly ordered in a transitive tournament `B` (`p → q → r` and `p → r`)
    forms a 3-cycle in `B.switch X` iff `X p = X r` and `X q ≠ X p`. -/
theorem isC3_switch_of_chain {m : Nat} (B : Tournament m) (X : Fin m → Bool)
    (p q r : Fin m) (hpq : B.adj p q = true) (hqr : B.adj q r = true) (hpr : B.adj p r = true) :
    (B.switch X).isC3 p q r = (decide (X p = X r) && decide (X q ≠ X p)) := by
  have hne_pq : p ≠ q := fun e => by subst e; rw [B.irrefl] at hpq; exact Bool.noConfusion hpq
  have hne_qr : q ≠ r := fun e => by subst e; rw [B.irrefl] at hqr; exact Bool.noConfusion hqr
  have hne_pr : p ≠ r := fun e => by subst e; rw [B.irrefl] at hpr; exact Bool.noConfusion hpr
  have hqp : B.adj q p = false := by rw [B.antisymm q p hne_pq.symm, hpq]; rfl
  have hrq : B.adj r q = false := by rw [B.antisymm r q hne_qr.symm, hqr]; rfl
  have hrp : B.adj r p = false := by rw [B.antisymm r p hne_pr.symm, hpr]; rfl
  unfold isC3 switch
  simp only [beq_false_of_ne hne_pq, beq_false_of_ne hne_pq.symm,
    beq_false_of_ne hne_qr, beq_false_of_ne hne_qr.symm,
    beq_false_of_ne hne_pr, beq_false_of_ne hne_pr.symm,
    Bool.false_eq_true, ↓reduceIte, hpq, hqr, hpr, hqp, hrq, hrp]
  cases X p <;> cases X q <;> cases X r <;> rfl

/-- Helper: count unordered 3-cycles of `T` as `1/6`? No — directly bound `T.c3` from below
    by exhibiting `1 + (m - 3)` pairwise distinct ordered triples!
    Specifically, given distinct `p, q, r : Fin m`, define for each `w : Fin m` a predicate
    indicating that an ordered triple `(a, b, c)` has `{a, b, c} = {p, q, r}` (for `w = p`)
    or contains `w` and two elements of `{p, q, r}` (for `w ∉ {p, q, r}`). -/
private def hasOuterVertex {m : Nat} (p q r w a b c : Fin m) : Bool :=
  (a == w && (b == p || b == q || b == r) && (c == p || c == q || c == r)) ||
  (b == w && (a == p || a == q || a == r) && (c == p || c == q || c == r)) ||
  (c == w && (a == p || a == q || a == r) && (b == p || b == q || b == r))

private def isTripleSet {m : Nat} (p q r a b c : Fin m) : Bool :=
  (a == p || a == q || a == r) &&
  (b == p || b == q || b == r) &&
  (c == p || c == q || c == r)

/-- Any 3 distinct elements `(x, y, z)` with `T.isC3 x y z = true` contribute `1` to `T.c3`
    on their unique sorted permutation. -/
private theorem sumFin3_ge_of_unordered {m : Nat} (P : Fin m → Fin m → Fin m → Bool)
    (hP_symm : ∀ a b c, P a b c = P b c a ∧ P a b c = P a c b)
    (x y z : Fin m) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hP : P x y z = true) :
    1 ≤ sumFin (fun a : Fin m => sumFin (fun b : Fin m => sumFin (fun c : Fin m =>
      if a.val < b.val ∧ b.val < c.val then if P a b c then 1 else 0 else 0))) := by
  have hit : ∀ a b c : Fin m, a.val < b.val → b.val < c.val → P a b c = true →
      1 ≤ sumFin (fun a : Fin m => sumFin (fun b : Fin m => sumFin (fun c : Fin m =>
        if a.val < b.val ∧ b.val < c.val then if P a b c then 1 else 0 else 0))) := by
    intro a b c hab hbc hp
    have h1 := sumFin_ge_of_witness (fun c : Fin m =>
      if a.val < b.val ∧ b.val < c.val then if P a b c then 1 else 0 else 0) c
    have h2 := sumFin_ge_of_witness (fun b : Fin m => sumFin (fun c : Fin m =>
      if a.val < b.val ∧ b.val < c.val then if P a b c then 1 else 0 else 0)) b
    have h3 := sumFin_ge_of_witness (fun a : Fin m => sumFin (fun b : Fin m => sumFin (fun c : Fin m =>
      if a.val < b.val ∧ b.val < c.val then if P a b c then 1 else 0 else 0))) a
    have h0 : 1 ≤ (if a.val < b.val ∧ b.val < c.val then if P a b c = true then 1 else 0 else 0) := by
      simp only [hab, hbc, and_self, hp, ↓reduceIte]; exact Nat.le_refl 1
    exact Nat.le_trans h0 (Nat.le_trans h1 (Nat.le_trans h2 h3))
  have h1 : x.val ≠ y.val := fun e => hxy (Fin.ext e)
  have h2 : x.val ≠ z.val := fun e => hxz (Fin.ext e)
  have h3 : y.val ≠ z.val := fun e => hyz (Fin.ext e)
  by_cases lt_xy : x.val < y.val
  · by_cases lt_yz : y.val < z.val
    · exact hit x y z lt_xy lt_yz hP
    · by_cases lt_xz : x.val < z.val
      · exact hit x z y lt_xz (by omega) (by rw [← (hP_symm x y z).2]; exact hP)
      · exact hit z x y (by omega) lt_xy (by
          rw [← (hP_symm y z x).1, ← (hP_symm x y z).1]; exact hP)
  · by_cases lt_xz : x.val < z.val
    · exact hit y x z (by omega) lt_xz (by
        rw [← (hP_symm y z x).2, ← (hP_symm x y z).1]; exact hP)
    · by_cases lt_yz : y.val < z.val
      · exact hit y z x lt_yz (by omega) (by rw [← (hP_symm x y z).1]; exact hP)
      · exact hit z y x (by omega) (by omega) (by
          rw [← (hP_symm z x y).2, ← (hP_symm y z x).1, ← (hP_symm x y z).1]; exact hP)

/-- Core Alternating-Triple Lower Bound: If `B` is transitive on `m` vertices and
    `(B.switch X).c3 > 0`, then `m - 2 ≤ (B.switch X).c3`. -/
theorem c3_switch_transitive_ge {m : Nat} (B : Tournament m) (ht : B.IsTransitive)
    (X : Fin m → Bool) (hpos : 0 < (B.switch X).c3) :
    m - 2 ≤ (B.switch X).c3 := by
  -- Step 1: Extract a 3-cycle `(a0, b0, c0)` in `B.switch X`.
  have hex : ∃ a b c : Fin m, a.val < b.val ∧ b.val < c.val ∧ (B.switch X).isC3 a b c = true := by
    apply Classical.byContradiction
    intro hnone
    have hz : (B.switch X).c3 = 0 := by
      unfold c3
      rw [sumFin_eq_zero_iff]; intro a
      rw [sumFin_eq_zero_iff]; intro b
      rw [sumFin_eq_zero_iff]; intro c
      by_cases h : a.val < b.val ∧ b.val < c.val
      · simp only [h.1, h.2, and_self, ↓reduceIte]
        cases hc : (B.switch X).isC3 a b c
        · rfl
        · exfalso; exact hnone ⟨a, b, c, h.1, h.2, hc⟩
      · simp [h]
    omega
  rcases hex with ⟨a0, b0, c0, hab0, hbc0, hc3_0⟩
  have hne_ab : a0 ≠ b0 := fun e => by subst e; omega
  have hne_bc : b0 ≠ c0 := fun e => by subst e; omega
  have hne_ac : a0 ≠ c0 := fun e => by subst e; omega
  -- Step 2: Sort `{a0, b0, c0}` in the transitive order of `B` into `p → q → r` and `p → r`.
  have hsort : ∃ p q r : Fin m,
      B.adj p q = true ∧ B.adj q r = true ∧ B.adj p r = true ∧ (B.switch X).isC3 p q r = true := by
    have hperm := isC3_symm_perm (B.switch X)
    cases h1 : B.adj a0 b0 <;> cases h2 : B.adj b0 c0 <;> cases h3 : B.adj a0 c0
    · -- b0 → a0, c0 → b0, c0 → a0 => c0 → b0 → a0
      have hcb : B.adj c0 b0 = true := by rw [B.antisymm c0 b0 hne_bc.symm, h2]; rfl
      have hba : B.adj b0 a0 = true := by rw [B.antisymm b0 a0 hne_ab.symm, h1]; rfl
      have hca : B.adj c0 a0 = true := by rw [B.antisymm c0 a0 hne_ac.symm, h3]; rfl
      refine ⟨c0, b0, a0, hcb, hba, hca, ?_⟩
      rw [← (hperm c0 a0 b0).2, ← (hperm b0 c0 a0).1, ← (hperm a0 b0 c0).1]; exact hc3_0
    · -- b0 → a0, c0 → b0, a0 → c0: contradicts transitivity of B!
      have hcb : B.adj c0 b0 = true := by rw [B.antisymm c0 b0 hne_bc.symm, h2]; rfl
      have hba : B.adj b0 a0 = true := by rw [B.antisymm b0 a0 hne_ab.symm, h1]; rfl
      have hca := ht c0 b0 a0 hcb hba
      rw [B.antisymm c0 a0 hne_ac.symm, h3] at hca; exact Bool.noConfusion hca
    · -- b0 → a0, b0 → c0, c0 → a0 => b0 → c0 → a0
      have hba : B.adj b0 a0 = true := by rw [B.antisymm b0 a0 hne_ab.symm, h1]; rfl
      have hca : B.adj c0 a0 = true := by rw [B.antisymm c0 a0 hne_ac.symm, h3]; rfl
      refine ⟨b0, c0, a0, h2, hca, hba, ?_⟩
      rw [← (hperm a0 b0 c0).1]; exact hc3_0
    · -- b0 → a0, b0 → c0, a0 → c0 => b0 → a0 → c0
      have hba : B.adj b0 a0 = true := by rw [B.antisymm b0 a0 hne_ab.symm, h1]; rfl
      refine ⟨b0, a0, c0, hba, h3, h2, ?_⟩
      rw [← (hperm b0 c0 a0).2, ← (hperm a0 b0 c0).1]; exact hc3_0
    · -- a0 → b0, c0 → b0, c0 → a0 => c0 → a0 → b0
      have hcb : B.adj c0 b0 = true := by rw [B.antisymm c0 b0 hne_bc.symm, h2]; rfl
      have hca : B.adj c0 a0 = true := by rw [B.antisymm c0 a0 hne_ac.symm, h3]; rfl
      refine ⟨c0, a0, b0, hca, h1, hcb, ?_⟩
      rw [← (hperm b0 c0 a0).1, ← (hperm a0 b0 c0).1]; exact hc3_0
    · -- a0 → b0, c0 → b0, a0 → c0 => a0 → c0 → b0
      have hcb : B.adj c0 b0 = true := by rw [B.antisymm c0 b0 hne_bc.symm, h2]; rfl
      refine ⟨a0, c0, b0, h3, hcb, h1, ?_⟩
      rw [← (hperm a0 b0 c0).2]; exact hc3_0
    · -- a0 → b0, b0 → c0, c0 → a0: contradicts transitivity of B!
      have hac := ht a0 b0 c0 h1 h2
      rw [h3] at hac; exact Bool.noConfusion hac
    · -- a0 → b0, b0 → c0, a0 → c0
      exact ⟨a0, b0, c0, h1, h2, h3, hc3_0⟩
  rcases hsort with ⟨p, q, r, hpq, hqr, hpr, hc3_pqr⟩
  have hne_pq : p ≠ q := fun e => by subst e; rw [B.irrefl] at hpq; exact Bool.noConfusion hpq
  have hne_qr : q ≠ r := fun e => by subst e; rw [B.irrefl] at hqr; exact Bool.noConfusion hqr
  have hne_pr : p ≠ r := fun e => by subst e; rw [B.irrefl] at hpr; exact Bool.noConfusion hpr
  have hX : X p = X r ∧ X q ≠ X p := by
    rw [isC3_switch_of_chain B X p q r hpq hqr hpr] at hc3_pqr
    cases h1 : decide (X p = X r) <;> cases h2 : decide (X q ≠ X p) <;> simp_all
  -- Step 3: For every `w ∉ {p, q, r}`, there is a 3-cycle containing `w` and two of `{p, q, r}`.
  have hw_ge : ∀ w : Fin m, w ≠ p → w ≠ q → w ≠ r →
      1 ≤ sumFin (fun a : Fin m => sumFin (fun b : Fin m => sumFin (fun c : Fin m =>
        if a.val < b.val ∧ b.val < c.val then
          if (B.switch X).isC3 a b c && hasOuterVertex p q r w a b c then 1 else 0
        else 0))) := by
    intro w hwp hwq hwr
    have hPsymm : ∀ a b c : Fin m,
        ((B.switch X).isC3 a b c && hasOuterVertex p q r w a b c) =
        ((B.switch X).isC3 b c a && hasOuterVertex p q r w b c a) ∧
        ((B.switch X).isC3 a b c && hasOuterVertex p q r w a b c) =
        ((B.switch X).isC3 a c b && hasOuterVertex p q r w a c b) := by
      intro a b c
      have hp := isC3_symm_perm (B.switch X) a b c
      constructor
      · rw [hp.1]; congr 1; unfold hasOuterVertex
        cases a == w <;> cases b == w <;> cases c == w <;>
          cases (a == p || a == q || a == r) <;>
          cases (b == p || b == q || b == r) <;>
          cases (c == p || c == q || c == r) <;> rfl
      · rw [hp.2]; congr 1; unfold hasOuterVertex
        cases a == w <;> cases b == w <;> cases c == w <;>
          cases (a == p || a == q || a == r) <;>
          cases (b == p || b == q || b == r) <;>
          cases (c == p || c == q || c == r) <;> rfl
    have mk_outer : ∀ x y z : Fin m, x ≠ y → x ≠ z → y ≠ z →
        (B.switch X).isC3 x y z = true → hasOuterVertex p q r w x y z = true →
        1 ≤ sumFin (fun a : Fin m => sumFin (fun b : Fin m => sumFin (fun c : Fin m =>
          if a.val < b.val ∧ b.val < c.val then
            if (B.switch X).isC3 a b c && hasOuterVertex p q r w a b c then 1 else 0
          else 0))) := by
      intro x y z hxy hxz hyz h1 h2
      exact sumFin3_ge_of_unordered _ hPsymm x y z hxy hxz hyz (by simp [h1, h2])
    by_cases h1 : B.adj w p = true
    · have hwq' : B.adj w q = true := ht w p q h1 hpq
      have hwr' : B.adj w r = true := ht w p r h1 hpr
      by_cases hxw : X w = X q
      · refine mk_outer w p q hwp hwq hne_pq ?_ (by unfold hasOuterVertex; simp)
        rw [isC3_switch_of_chain B X w p q h1 hpq hwq']; cases hwv : X w <;> cases hpv : X p <;> cases hqv : X q <;> cases hrv : X r <;> simp_all
      · have hxwp : X w = X p := by
          cases hwv : X w <;> cases hpv : X p <;> cases hqv : X q <;> simp_all
        refine mk_outer w q r hwq hwr hne_qr ?_ (by unfold hasOuterVertex; simp)
        rw [isC3_switch_of_chain B X w q r hwq' hqr hwr']; cases hwv : X w <;> cases hpv : X p <;> cases hqv : X q <;> cases hrv : X r <;> simp_all
    · have hpw : B.adj p w = true := by
        rw [B.antisymm p w hwp.symm]; cases hw : B.adj w p <;> simp_all
      by_cases h2 : B.adj w q = true
      · have hwr' : B.adj w r = true := ht w q r h2 hqr
        by_cases hxw : X w = X p
        · refine mk_outer w q r hwq hwr hne_qr ?_ (by unfold hasOuterVertex; simp)
          rw [isC3_switch_of_chain B X w q r h2 hqr hwr']; cases hwv : X w <;> cases hpv : X p <;> cases hqv : X q <;> cases hrv : X r <;> simp_all
        · refine mk_outer p w r hwp.symm hne_pr hwr ?_ (by unfold hasOuterVertex; simp)
          rw [isC3_switch_of_chain B X p w r hpw hwr' hpr]
          cases hwv : X w <;> cases hpv : X p <;> cases hqv : X q <;> cases hrv : X r <;> simp_all
      · have hqw : B.adj q w = true := by
          rw [B.antisymm q w hwq.symm]; cases hw : B.adj w q <;> simp_all
        by_cases h3 : B.adj w r = true
        · by_cases hxw : X w = X p
          · refine mk_outer p q w hne_pq hwp.symm hwq.symm ?_ (by unfold hasOuterVertex; simp)
            rw [isC3_switch_of_chain B X p q w hpq hqw hpw]; cases hwv : X w <;> cases hpv : X p <;> cases hqv : X q <;> cases hrv : X r <;> simp_all
          · refine mk_outer p w r hwp.symm hne_pr hwr ?_ (by unfold hasOuterVertex; simp)
            rw [isC3_switch_of_chain B X p w r hpw h3 hpr]
            cases hwv : X w <;> cases hpv : X p <;> cases hqv : X q <;> cases hrv : X r <;> simp_all
        · have hrw : B.adj r w = true := by
            rw [B.antisymm r w hwr.symm]; cases hw : B.adj w r <;> simp_all
          by_cases hxw : X w = X q
          · refine mk_outer q r w hne_qr hwq.symm hwr.symm ?_ (by unfold hasOuterVertex; simp)
            rw [isC3_switch_of_chain B X q r w hqr hrw hqw]; cases hwv : X w <;> cases hpv : X p <;> cases hqv : X q <;> cases hrv : X r <;> simp_all
          · have hxwp : X w = X p := by
              cases hwv : X w <;> cases hpv : X p <;> cases hqv : X q <;> simp_all
            refine mk_outer p q w hne_pq hwp.symm hwq.symm ?_ (by unfold hasOuterVertex; simp)
            rw [isC3_switch_of_chain B X p q w hpq hqw hpw]; cases hwv : X w <;> cases hpv : X p <;> cases hqv : X q <;> cases hrv : X r <;> simp_all
  -- Step 4: `{p, q, r}` itself contributes `≥ 1` to `isTripleSet p q r`.
  have hpqr_ge :
      1 ≤ sumFin (fun a : Fin m => sumFin (fun b : Fin m => sumFin (fun c : Fin m =>
        if a.val < b.val ∧ b.val < c.val then
          if (B.switch X).isC3 a b c && isTripleSet p q r a b c then 1 else 0
        else 0))) := by
    have hPsymm : ∀ a b c : Fin m,
        ((B.switch X).isC3 a b c && isTripleSet p q r a b c) =
        ((B.switch X).isC3 b c a && isTripleSet p q r b c a) ∧
        ((B.switch X).isC3 a b c && isTripleSet p q r a b c) =
        ((B.switch X).isC3 a c b && isTripleSet p q r a c b) := by
      intro a b c
      have hp := isC3_symm_perm (B.switch X) a b c
      constructor
      · rw [hp.1]; congr 1; unfold isTripleSet
        cases a == p || a == q || a == r <;> cases b == p || b == q || b == r <;>
          cases c == p || c == q || c == r <;> rfl
      · rw [hp.2]; congr 1; unfold isTripleSet
        cases a == p || a == q || a == r <;> cases b == p || b == q || b == r <;>
          cases c == p || c == q || c == r <;> rfl
    exact sumFin3_ge_of_unordered _ hPsymm p q r hne_pq hne_pr hne_qr
      (by simp [hc3_pqr, isTripleSet])
  -- Step 5: Sum over `w ∉ {p, q, r}` + the `{p, q, r}` term ≤ `(B.switch X).c3`.
  have hdisj :
      sumFin (fun a : Fin m => sumFin (fun b : Fin m => sumFin (fun c : Fin m =>
        if a.val < b.val ∧ b.val < c.val then
          if (B.switch X).isC3 a b c && isTripleSet p q r a b c then 1 else 0
        else 0))) +
      sumFin (fun w : Fin m =>
        if w ≠ p ∧ w ≠ q ∧ w ≠ r then
          sumFin (fun a : Fin m => sumFin (fun b : Fin m => sumFin (fun c : Fin m =>
            if a.val < b.val ∧ b.val < c.val then
              if (B.switch X).isC3 a b c && hasOuterVertex p q r w a b c then 1 else 0
            else 0)))
        else 0) ≤ (B.switch X).c3 := by
    -- Move `sumFin w` inside `(a, b, c)` and check pointwise ≤ `if isC3 a b c then 1 else 0`!
    have hmove :
        sumFin (fun w : Fin m =>
          if w ≠ p ∧ w ≠ q ∧ w ≠ r then
            sumFin (fun a : Fin m => sumFin (fun b : Fin m => sumFin (fun c : Fin m =>
              if a.val < b.val ∧ b.val < c.val then
                if (B.switch X).isC3 a b c && hasOuterVertex p q r w a b c then 1 else 0
              else 0)))
          else 0) =
        sumFin (fun a : Fin m => sumFin (fun b : Fin m => sumFin (fun c : Fin m =>
          sumFin (fun w : Fin m =>
            if w ≠ p ∧ w ≠ q ∧ w ≠ r then
              if a.val < b.val ∧ b.val < c.val then
                if (B.switch X).isC3 a b c && hasOuterVertex p q r w a b c then 1 else 0
              else 0
            else 0)))) := by
      have hpush : ∀ w : Fin m,
          (if w ≠ p ∧ w ≠ q ∧ w ≠ r then
            sumFin (fun a : Fin m => sumFin (fun b : Fin m => sumFin (fun c : Fin m =>
              if a.val < b.val ∧ b.val < c.val then
                if (B.switch X).isC3 a b c && hasOuterVertex p q r w a b c then 1 else 0
              else 0)))
           else 0) =
          sumFin (fun a : Fin m => sumFin (fun b : Fin m => sumFin (fun c : Fin m =>
            if w ≠ p ∧ w ≠ q ∧ w ≠ r then
              if a.val < b.val ∧ b.val < c.val then
                if (B.switch X).isC3 a b c && hasOuterVertex p q r w a b c then 1 else 0
              else 0
            else 0))) := by
        intro w
        by_cases hw : w ≠ p ∧ w ≠ q ∧ w ≠ r
        · simp [hw]
        · simp [hw]
          exact ((sumFin_eq_zero_iff _).mpr fun _ =>
            (sumFin_eq_zero_iff _).mpr fun _ =>
              (sumFin_eq_zero_iff _).mpr fun _ => rfl).symm
      rw [sumFin_congr hpush]
      rw [sumFin_comm (fun w a => sumFin (fun b => sumFin (fun c =>
        if w ≠ p ∧ w ≠ q ∧ w ≠ r then
          if a.val < b.val ∧ b.val < c.val then
            if (B.switch X).isC3 a b c && hasOuterVertex p q r w a b c then 1 else 0
          else 0
        else 0)))]
      refine sumFin_congr fun a => ?_
      rw [sumFin_comm (fun w b => sumFin (fun c =>
        if w ≠ p ∧ w ≠ q ∧ w ≠ r then
          if a.val < b.val ∧ b.val < c.val then
            if (B.switch X).isC3 a b c && hasOuterVertex p q r w a b c then 1 else 0
          else 0
        else 0))]
      refine sumFin_congr fun b => ?_
      exact sumFin_comm _
    rw [hmove]
    have hadd3 : ∀ f g : Fin m → Fin m → Fin m → Nat,
        sumFin (fun a => sumFin (fun b => sumFin (fun c => f a b c))) +
        sumFin (fun a => sumFin (fun b => sumFin (fun c => g a b c))) =
        sumFin (fun a => sumFin (fun b => sumFin (fun c => f a b c + g a b c))) := by
      intro f g
      rw [← sumFin_add]; refine sumFin_congr fun a => ?_
      rw [← sumFin_add]; refine sumFin_congr fun b => ?_
      rw [← sumFin_add]
    rw [hadd3]
    unfold c3
    refine sumFin_le_sumFin _ _ fun a => sumFin_le_sumFin _ _ fun b => sumFin_le_sumFin _ _ fun c => ?_
    by_cases hord : a.val < b.val ∧ b.val < c.val
    · simp only [hord.1, hord.2, and_self, ↓reduceIte]
      by_cases hc3 : (B.switch X).isC3 a b c = true
      · simp only [hc3, Bool.true_and, ↓reduceIte]
        -- Pointwise: if `isTripleSet p q r a b c = true`, then no `w ∉ {p,q,r}` satisfies `hasOuterVertex`.
        -- Otherwise, at most ONE `w ∉ {p,q,r}` satisfies `hasOuterVertex` (either a, b, or c).
        by_cases hts : isTripleSet p q r a b c = true
        · simp only [hts, ↓reduceIte]
          have hz : sumFin (fun w : Fin m =>
              if w ≠ p ∧ w ≠ q ∧ w ≠ r then
                if hasOuterVertex p q r w a b c then 1 else 0
              else 0) = 0 := by
            rw [sumFin_eq_zero_iff]; intro w
            by_cases hw : w ≠ p ∧ w ≠ q ∧ w ≠ r
            · simp [hw]
              unfold isTripleSet at hts
              unfold hasOuterVertex
              have hne_wp : (w == p) = false := beq_false_of_ne hw.1
              have hne_wq : (w == q) = false := beq_false_of_ne hw.2.1
              have hne_wr : (w == r) = false := beq_false_of_ne hw.2.2
              have ha_ne : (a == w) = false := by
                by_cases e : a = w
                · subst e; simp [hne_wp, hne_wq, hne_wr] at hts
                · exact beq_false_of_ne e
              have hb_ne : (b == w) = false := by
                by_cases e : b = w
                · subst e; simp [hne_wp, hne_wq, hne_wr] at hts
                · exact beq_false_of_ne e
              have hc_ne : (c == w) = false := by
                by_cases e : c = w
                · subst e; simp [hne_wp, hne_wq, hne_wr] at hts
                · exact beq_false_of_ne e
              simp [ha_ne, hb_ne, hc_ne]
            · simp [hw]
          rw [hz]; exact Nat.le_refl 1
        · have htsf : isTripleSet p q r a b c = false := Bool.eq_false_iff.mpr hts
          simp only [htsf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          -- At most one of {a, b, c} is outside {p, q, r} if `hasOuterVertex` can ever be true.
          by_cases ha_in : (a == p || a == q || a == r) = true
          · by_cases hb_in : (b == p || b == q || b == r) = true
            · -- Only `w = c` can make `hasOuterVertex` true!
              have hle : sumFin (fun w : Fin m =>
                  if w ≠ p ∧ w ≠ q ∧ w ≠ r then
                    if hasOuterVertex p q r w a b c then 1 else 0
                  else 0) ≤ sumFin (fun w : Fin m => if w = c then 1 else 0) := by
                refine sumFin_le_sumFin _ _ fun w => ?_
                by_cases hwc : w = c
                · subst hwc; simp only [↓reduceIte]
                  split
                  · split <;> omega
                  · omega
                · simp only [hwc, ↓reduceIte]
                  by_cases hw : w ≠ p ∧ w ≠ q ∧ w ≠ r
                  · simp [hw]
                    have hne_wp : (w == p) = false := beq_false_of_ne hw.1
                    have hne_wq : (w == q) = false := beq_false_of_ne hw.2.1
                    have hne_wr : (w == r) = false := beq_false_of_ne hw.2.2
                    have ha_ne : (a == w) = false := by
                      by_cases e : a = w
                      · subst e; simp [hne_wp, hne_wq, hne_wr] at ha_in
                      · exact beq_false_of_ne e
                    have hb_ne : (b == w) = false := by
                      by_cases e : b = w
                      · subst e; simp [hne_wp, hne_wq, hne_wr] at hb_in
                      · exact beq_false_of_ne e
                    have hc_ne : (c == w) = false := beq_false_of_ne (Ne.symm hwc)
                    unfold hasOuterVertex; simp [ha_ne, hb_ne, hc_ne]
                  · simp [hw]
              rw [sumFin_single c 1] at hle; exact hle
            · -- `b ∉ {p, q, r}`: only `w = b` can make `hasOuterVertex` true!
              have hbf : (b == p || b == q || b == r) = false := Bool.eq_false_iff.mpr hb_in
              have hle : sumFin (fun w : Fin m =>
                  if w ≠ p ∧ w ≠ q ∧ w ≠ r then
                    if hasOuterVertex p q r w a b c then 1 else 0
                  else 0) ≤ sumFin (fun w : Fin m => if w = b then 1 else 0) := by
                refine sumFin_le_sumFin _ _ fun w => ?_
                by_cases hwb : w = b
                · subst hwb; simp only [↓reduceIte]
                  split
                  · split <;> omega
                  · omega
                · simp only [hwb, ↓reduceIte]
                  by_cases hw : w ≠ p ∧ w ≠ q ∧ w ≠ r
                  · simp [hw]
                    have hbw : (b == w) = false := beq_false_of_ne (Ne.symm hwb)
                    unfold hasOuterVertex; simp [hbf, hbw]
                  · simp [hw]
              rw [sumFin_single b 1] at hle; exact hle
          · -- `a ∉ {p, q, r}`: only `w = a` can make `hasOuterVertex` true!
            have haf : (a == p || a == q || a == r) = false := Bool.eq_false_iff.mpr ha_in
            have hle : sumFin (fun w : Fin m =>
                if w ≠ p ∧ w ≠ q ∧ w ≠ r then
                  if hasOuterVertex p q r w a b c then 1 else 0
                else 0) ≤ sumFin (fun w : Fin m => if w = a then 1 else 0) := by
              refine sumFin_le_sumFin _ _ fun w => ?_
              by_cases hwa : w = a
              · subst hwa; simp only [↓reduceIte]
                split
                · split <;> omega
                · omega
              · simp only [hwa, ↓reduceIte]
                by_cases hw : w ≠ p ∧ w ≠ q ∧ w ≠ r
                · simp [hw]
                  have haw : (a == w) = false := beq_false_of_ne (Ne.symm hwa)
                  unfold hasOuterVertex; simp [haf, haw]
                · simp [hw]
            rw [sumFin_single a 1] at hle; exact hle
      · have hcf : (B.switch X).isC3 a b c = false := Bool.eq_false_iff.mpr hc3
        simp only [hcf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hz : sumFin (fun w : Fin m => if w ≠ p ∧ w ≠ q ∧ w ≠ r then 0 else 0) = 0 := by
          rw [sumFin_eq_zero_iff]; intro w; split <;> rfl
        rw [hz]; exact Nat.le_refl 0
    · simp only [hord, ↓reduceIte, Nat.zero_add]
      have hz : sumFin (fun w : Fin m => if w ≠ p ∧ w ≠ q ∧ w ≠ r then 0 else 0) = 0 := by
        rw [sumFin_eq_zero_iff]; intro w; split <;> rfl
      rw [hz]; exact Nat.le_refl 0
  -- Step 6: Count of `w : Fin m` with `w ≠ p ∧ w ≠ q ∧ w ≠ r` is `m - 3`.
  have hcnt_w : sumFin (fun w : Fin m => if w ≠ p ∧ w ≠ q ∧ w ≠ r then 1 else 0) = m - 3 := by
    have hcomb :
        sumFin (fun w : Fin m => if w ≠ p ∧ w ≠ q ∧ w ≠ r then 1 else 0) +
        sumFin (fun w : Fin m => if w = p then 1 else 0) +
        sumFin (fun w : Fin m => if w = q then 1 else 0) +
        sumFin (fun w : Fin m => if w = r then 1 else 0) =
        sumFin (fun _ : Fin m => 1) := by
      repeat rw [← sumFin_add]
      refine sumFin_congr fun w => ?_
      by_cases h1 : w = p
      · subst h1; simp [hne_pq, hne_pr]
      · by_cases h2 : w = q
        · subst h2; simp [h1, hne_qr]
        · by_cases h3 : w = r
          · subst h3; simp [h1, h2]
          · simp [h1, h2, h3]
    rw [sumFin_single p 1, sumFin_single q 1, sumFin_single r 1, sumFin_const 1, Nat.mul_one] at hcomb
    omega
  have hsum_w : m - 3 ≤
      sumFin (fun w : Fin m =>
        if w ≠ p ∧ w ≠ q ∧ w ≠ r then
          sumFin (fun a : Fin m => sumFin (fun b : Fin m => sumFin (fun c : Fin m =>
            if a.val < b.val ∧ b.val < c.val then
              if (B.switch X).isC3 a b c && hasOuterVertex p q r w a b c then 1 else 0
            else 0)))
        else 0) := by
    rw [← hcnt_w]
    refine sumFin_le_sumFin _ _ fun w => ?_
    by_cases hw : w ≠ p ∧ w ≠ q ∧ w ≠ r
    · simp only [hw.1, hw.2.1, hw.2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      exact hw_ge w hw.1 hw.2.1 hw.2.2
    · simp [hw]
  have hm3 : 3 ≤ m := by
    have := a0.isLt; have := b0.isLt; have := c0.isLt; omega
  omega

/-! ### Theorem 2: Sharp Quantitative Stability Gap & Second-Maximum `c_4(D(A))` Barrier -/

/-- Theorem 2 (Sharp Quantitative Stability Gap): For every `k >= 4` and every
    `k`-vertex tournament `T`, either `Delta(T) = 0` or `Delta(T) >= k - 3`. -/
theorem delta_stability_gap : ∀ (k : Nat), 4 ≤ k → ∀ (T : Tournament k),
    T.delta = 0 ∨ k - 3 ≤ T.delta := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro hm T
    by_cases hm3 : m = 3
    · subst hm3
      -- For `k = 4`, `k - 3 = 1`, so `T.delta = 0 ∨ 1 ≤ T.delta` is immediate.
      omega
    · have hm4 : 4 ≤ m := by omega
      have hs := T.sourceNorm_isSourceLast
      have hdecomp := T.sourceNorm.delta_sourceLast_decomp hs
      have hsw : T.sourceNorm.delta = T.delta := by
        unfold sourceNorm; exact delta_switch T T.sourceNormSet
      rw [hsw] at hdecomp
      generalize T.sourceNorm.deleteLast = B at hdecomp
      have hB : T.delta = B.c3 + B.delta := hdecomp
      by_cases hBd : B.delta = 0
      · by_cases hBc : B.c3 = 0
        · left; omega
        · right
          rcases (delta_eq_zero_iff_switching_transitive B).mp hBd with ⟨X, hUX⟩
          have hB_eq : (B.switch X).switch X = B := B.switch_involutive X
          have hpos : 0 < ((B.switch X).switch X).c3 := by rw [hB_eq]; omega
          have hge := c3_switch_transitive_ge (B.switch X) hUX X hpos
          rw [hB_eq] at hge
          omega
      · right
        have hih := ih hm4 B
        have hBd_ge : m - 3 ≤ B.delta := by omega
        have hBc_pos : 1 ≤ B.c3 := by
          have hid := delta_identity_add B
          have hne0 : B.c3 ≠ 0 := by
            intro hc0
            rw [hc0, Nat.mul_zero, ← delta_eq_deltaDirect] at hid
            exact hBd (by omega)
          omega
        omega

/-- Corollary (Second-Maximum `c_4(D(A))` Barrier): Whenever a `k`-vertex tournament `T` (`k >= 4`)
    is not Seidel-switching-equivalent to a transitive tournament, `8 * (k - 3) <= 8 * Delta(T)`,
    i.e., `c_4(D(T)) <= c_4(D(U_k)) - 8 * (k - 3)`. -/
theorem skew_doubling_second_max_barrier {k : Nat} (hk : 4 ≤ k) (T : Tournament k)
    (hnot : ¬ ∃ X : Fin k → Bool, (T.switch X).IsTransitive) :
    8 * (k - 3) ≤ 8 * T.delta := by
  have hgap := delta_stability_gap k hk T
  have hne : T.delta ≠ 0 := by
    intro h0
    exact hnot ((delta_eq_zero_iff_switching_transitive T).mp h0)
  omega

end Tournament
end TournamentSwitchingStability
