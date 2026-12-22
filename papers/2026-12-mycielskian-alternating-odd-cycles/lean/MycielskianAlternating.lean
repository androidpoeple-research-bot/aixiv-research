/-
  MycielskianAlternating.lean — Pure-kernel (Init-only) complete proof of:
  Almási–Simonyi Question 4 (arXiv:2508.18487v1, Sec. 5) for all r ≥ 1 and k ≥ 1.

  Zero external dependencies (Init only), zero sorry, zero native_decide, standard axioms only.
-/
import Statement

namespace MycielskianAlternating

/-! ## Section 0: Core Modular Arithmetic & Helper Lemmas -/

theorem mod_succ_cases {m u v : Nat} (hu : u < m) (h : (u + 1) % m = v) :
    (u + 1 < m ∧ v = u + 1) ∨ (u + 1 = m ∧ v = 0) := by
  by_cases hlt : u + 1 < m
  · left
    rw [Nat.mod_eq_of_lt hlt] at h
    exact ⟨hlt, h.symm⟩
  · right
    have heq : u + 1 = m := by omega
    rw [heq, Nat.mod_self] at h
    exact ⟨heq, h.symm⟩

theorem cycleAdj_cases {k u v : Nat} (hu : u < 2 * k + 1) (hv : v < 2 * k + 1)
    (h : cycleAdj k u v) :
    (u + 1 = v) ∨ (v + 1 = u) ∨ (u = 2 * k ∧ v = 0) ∨ (v = 2 * k ∧ u = 0) := by
  rcases h with h1 | h2
  · rcases mod_succ_cases hu h1 with ⟨_, rfl⟩ | ⟨heq, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))
  · rcases mod_succ_cases hv h2 with ⟨_, rfl⟩ | ⟨heq, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))

theorem mod_eq_of_eq_or_sub {m a b : Nat} (_ha : a < m) (_hb : b < m)
    (h : a = b) : a % m = b % m := by rw [h]

theorem bool_parity_eq {a b : Nat} (h : (a % 2 == 1) = (b % 2 == 1)) : a % 2 = b % 2 := by
  cases ha : (a % 2 == 1) <;> cases hb : (b % 2 == 1) <;> simp_all <;> omega

/-! ## Section 1: Graph Basics & Orientation Validity -/

theorem cycleAdj_symm {k u v : Nat} (h : cycleAdj k u v) : cycleAdj k v u := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

theorem cycleAdj_irrefl {k u : Nat} (hk : 1 ≤ k) (hu : u < 2 * k + 1) : ¬ cycleAdj k u u := by
  intro h
  rcases cycleAdj_cases hu hu h with h1 | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem adj_symm {r k : Nat} {u v : Vertex r k} (h : Adj r k u v) : Adj r k v u := by
  cases u <;> cases v
  · exact ⟨cycleAdj_symm h.1, by rcases h.2 with ⟨h1, h2⟩ | h1 | h1 <;> omega⟩
  · exact h
  · exact h
  · exact h

theorem adj_irrefl {r k : Nat} (hk : 1 ≤ k) (u : Vertex r k) : ¬ Adj r k u u := by
  cases u with
  | layer v i hv hi =>
    intro h
    exact cycleAdj_irrefl hk hv h.1
  | apex =>
    intro h
    exact h

theorem mul_add_lt_mul {a b m n : Nat} (ha : a < m) (hb : b < n) : b * m + a < n * m := by
  have h1 : (b + 1) * m ≤ n * m := Nat.mul_le_mul_right m hb
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem vertexRank_injective {r k : Nat} {u v : Vertex r k}
    (h : vertexRank r k u = vertexRank r k v) : u = v := by
  cases u with
  | layer u1 i1 hu1 hi1 =>
    cases v with
    | layer u2 i2 hu2 hi2 =>
      simp only [vertexRank] at h
      have hdiv : ∀ (i u : Nat), u < 2 * k + 1 → (i * (2 * k + 1) + u) / (2 * k + 1) = i := by
        intro i u hu
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, Nat.add_zero]
      have hi : i1 = i2 := by
        have h1 := hdiv i1 u1 hu1
        have h2 := hdiv i2 u2 hu2
        rw [h] at h1
        exact h1.symm.trans h2
      subst hi
      have hu : u1 = u2 := by omega
      subst hu
      rfl
    | apex =>
      simp only [vertexRank] at h
      have hlt := mul_add_lt_mul hu1 hi1
      omega
  | apex =>
    cases v with
    | layer u2 i2 hu2 hi2 =>
      simp only [vertexRank] at h
      have hlt := mul_add_lt_mul hu2 hi2
      omega
    | apex => rfl

theorem inducedOrient_isOrientation {V : Type} (adj : V → V → Prop)
    (hsymm : ∀ u v, adj u v → adj v u)
    (hirrefl : ∀ u, ¬ adj u u)
    (χ : V → Bool) (rank : V → Nat)
    (hrank : ∀ u v, rank u = rank v → u = v) :
    IsOrientation adj (inducedOrient adj χ rank) where
  complete u v huv := by
    have hvu := hsymm u v huv
    have hne : u ≠ v := fun heq => hirrefl u (heq ▸ huv)
    cases hcu : χ u <;> cases hcv : χ v
    · have hneq : rank u ≠ rank v := fun h => hne (hrank u v h)
      rcases Nat.lt_or_gt_of_ne hneq with hlt | hgt
      · exact Or.inl ⟨huv, Or.inr ⟨by rw [hcu, hcv], hlt⟩⟩
      · exact Or.inr ⟨hvu, Or.inr ⟨by rw [hcu, hcv], hgt⟩⟩
    · exact Or.inl ⟨huv, Or.inl ⟨hcu, hcv⟩⟩
    · exact Or.inr ⟨hvu, Or.inl ⟨hcv, hcu⟩⟩
    · have hneq : rank u ≠ rank v := fun h => hne (hrank u v h)
      rcases Nat.lt_or_gt_of_ne hneq with hlt | hgt
      · exact Or.inl ⟨huv, Or.inr ⟨by rw [hcu, hcv], hlt⟩⟩
      · exact Or.inr ⟨hvu, Or.inr ⟨by rw [hcu, hcv], hgt⟩⟩
  sound u v h := h.1
  antisymm u v huv hvu := by
    rcases huv.2 with ⟨hu0, hv1⟩ | ⟨heq, hlt⟩
    · rcases hvu.2 with ⟨hv0, _⟩ | ⟨heq2, _⟩
      · rw [hv1] at hv0; contradiction
      · rw [hu0, hv1] at heq2; contradiction
    · rcases hvu.2 with ⟨hv0, hu1⟩ | ⟨_, hgt⟩
      · rw [hv0, hu1] at heq; contradiction
      · omega

theorem wedgeOrient_isOrientation {r k : Nat} (hk : 1 ≤ k) :
    IsOrientation (Adj r k) (wedgeOrient r k) :=
  inducedOrient_isOrientation (Adj r k)
    (fun _ _ h => adj_symm h)
    (fun u => adj_irrefl hk u)
    (wedgeColor r k)
    (vertexRank r k)
    (fun _ _ h => vertexRank_injective h)

/-! ## Section 2: Cyclic Index Helpers & Parity Lemma -/

theorem finNext_finPrev {L : Nat} (hL : 0 < L) (t : Fin L) :
    finNext hL (finPrev hL t) = t := by
  apply Fin.ext
  show ((t.val + L - 1) % L + 1) % L = t.val
  have ht := t.isLt
  by_cases h0 : t.val = 0
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
    have : L - 1 + 1 = L := by omega
    rw [this, Nat.mod_self]
  · have h1 : t.val + L - 1 = (t.val - 1) + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t.val - 1 < L)]
    have h2 : t.val - 1 + 1 = t.val := by omega
    rw [h2, Nat.mod_eq_of_lt ht]

theorem finPrev_finNext {L : Nat} (hL : 0 < L) (t : Fin L) :
    finPrev hL (finNext hL t) = t := by
  apply Fin.ext
  show ((t.val + 1) % L + L - 1) % L = t.val
  have ht := t.isLt
  by_cases hlast : t.val + 1 = L
  · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < L)]
    have : t.val + 1 + L - 1 = t.val + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

theorem finNext_ne_self {L : Nat} (hL : 3 ≤ L) (t : Fin L) :
    finNext (by omega : 0 < L) t ≠ t := by
  intro h
  have hv := congrArg Fin.val h
  show False
  have ht := t.isLt
  change (t.val + 1) % L = t.val at hv
  by_cases hlast : t.val + 1 = L
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

theorem finPrev_ne_self {L : Nat} (hL : 3 ≤ L) (t : Fin L) :
    finPrev (by omega : 0 < L) t ≠ t := by
  intro h
  have h1 := congrArg (finNext (by omega : 0 < L)) h
  rw [finNext_finPrev] at h1
  exact finNext_ne_self hL t h1.symm

/-- Helper: parity invariant for monoCountAux along any closed walk. -/
theorem monoCountAux_parity {V : Type} {adj : V → V → Prop} {L : Nat}
    (χ : V → Bool) (c : ClosedWalk adj L) :
    ∀ n, n ≤ L →
      (monoCountAux χ c n +
        if χ (c.vert ⟨0, c.pos⟩) = χ (c.vert ⟨n % L, Nat.mod_lt _ c.pos⟩) then 0 else 1) % 2
      = n % 2 := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [monoCountAux, Nat.zero_mod]
  | succ m ih =>
    intro hm
    have hmL : m < L := by omega
    have hih := ih (by omega)
    simp only [monoCountAux, hmL, ↓reduceDIte]
    have hfin_m : (⟨m % L, Nat.mod_lt _ c.pos⟩ : Fin L) = ⟨m, hmL⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hmL)
    have hfin_m1 : (⟨(m + 1) % L, Nat.mod_lt _ c.pos⟩ : Fin L) = finNext c.pos ⟨m, hmL⟩ :=
      Fin.ext rfl
    rw [hfin_m] at hih
    rw [hfin_m1]
    cases h0 : χ (c.vert ⟨0, c.pos⟩) <;>
    cases h1 : χ (c.vert ⟨m, hmL⟩) <;>
    cases h2 : χ (c.vert (finNext c.pos ⟨m, hmL⟩)) <;>
    simp_all <;> omega

/-- Theorem 1a (Parity Lemma): Every odd closed walk under any 2-coloring has
    an odd number of monochromatic edges. -/
theorem parity_monoCount {V : Type} {adj : V → V → Prop} {L : Nat}
    (χ : V → Bool) (c : ClosedWalk adj L) (hodd : L % 2 = 1) :
    monoCount χ c % 2 = 1 := by
  have h := monoCountAux_parity χ c L (Nat.le_refl L)
  have hmod : (⟨L % L, Nat.mod_lt _ c.pos⟩ : Fin L) = ⟨0, c.pos⟩ := Fin.ext (Nat.mod_self L)
  rw [hmod] at h
  simp only [↓reduceIte, Nat.add_zero] at h
  unfold monoCount
  omega

/-! ## Section 3: Theorem 1b (2-Coloring Reduction Lemma) -/

theorem monoCountAux_eq_zero_iff {V : Type} {adj : V → V → Prop} {L : Nat}
    (χ : V → Bool) (c : ClosedWalk adj L) :
    ∀ n, monoCountAux χ c n = 0 ↔
      ∀ (i : Nat) (hi : i < L), i < n → χ (c.vert ⟨i, hi⟩) ≠ χ (c.vert (finNext c.pos ⟨i, hi⟩)) := by
  intro n
  induction n with
  | zero =>
    simp [monoCountAux]
  | succ m ih =>
    simp only [monoCountAux]
    by_cases hm : m < L
    · simp only [hm, ↓reduceDIte]
      constructor
      · intro h i hi hilt
        by_cases heq : i = m
        · subst heq
          intro hcol
          simp only [hcol, ↓reduceIte] at h; omega
        · have h0 : monoCountAux χ c m = 0 := by
            by_cases hcol : χ (c.vert ⟨m, hm⟩) = χ (c.vert (finNext c.pos ⟨m, hm⟩))
            · simp only [hcol, ↓reduceIte] at h; omega
            · simp only [hcol, ↓reduceIte] at h; omega
          exact (ih.mp h0) i hi (by omega)
      · intro hall
        have hm0 : monoCountAux χ c m = 0 := ih.mpr (fun i hi hlt => hall i hi (by omega))
        have hneq := hall m hm (by omega)
        simp only [hm0, hneq, ↓reduceIte]
    · simp only [hm, ↓reduceDIte]
      constructor
      · intro h i hi hilt
        exact (ih.mp (by omega)) i hi (by omega)
      · intro hall
        have hm0 : monoCountAux χ c m = 0 := ih.mpr (fun i hi hlt => hall i hi (by omega))
        omega

theorem monoCountAux_eq_one_exists_unique {V : Type} {adj : V → V → Prop} {L : Nat}
    (χ : V → Bool) (c : ClosedWalk adj L) :
    ∀ n, monoCountAux χ c n = 1 →
      ∃ (e : Fin L), e.val < n ∧
        χ (c.vert e) = χ (c.vert (finNext c.pos e)) ∧
        ∀ (t : Fin L), t.val < n → χ (c.vert t) = χ (c.vert (finNext c.pos t)) → t = e := by
  intro n
  induction n with
  | zero =>
    intro h; simp [monoCountAux] at h
  | succ m ih =>
    intro h
    simp only [monoCountAux] at h
    by_cases hm : m < L
    · simp only [hm, ↓reduceDIte] at h
      by_cases hcol : χ (c.vert ⟨m, hm⟩) = χ (c.vert (finNext c.pos ⟨m, hm⟩))
      · simp only [hcol, ↓reduceIte] at h
        have hm0 : monoCountAux χ c m = 0 := by omega
        have hall := (monoCountAux_eq_zero_iff χ c m).mp hm0
        refine ⟨⟨m, hm⟩, Nat.lt_succ_self m, hcol, ?_⟩
        intro t ht htc
        by_cases htm : t.val = m
        · exact Fin.ext htm
        · exact absurd htc (hall t.val t.isLt (by omega))
      · simp only [hcol, ↓reduceIte] at h
        have ⟨e, he, hec, huniq⟩ := ih (by omega)
        refine ⟨e, by omega, hec, ?_⟩
        intro t ht htc
        by_cases htm : t.val = m
        · have : t = ⟨m, hm⟩ := Fin.ext htm
          subst this; exact absurd htc hcol
        · exact huniq t (by omega) htc
    · simp only [hm, ↓reduceDIte] at h
      have ⟨e, he, hec, huniq⟩ := ih (by omega)
      refine ⟨e, by omega, hec, ?_⟩
      intro t ht htc
      exact huniq t (by omega) htc

/-- Theorem 1b (2-Coloring Reduction Lemma): If an odd cycle has exactly one
    monochromatic edge under `χ`, then the induced orientation makes it alternating. -/
theorem alternating_of_unique_mono {V : Type} {adj : V → V → Prop} {L : Nat}
    (hsymm : ∀ u v, adj u v → adj v u)
    (χ : V → Bool) (rank : V → Nat)
    (hrank : ∀ u v, rank u = rank v → u = v)
    (c : OddCycle adj L)
    (hmono : monoCount χ c.toClosedWalk = 1) :
    IsAlternatingCycle (inducedOrient adj χ rank) c := by
  have ⟨e, _, hec, huniq⟩ := monoCountAux_eq_one_exists_unique χ c.toClosedWalk L hmono
  have huniq' : ∀ t : Fin L, χ (c.vert t) = χ (c.vert (finNext c.pos t)) → t = e :=
    fun t h => huniq t t.isLt h
  have hadj_next : ∀ t : Fin L, adj (c.vert t) (c.vert (finNext c.pos t)) := c.step
  have hadj_prev : ∀ t : Fin L, adj (c.vert (finPrev c.pos t)) (c.vert t) := by
    intro t
    have h := c.step (finPrev c.pos t)
    rwa [finNext_finPrev] at h
  have hbichrom : ∀ t : Fin L, t ≠ e → χ (c.vert t) ≠ χ (c.vert (finNext c.pos t)) := by
    intro t hne hcol
    exact hne (huniq' t hcol)
  have hbichrom_prev : ∀ t : Fin L, t ≠ finNext c.pos e →
      χ (c.vert (finPrev c.pos t)) ≠ χ (c.vert t) := by
    intro t hne hcol
    have h1 : finPrev c.pos t ≠ e := by
      intro hp
      apply hne
      rw [← hp, finNext_finPrev]
    have h2 := hbichrom (finPrev c.pos t) h1
    rw [finNext_finPrev] at h2
    exact h2 hcol
  have not_trans_other : ∀ t : Fin L, t ≠ e → t ≠ finNext c.pos e →
      ¬ isTransition (inducedOrient adj χ rank) c t := by
    intro t hne1 hne2 htr
    have h1 := hbichrom t hne1
    have h2 := hbichrom_prev t hne2
    rcases htr with ⟨⟨_, hp⟩, ⟨_, hn⟩⟩ | ⟨⟨_, hn⟩, ⟨_, hp⟩⟩
    · rcases hp with ⟨_, ht1⟩ | ⟨heq, _⟩
      · rcases hn with ⟨ht0, _⟩ | ⟨heq, _⟩
        · rw [ht1] at ht0; contradiction
        · exact h1 heq
      · exact h2 heq
    · rcases hn with ⟨_, ht1⟩ | ⟨heq, _⟩
      · rcases hp with ⟨ht0, _⟩ | ⟨heq, _⟩
        · rw [ht1] at ht0; contradiction
        · exact h2 heq.symm
      · exact h1 heq.symm
  have hne_e : finNext c.pos e ≠ e := finNext_ne_self c.ge3 e
  have hv_ne : c.vert e ≠ c.vert (finNext c.pos e) := fun h => hne_e (c.injective _ _ h).symm
  have hrank_ne : rank (c.vert e) ≠ rank (c.vert (finNext c.pos e)) :=
    fun h => hv_ne (hrank _ _ h)
  have hprev_e_col : χ (c.vert (finPrev c.pos e)) ≠ χ (c.vert e) :=
    hbichrom_prev e (Ne.symm hne_e)
  have hnext2_e_col : χ (c.vert (finNext c.pos e)) ≠ χ (c.vert (finNext c.pos (finNext c.pos e))) :=
    hbichrom (finNext c.pos e) hne_e
  cases hce : χ (c.vert e)
  · have hce1 : χ (c.vert (finNext c.pos e)) = false := by rw [← hec, hce]
    have hcp : χ (c.vert (finPrev c.pos e)) = true := by
      cases h : χ (c.vert (finPrev c.pos e))
      · exfalso; exact hprev_e_col (by rw [h, hce])
      · rfl
    have hcn2 : χ (c.vert (finNext c.pos (finNext c.pos e))) = true := by
      cases h : χ (c.vert (finNext c.pos (finNext c.pos e)))
      · exfalso; exact hnext2_e_col (by rw [hce1, h])
      · rfl
    rcases Nat.lt_or_gt_of_ne hrank_ne with hlt | hgt
    · refine ⟨finNext c.pos e, ?_, ?_⟩
      · left
        constructor
        · rw [finPrev_finNext]
          exact ⟨hadj_next e, Or.inr ⟨hec, hlt⟩⟩
        · exact ⟨hadj_next (finNext c.pos e), Or.inl ⟨hce1, hcn2⟩⟩
      · intro t ht
        by_cases h1 : t = finNext c.pos e
        · exact h1
        · by_cases h2 : t = e
          · subst h2
            exfalso
            rcases ht with ⟨⟨_, hp⟩, _⟩ | ⟨⟨_, hn⟩, _⟩
            · rcases hp with ⟨h0, _⟩ | ⟨heq, _⟩
              · rw [hcp] at h0; contradiction
              · rw [hcp, hce] at heq; contradiction
            · rcases hn with ⟨_, h1'⟩ | ⟨_, hgt'⟩
              · rw [hce] at h1'; contradiction
              · omega
          · exfalso; exact not_trans_other t h2 h1 ht
    · refine ⟨e, ?_, ?_⟩
      · right
        constructor
        · exact ⟨hsymm _ _ (hadj_next e), Or.inr ⟨hec.symm, hgt⟩⟩
        · exact ⟨hsymm _ _ (hadj_prev e), Or.inl ⟨hce, hcp⟩⟩
      · intro t ht
        by_cases h1 : t = e
        · exact h1
        · by_cases h2 : t = finNext c.pos e
          · subst h2
            exfalso
            rcases ht with ⟨⟨_, hp⟩, _⟩ | ⟨⟨_, hn⟩, _⟩
            · rw [finPrev_finNext] at hp
              rcases hp with ⟨_, h1'⟩ | ⟨_, hlt'⟩
              · rw [hce1] at h1'; contradiction
              · omega
            · rcases hn with ⟨h0, _⟩ | ⟨heq, _⟩
              · rw [hcn2] at h0; contradiction
              · rw [hcn2, hce1] at heq; contradiction
          · exfalso; exact not_trans_other t h1 h2 ht
  · have hce1 : χ (c.vert (finNext c.pos e)) = true := by rw [← hec, hce]
    have hcp : χ (c.vert (finPrev c.pos e)) = false := by
      cases h : χ (c.vert (finPrev c.pos e))
      · rfl
      · exfalso; exact hprev_e_col (by rw [h, hce])
    have hcn2 : χ (c.vert (finNext c.pos (finNext c.pos e))) = false := by
      cases h : χ (c.vert (finNext c.pos (finNext c.pos e)))
      · rfl
      · exfalso; exact hnext2_e_col (by rw [hce1, h])
    rcases Nat.lt_or_gt_of_ne hrank_ne with hlt | hgt
    · refine ⟨e, ?_, ?_⟩
      · left
        constructor
        · exact ⟨hadj_prev e, Or.inl ⟨hcp, hce⟩⟩
        · exact ⟨hadj_next e, Or.inr ⟨hec, hlt⟩⟩
      · intro t ht
        by_cases h1 : t = e
        · exact h1
        · by_cases h2 : t = finNext c.pos e
          · subst h2
            exfalso
            rcases ht with ⟨_, ⟨_, hn⟩⟩ | ⟨_, ⟨_, hp⟩⟩
            · rcases hn with ⟨h0, _⟩ | ⟨heq, _⟩
              · rw [hce1] at h0; contradiction
              · rw [hce1, hcn2] at heq; contradiction
            · rw [finPrev_finNext] at hp
              rcases hp with ⟨h0, _⟩ | ⟨_, hgt'⟩
              · rw [hce1] at h0; contradiction
              · omega
          · exfalso; exact not_trans_other t h1 h2 ht
    · refine ⟨finNext c.pos e, ?_, ?_⟩
      · right
        constructor
        · exact ⟨hsymm _ _ (hadj_next (finNext c.pos e)), Or.inl ⟨hcn2, hce1⟩⟩
        · rw [finPrev_finNext]
          exact ⟨hsymm _ _ (hadj_next e), Or.inr ⟨hec.symm, hgt⟩⟩
      · intro t ht
        by_cases h1 : t = finNext c.pos e
        · exact h1
        · by_cases h2 : t = e
          · subst h2
            exfalso
            rcases ht with ⟨_, ⟨_, hn⟩⟩ | ⟨_, ⟨_, hp⟩⟩
            · rcases hn with ⟨h0, _⟩ | ⟨_, hlt'⟩
              · rw [hce] at h0; contradiction
              · omega
            · rcases hp with ⟨h0, _⟩ | ⟨heq, _⟩
              · rw [hce] at h0; contradiction
              · rw [hce, hcp] at heq; contradiction
          · exfalso; exact not_trans_other t h2 h1 ht

/-! ## Section 4: Exact Monochromatic Edge Classification & Reflection Symmetry -/

/-- Exact monochromatic condition on level-0 edges: only the seam {(0,0), (2k,0)}. -/
theorem mono_level0_iff {r k u v : Nat} (hk : 1 ≤ k) (hr : 0 < r)
    (hu : u < 2 * k + 1) (hv : v < 2 * k + 1)
    (hadj : cycleAdj k u v) :
    wedgeColor r k (.layer u 0 hu hr) = wedgeColor r k (.layer v 0 hv hr) ↔
      (u = 0 ∧ v = 2 * k) ∨ (u = 2 * k ∧ v = 0) := by
  simp only [wedgeColor]
  have h1 : 0 ≤ u ∧ u ≤ 2 * k - 0 := by omega
  have h2 : 0 ≤ v ∧ v ≤ 2 * k - 0 := by omega
  simp only [h1, h2]
  constructor
  · intro h
    have hp := bool_parity_eq h
    rcases cycleAdj_cases hu hv hadj with hstep | hstep | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · omega
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega

/-- Exact monochromatic condition on inter-level edges (u, i) — (v, i+1). -/
theorem mono_inter_iff {r k u v i : Nat} (hk : 1 ≤ k)
    (hu : u < 2 * k + 1) (hv : v < 2 * k + 1)
    (hi : i < r) (hi1 : i + 1 < r)
    (hadj : cycleAdj k u v) :
    wedgeColor r k (.layer u i hu hi) = wedgeColor r k (.layer v (i + 1) hv hi1) ↔
      i < k ∧ ((u = i + 1 ∧ v = i) ∨ (u = 2 * k - i - 1 ∧ v = 2 * k - i)) := by
  simp only [wedgeColor]
  by_cases h1 : i ≤ u ∧ u ≤ 2 * k - i <;>
  by_cases h2 : i + 1 ≤ v ∧ v ≤ 2 * k - (i + 1) <;>
  simp only [h1, h2, ↓reduceIte]
  · constructor
    · intro h
      have hp := bool_parity_eq h
      rcases cycleAdj_cases hu hv hadj with hstep | hstep | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · intro h; omega
  · constructor
    · intro h
      have hp := bool_parity_eq h
      rcases cycleAdj_cases hu hv hadj with hstep | hstep | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · intro h
      rcases h with ⟨hik, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rfl
      · have : (2 * k - i - 1) % 2 = (i + 1) % 2 := by omega
        simp [this]
  · exfalso
    rcases cycleAdj_cases hu hv hadj with hstep | hstep | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · constructor
    · intro h
      have hp := bool_parity_eq h
      omega
    · intro h; omega

/-- Exact monochromatic condition on apex edges (v, r-1) — apex. -/
theorem mono_apex_iff {r k v : Nat} (hr : 1 ≤ r) (hv : v < 2 * k + 1) :
    wedgeColor r k (.layer v (r - 1) hv (by omega)) = wedgeColor r k .apex ↔
      r - 1 ≤ v ∧ v ≤ 2 * k - (r - 1) ∧ v % 2 = r % 2 := by
  simp only [wedgeColor]
  by_cases hw : r - 1 ≤ v ∧ v ≤ 2 * k - (r - 1)
  · simp only [hw]
    constructor
    · intro h
      exact ⟨trivial, trivial, bool_parity_eq h⟩
    · intro ⟨_, _, hp⟩
      simp [hp]
  · simp only [hw, ↓reduceIte]
    constructor
    · intro h
      have hp := bool_parity_eq h
      omega
    · intro ⟨h1, h2, _⟩; exact absurd ⟨h1, h2⟩ hw

/-- Boundary Corollary: for r ≥ k + 1 (including the wedge tip (k, k) at r = k + 1),
    ZERO apex edges are monochromatic. -/
theorem no_mono_apex_of_ge {r k v : Nat} (hrk : k + 1 ≤ r) (hv : v < 2 * k + 1) :
    wedgeColor r k (.layer v (r - 1) hv (by omega)) ≠ wedgeColor r k .apex := by
  intro hcol
  have ⟨h1, h2, hp⟩ := (mono_apex_iff (by omega) hv).mp hcol
  omega

/-- Reflection symmetry v ↦ 2k - v on M_r(C_{2k+1}). -/
def reflectVertex (r k : Nat) : Vertex r k → Vertex r k
  | .layer v i hv hi => .layer (2 * k - v) i (by omega) hi
  | .apex => .apex

theorem cycleAdj_reflect {k u v : Nat} (hu : u < 2 * k + 1) (hv : v < 2 * k + 1)
    (h : cycleAdj k u v) : cycleAdj k (2 * k - u) (2 * k - v) := by
  rcases cycleAdj_cases hu hv h with h1 | h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · right
    have : 2 * k - v + 1 = 2 * k - u := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · left
    have : 2 * k - u + 1 = 2 * k - v := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · right
    have : 2 * k - 0 + 1 = 2 * k + 1 := by omega
    rw [this, Nat.mod_self]; omega
  · left
    have : 2 * k - 0 + 1 = 2 * k + 1 := by omega
    rw [this, Nat.mod_self]; omega

theorem adj_reflect {r k : Nat} {u v : Vertex r k} (h : Adj r k u v) :
    Adj r k (reflectVertex r k u) (reflectVertex r k v) := by
  cases u with
  | layer u1 i1 hu1 hi1 =>
    cases v with
    | layer u2 i2 hu2 hi2 =>
      exact ⟨cycleAdj_reflect hu1 hu2 h.1, h.2⟩
    | apex => exact h
  | apex =>
    cases v with
    | layer _ _ _ _ => exact h
    | apex => exact h

theorem wedgeColor_reflect {r k : Nat} (u : Vertex r k) :
    wedgeColor r k (reflectVertex r k u) = wedgeColor r k u := by
  cases u with
  | layer v i hv hi =>
    simp only [reflectVertex, wedgeColor]
    have hiff : (i ≤ 2 * k - v ∧ 2 * k - v ≤ 2 * k - i) ↔ (i ≤ v ∧ v ≤ 2 * k - i) := by omega
    by_cases hw : i ≤ v ∧ v ≤ 2 * k - i
    · have hw' : i ≤ 2 * k - v ∧ 2 * k - v ≤ 2 * k - i := hiff.mpr hw
      simp only [hw, hw']
      have : (2 * k - v) % 2 = v % 2 := by omega
      simp [this]
    · have hw' : ¬ (i ≤ 2 * k - v ∧ 2 * k - v ≤ 2 * k - i) := fun h => hw (hiff.mp h)
      simp only [hw, hw', ↓reduceIte]
  | apex => rfl

/-! ## Section 5: Odd Girth Lower Bound min(2k+1, 2r+1) & Structural Classification -/

/-- Level parity bipartition of M_r(C_{2k+1}) minus level-0-to-level-0 edges. -/
def levelParity {r k : Nat} : Vertex r k → Bool
  | .layer _ i _ _ => (i % 2 == 1)
  | .apex => (r % 2 == 1)

theorem levelParity_flips_unless_level0 {r k : Nat} {u v : Vertex r k}
    (h : Adj r k u v) :
    levelParity u = levelParity v →
      ∃ (u1 v1 : Nat) (hu1 : u1 < 2 * k + 1) (hv1 : v1 < 2 * k + 1) (hr : 0 < r),
        u = .layer u1 0 hu1 hr ∧ v = .layer v1 0 hv1 hr := by
  cases u with
  | layer u1 i1 hu1 hi1 =>
    cases v with
    | layer u2 i2 hu2 hi2 =>
      intro hp
      rcases h.2 with ⟨rfl, rfl⟩ | hstep | hstep
      · exact ⟨u1, u2, hu1, hu2, hi1, rfl, rfl⟩
      · exfalso; have := bool_parity_eq hp; omega
      · exfalso; have := bool_parity_eq hp; omega
    | apex =>
      intro hp
      exfalso
      simp only [Adj] at h
      have := bool_parity_eq hp; omega
  | apex =>
    cases v with
    | layer u2 i2 hu2 hi2 =>
      intro hp
      exfalso
      simp only [Adj] at h
      have := bool_parity_eq hp; omega
    | apex => exact False.elim h

/-- Every odd closed walk in M_r(C_{2k+1}) contains at least one level-0-to-level-0 edge. -/
theorem exists_level0_edge_of_odd_walk {r k L : Nat}
    (c : ClosedWalk (Adj r k) L) (hodd : L % 2 = 1) :
    ∃ t : Fin L, levelParity (c.vert t) = levelParity (c.vert (finNext c.pos t)) := by
  have hp := parity_monoCount levelParity c hodd
  have hne : monoCount levelParity c ≠ 0 := by omega
  apply Classical.byContradiction
  intro hnone
  have hall : ∀ (i : Nat) (hi : i < L), i < L →
      levelParity (c.vert ⟨i, hi⟩) ≠ levelParity (c.vert (finNext c.pos ⟨i, hi⟩)) := by
    intro i hi _ hcol
    exact hnone ⟨⟨i, hi⟩, hcol⟩
  have h0 : monoCount levelParity c = 0 := (monoCountAux_eq_zero_iff levelParity c L).mpr hall
  exact hne h0

/-- Distance proxy from apex: 0 at apex, r - i at layer (v, i). -/
def distApex {r k : Nat} : Vertex r k → Nat
  | .apex => 0
  | .layer _ i _ _ => r - i

theorem distApex_step {r k : Nat} {u v : Vertex r k} (h : Adj r k u v) :
    distApex v ≤ distApex u + 1 ∧ distApex u ≤ distApex v + 1 := by
  cases u with
  | layer u1 i1 hu1 hi1 =>
    cases v with
    | layer u2 i2 hu2 hi2 =>
      simp only [distApex]
      rcases h.2 with ⟨rfl, rfl⟩ | hstep | hstep <;> omega
    | apex =>
      simp only [Adj] at h
      simp only [distApex]; omega
  | apex =>
    cases v with
    | layer u2 i2 hu2 hi2 =>
      simp only [Adj] at h
      simp only [distApex]; omega
    | apex => exact False.elim h

/-- Helper: cyclic rotation of a ClosedWalk by offset `s`. -/
def rotateWalk {V : Type} {adj : V → V → Prop} {L : Nat}
    (c : ClosedWalk adj L) (s : Nat) : ClosedWalk adj L where
  pos := c.pos
  vert t := c.vert ⟨(t.val + s) % L, Nat.mod_lt _ c.pos⟩
  step t := by
    have h1 := c.step ⟨(t.val + s) % L, Nat.mod_lt _ c.pos⟩
    have heq : finNext c.pos ⟨(t.val + s) % L, Nat.mod_lt _ c.pos⟩ =
        ⟨((finNext c.pos t).val + s) % L, Nat.mod_lt _ c.pos⟩ := by
      apply Fin.ext
      show ((t.val + s) % L + 1) % L = ((t.val + 1) % L + s) % L
      rw [Nat.add_mod ((t.val + s) % L) 1 L, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod ((t.val + 1) % L) s L, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rwa [heq] at h1

theorem distApex_bound_walk {r k L : Nat} (c : ClosedWalk (Adj r k) L) :
    ∀ n (hn : n < L),
      distApex (c.vert ⟨n, hn⟩) ≤ distApex (c.vert ⟨0, c.pos⟩) + n := by
  intro n
  induction n with
  | zero => intro _; omega
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have hstep := distApex_step (c.step ⟨m, by omega⟩)
    have hnext : finNext c.pos ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
      apply Fin.ext; show (m + 1) % L = m + 1; exact Nat.mod_eq_of_lt hm
    rw [hnext] at hstep
    omega

theorem distApex_bound_walk_rev {r k L : Nat} (c : ClosedWalk (Adj r k) L) :
    ∀ n (_hn : n ≤ L),
      distApex (c.vert ⟨(L - n) % L, Nat.mod_lt _ c.pos⟩) ≤ distApex (c.vert ⟨0, c.pos⟩) + n := by
  intro n
  induction n with
  | zero =>
    intro _
    have h0 : (⟨(L - 0) % L, Nat.mod_lt _ c.pos⟩ : Fin L) = ⟨0, c.pos⟩ := by
      apply Fin.ext; show (L - 0) % L = 0; simp
    rw [h0]; omega
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have hstep := distApex_step (c.step ⟨(L - (m + 1)) % L, Nat.mod_lt _ c.pos⟩)
    have hnext : finNext c.pos ⟨(L - (m + 1)) % L, Nat.mod_lt _ c.pos⟩ =
        ⟨(L - m) % L, Nat.mod_lt _ c.pos⟩ := by
      apply Fin.ext
      show ((L - (m + 1)) % L + 1) % L = (L - m) % L
      have h1 : L - (m + 1) < L := by omega
      rw [Nat.mod_eq_of_lt h1]
      have h2 : L - (m + 1) + 1 = L - m := by omega
      rw [h2]
    rw [hnext] at hstep
    omega

/-- Apex Odd Walk Lower Bound: Any odd closed walk visiting `apex` has length L ≥ 2r + 1. -/
theorem apex_odd_walk_ge {r k L : Nat} (c : ClosedWalk (Adj r k) L) (hodd : L % 2 = 1)
    (hap : ∃ t : Fin L, c.vert t = .apex) : 2 * r + 1 ≤ L := by
  rcases hap with ⟨t0, ht0⟩
  let w := rotateWalk c t0.val
  have hw0 : w.vert ⟨0, w.pos⟩ = .apex := by
    show c.vert ⟨(0 + t0.val) % L, Nat.mod_lt _ c.pos⟩ = .apex
    have : (⟨(0 + t0.val) % L, Nat.mod_lt _ c.pos⟩ : Fin L) = t0 := by
      apply Fin.ext; simp; exact Nat.mod_eq_of_lt t0.isLt
    rw [this, ht0]
  have ⟨t1, ht1⟩ := exists_level0_edge_of_odd_walk w hodd
  have ⟨u1, v1, hu1, hv1, hr, hwt1, hwt1n⟩ := levelParity_flips_unless_level0 (w.step t1) ht1
  have hd0 : distApex (w.vert ⟨0, w.pos⟩) = 0 := by rw [hw0]; rfl
  have hd1 : distApex (w.vert t1) = r := by rw [hwt1]; simp [distApex]
  have hd2 : distApex (w.vert (finNext w.pos t1)) = r := by rw [hwt1n]; simp [distApex]
  have hle1 : r ≤ t1.val := by
    have := distApex_bound_walk w t1.val t1.isLt
    rw [hd0, hd1] at this; omega
  have hle2 : r ≤ L - (t1.val + 1) := by
    by_cases hlast : t1.val + 1 = L
    · have : finNext w.pos t1 = ⟨0, w.pos⟩ := by
        apply Fin.ext; show (t1.val + 1) % L = 0; rw [hlast, Nat.mod_self]
      rw [this, hd0] at hd2; omega
    · have hlt : t1.val + 1 < L := by omega
      have hfn : finNext w.pos t1 = ⟨(L - (L - (t1.val + 1))) % L, Nat.mod_lt _ w.pos⟩ := by
        apply Fin.ext
        show (t1.val + 1) % L = (L - (L - (t1.val + 1))) % L
        have : L - (L - (t1.val + 1)) = t1.val + 1 := by omega
        rw [this]
      have := distApex_bound_walk_rev w (L - (t1.val + 1)) (by omega)
      rw [← hfn, hd0, hd2] at this; omega
  omega

/-- Signed step direction on C_{2k+1} for a non-apex step. -/
def stepSign (k : Nat) (u v : Nat) : Int :=
  if (u + 1) % (2 * k + 1) = v then 1 else -1

/-- Extract the cycle coordinate v of a vertex (0 for apex, unused when non-apex). -/
def vCoord {r k : Nat} : Vertex r k → Nat
  | .layer v _ _ _ => v
  | .apex => 0

def iCoord {r k : Nat} : Vertex r k → Nat
  | .layer _ i _ _ => i
  | .apex => 0

/-- Cumulative signed winding number along steps 0 .. n-1 of a non-apex closed walk. -/
def windingAux {r k L : Nat} (c : ClosedWalk (Adj r k) L) : Nat → Int
  | 0 => 0
  | n + 1 =>
      windingAux c n +
      if h : n < L then
        stepSign k (vCoord (c.vert ⟨n, h⟩)) (vCoord (c.vert (finNext c.pos ⟨n, h⟩)))
      else 0

theorem windingAux_props {r k L : Nat} (hk : 1 ≤ k) (c : ClosedWalk (Adj r k) L)
    (hno : ∀ t : Fin L, c.vert t ≠ .apex) :
    ∀ n (_hn : n ≤ L),
      (((vCoord (c.vert ⟨0, c.pos⟩) : Int) + windingAux c n) % ((2 * k + 1 : Nat) : Int) =
        (vCoord (c.vert ⟨n % L, Nat.mod_lt _ c.pos⟩) : Int)) ∧
      (-(n : Int) ≤ windingAux c n ∧ windingAux c n ≤ (n : Int)) ∧
      (windingAux c n % 2 = (n : Int) % 2) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [windingAux, Nat.zero_mod, Int.add_zero]
    have hvlt : vCoord (c.vert ⟨0, c.pos⟩) < 2 * k + 1 := by
      cases h : c.vert ⟨0, c.pos⟩ with
      | layer v _ hv _ => exact hv
      | apex => exact absurd h (hno ⟨0, c.pos⟩)
    refine ⟨?_, ⟨by omega, by omega⟩, by omega⟩
    exact Int.emod_eq_of_lt (by omega) (by omega)
  | succ m ih =>
    intro hm
    have hmL : m < L := by omega
    have ⟨hmod, ⟨hlo, hhi⟩, hpar⟩ := ih (by omega)
    have hfin_m : (⟨m % L, Nat.mod_lt _ c.pos⟩ : Fin L) = ⟨m, hmL⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hmL)
    rw [hfin_m] at hmod
    have hfin_m1 : (⟨(m + 1) % L, Nat.mod_lt _ c.pos⟩ : Fin L) = finNext c.pos ⟨m, hmL⟩ :=
      Fin.ext rfl
    rw [hfin_m1]
    simp only [windingAux, hmL, ↓reduceDIte]
    have hstep := c.step ⟨m, hmL⟩
    cases h1 : c.vert ⟨m, hmL⟩ with
    | apex => exact absurd h1 (hno ⟨m, hmL⟩)
    | layer u1 i1 hu1 hi1 =>
      cases h2 : c.vert (finNext c.pos ⟨m, hmL⟩) with
      | apex => exact absurd h2 (hno (finNext c.pos ⟨m, hmL⟩))
      | layer u2 i2 hu2 hi2 =>
        rw [h1, h2] at hstep
        rw [h1] at hmod
        simp only [vCoord] at hmod ⊢
        have hadj := hstep.1
        have hadd_mod : ∀ (a b c m : Int), (a + (b + c)) % m = ((a + b) % m + c) % m := by
          intro a b c m
          rw [← Int.add_assoc, Int.add_emod (a + b) c m, Int.add_emod ((a + b) % m) c m, Int.emod_emod]
        unfold stepSign
        by_cases hdir : (u1 + 1) % (2 * k + 1) = u2
        · simp only [hdir, ↓reduceIte]
          refine ⟨?_, ⟨by omega, by omega⟩, by omega⟩
          rw [hadd_mod, hmod]
          rcases mod_succ_cases hu1 hdir with ⟨_, rfl⟩ | ⟨heq, rfl⟩
          · exact Int.emod_eq_of_lt (by omega) (by omega)
          · have : ((u1 : Int) + 1) = ((2 * k + 1 : Nat) : Int) := by omega
            rw [this, Int.emod_self]; rfl
        · simp only [hdir, ↓reduceIte]
          have hdir2 : (u2 + 1) % (2 * k + 1) = u1 := by
            rcases hadj with ha | ha
            · exact absurd ha hdir
            · exact ha
          refine ⟨?_, ⟨by omega, by omega⟩, by omega⟩
          rw [hadd_mod, hmod]
          rcases mod_succ_cases hu2 hdir2 with ⟨_, rfl⟩ | ⟨heq, rfl⟩
          · have : ((u2 + 1 : Nat) : Int) + -1 = (u2 : Int) := by omega
            rw [this]
            exact Int.emod_eq_of_lt (by omega) (by omega)
          · have : ((0 : Nat) : Int) + -1 = -1 := by omega
            rw [this]
            have hneg : (-1 : Int) % ((2 * k + 1 : Nat) : Int) = ((2 * k + 1 : Nat) : Int) - 1 := by
              have h1 : (-1 : Int) = (((2 * k + 1 : Nat) : Int) - 1) + ((2 * k + 1 : Nat) : Int) * (-1) := by omega
              rw [h1, Int.add_mul_emod_self_left]
              exact Int.emod_eq_of_lt (by omega) (by omega)
            rw [hneg]; omega

/-- Non-Apex Odd Walk Lower Bound: Any odd closed walk avoiding `apex` has length L ≥ 2k + 1. -/
theorem nonapex_odd_walk_ge {r k L : Nat} (hk : 1 ≤ k)
    (c : ClosedWalk (Adj r k) L) (hodd : L % 2 = 1)
    (hno : ∀ t : Fin L, c.vert t ≠ .apex) : 2 * k + 1 ≤ L := by
  have ⟨hmod, ⟨hlo, hhi⟩, hpar⟩ := windingAux_props hk c hno L (Nat.le_refl L)
  have hfin0 : (⟨L % L, Nat.mod_lt _ c.pos⟩ : Fin L) = ⟨0, c.pos⟩ := Fin.ext (Nat.mod_self L)
  rw [hfin0] at hmod
  have hne0 : windingAux c L ≠ 0 := by omega
  have hvlt : vCoord (c.vert ⟨0, c.pos⟩) < 2 * k + 1 := by
    cases h : c.vert ⟨0, c.pos⟩ with
    | layer v _ hv _ => exact hv
    | apex => exact absurd h (hno ⟨0, c.pos⟩)
  -- Since (v0 + W) % M = v0 and 0 ≤ v0 < M, M divides W!
  have hdiv : ((2 * k + 1 : Nat) : Int) ∣ windingAux c L := by
    let v0 : Int := (vCoord (c.vert ⟨0, c.pos⟩) : Int)
    let M : Int := ((2 * k + 1 : Nat) : Int)
    have hq : v0 + windingAux c L = M * ((v0 + windingAux c L) / M) + (v0 + windingAux c L) % M :=
      (Int.mul_ediv_add_emod (v0 + windingAux c L) M).symm
    change (v0 + windingAux c L) % M = v0 at hmod
    rw [hmod] at hq
    refine ⟨(v0 + windingAux c L) / M, ?_⟩
    change windingAux c L = M * ((v0 + windingAux c L) / M)
    omega
  rcases hdiv with ⟨q, hq⟩
  have hqne : q ≠ 0 := by intro h0; rw [h0] at hq; omega
  by_cases hqpos : q ≥ 1
  · have : ((2 * k + 1 : Nat) : Int) * 1 ≤ ((2 * k + 1 : Nat) : Int) * q :=
      Int.mul_le_mul_of_nonneg_left hqpos (by omega)
    omega
  · have hqneg : q ≤ -1 := by omega
    have : ((2 * k + 1 : Nat) : Int) * q ≤ ((2 * k + 1 : Nat) : Int) * (-1) :=
      Int.mul_le_mul_of_nonneg_left hqneg (by omega)
    omega

/-- Theorem 4 (Odd Girth Lower Bound): Every odd closed walk in M_r(C_{2k+1})
    has length ≥ min(2k+1, 2r+1). -/
theorem oddGirth_ge_min {r k L : Nat} (hk : 1 ≤ k)
    (c : ClosedWalk (Adj r k) L) (hodd : L % 2 = 1) :
    oddGirthFormula r k ≤ L := by
  unfold oddGirthFormula
  by_cases hap : ∃ t : Fin L, c.vert t = .apex
  · have h := apex_odd_walk_ge c hodd hap
    exact Nat.le_trans (Nat.min_le_right _ _) h
  · have hno : ∀ t : Fin L, c.vert t ≠ .apex := fun t ht => hap ⟨t, ht⟩
    have h := nonapex_odd_walk_ge hk c hodd hno
    exact Nat.le_trans (Nat.min_le_left _ _) h

/-- Theorem 5a (Level-0 Odd Cycle Witness): M_r(C_{2k+1}) always contains a (2k+1)-cycle. -/
def level0OddCycle (r k : Nat) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    OddCycle (Adj r k) (2 * k + 1) where
  pos := by omega
  vert t := .layer t.val 0 t.isLt (by omega)
  step t := by
    refine ⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
  odd := by omega
  ge3 := by omega
  injective t1 t2 h := by
    injection h with hv _
    exact Fin.ext hv

/-- Theorem 5b (Apex Odd Cycle Witness): For 1 ≤ r ≤ k, M_r(C_{2k+1}) contains a (2r+1)-cycle. -/
def apexOddCycle (r k : Nat) (hr : 1 ≤ r) (hrk : r ≤ k) :
    OddCycle (Adj r k) (2 * r + 1) where
  pos := by omega
  vert t :=
    if h0 : t.val = 0 then .apex
    else if h1 : t.val ≤ r then
      .layer (t.val - 1) (r - t.val) (by omega) (by omega)
    else
      .layer (t.val - 1) (t.val - r - 1) (by omega) (by omega)
  step t := by
    have ht := t.isLt
    by_cases h0 : t.val = 0
    · have hnext : (finNext (by omega : 0 < 2 * r + 1) t).val = 1 := by
        show (t.val + 1) % (2 * r + 1) = 1
        rw [h0]; exact Nat.mod_eq_of_lt (by omega)
      simp only [h0, hnext, ↓reduceDIte]
      have h1ne : ¬ (1 = 0) := by omega
      simp only [h1ne, hr, ↓reduceDIte, Adj]
      omega
    · by_cases hlt : t.val < r
      · have hnext : (finNext (by omega : 0 < 2 * r + 1) t).val = t.val + 1 := by
          show (t.val + 1) % (2 * r + 1) = t.val + 1
          exact Nat.mod_eq_of_lt (by omega)
        have hle1 : t.val ≤ r := by omega
        have hne2 : ¬ (t.val + 1 = 0) := by omega
        have hle2 : t.val + 1 ≤ r := by omega
        simp only [h0, hnext, hle1, hne2, hle2, ↓reduceDIte, Adj]
        refine ⟨Or.inl ?_, Or.inr (Or.inr (by omega))⟩
        have : t.val - 1 + 1 = t.val := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]; omega
      · by_cases heq : t.val = r
        · have hnext : (finNext (by omega : 0 < 2 * r + 1) t).val = r + 1 := by
            show (t.val + 1) % (2 * r + 1) = r + 1
            rw [heq]; exact Nat.mod_eq_of_lt (by omega)
          have hle1 : t.val ≤ r := by omega
          have hne2 : ¬ (r + 1 = 0) := by omega
          have hle2 : ¬ (r + 1 ≤ r) := by omega
          simp only [h0, hnext, hle1, hne2, hle2, ↓reduceDIte, Adj]
          refine ⟨Or.inl ?_, Or.inl ⟨by omega, by omega⟩⟩
          have : t.val - 1 + 1 = r := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]; omega
        · by_cases hlast : t.val = 2 * r
          · have hnext : (finNext (by omega : 0 < 2 * r + 1) t).val = 0 := by
              show (t.val + 1) % (2 * r + 1) = 0
              rw [hlast]; exact Nat.mod_self _
            have hle1 : ¬ (t.val ≤ r) := by omega
            simp only [h0, hnext, hle1, ↓reduceDIte, Adj]
            omega
          · have hnext : (finNext (by omega : 0 < 2 * r + 1) t).val = t.val + 1 := by
              show (t.val + 1) % (2 * r + 1) = t.val + 1
              exact Nat.mod_eq_of_lt (by omega)
            have hle1 : ¬ (t.val ≤ r) := by omega
            have hne2 : ¬ (t.val + 1 = 0) := by omega
            have hle2 : ¬ (t.val + 1 ≤ r) := by omega
            simp only [h0, hnext, hle1, hne2, hle2, ↓reduceDIte, Adj]
            refine ⟨Or.inl ?_, Or.inr (Or.inl (by omega))⟩
            have : t.val - 1 + 1 = t.val := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]; omega
  odd := by omega
  ge3 := by omega
  injective t1 t2 h := by
    by_cases h1 : t1.val = 0 <;> by_cases h2 : t2.val = 0
    · exact Fin.ext (by omega)
    · simp only [h1, h2, ↓reduceDIte] at h
      split at h <;> contradiction
    · simp only [h1, h2, ↓reduceDIte] at h
      split at h <;> contradiction
    · simp only [h1, h2, ↓reduceDIte] at h
      by_cases ha : t1.val ≤ r <;> by_cases hb : t2.val ≤ r <;>
      simp only [ha, hb, ↓reduceDIte] at h <;>
      · injection h with hv _
        exact Fin.ext (by omega)

/-! ## Section 6: MonoCount = 1 on Non-Apex Shortest Odd Cycles (L = 2k + 1) -/

/-- Helper: if a closed walk has `monoCount ≤ 2` and odd length, then `monoCount = 1`. -/
theorem monoCount_eq_one_of_le_two {V : Type} {adj : V → V → Prop} {L : Nat}
    (χ : V → Bool) (c : ClosedWalk adj L) (hodd : L % 2 = 1)
    (hle : monoCount χ c ≤ 2) : monoCount χ c = 1 := by
  have hp := parity_monoCount χ c hodd
  omega

/-- Step-1 cyclic shift of a closed walk. -/
def shiftOne {V : Type} {adj : V → V → Prop} {L : Nat} (c : ClosedWalk adj L) :
    ClosedWalk adj L := rotateWalk c 1

theorem monoCountAux_shiftOne_eq {V : Type} {adj : V → V → Prop} {L : Nat}
    (χ : V → Bool) (c : ClosedWalk adj L) :
    ∀ n (_hn : n < L),
      monoCountAux χ (shiftOne c) n +
        (if χ (c.vert ⟨0, c.pos⟩) = χ (c.vert (finNext c.pos ⟨0, c.pos⟩)) then 1 else 0) =
      monoCountAux χ c (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [monoCountAux, c.pos]
  | succ m ih =>
    intro hm
    have hmL : m < L := by omega
    have hm1L : m + 1 < L := by omega
    have hih := ih hmL
    have hv1 : (shiftOne c).vert ⟨m, hmL⟩ = c.vert ⟨m + 1, hm1L⟩ := by
      show c.vert ⟨(m + 1) % L, _⟩ = c.vert ⟨m + 1, hm1L⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt hm1L)
    have hv2 : (shiftOne c).vert (finNext c.pos ⟨m, hmL⟩) =
        c.vert (finNext c.pos ⟨m + 1, hm1L⟩) := by
      show c.vert ⟨((m + 1) % L + 1) % L, _⟩ = c.vert ⟨(m + 1 + 1) % L, _⟩
      congr 1; apply Fin.ext
      show ((m + 1) % L + 1) % L = (m + 1 + 1) % L
      rw [Nat.mod_eq_of_lt hm1L]
    have hstep1 : monoCountAux χ (shiftOne c) (m + 1) =
        monoCountAux χ (shiftOne c) m +
          (if χ (c.vert ⟨m + 1, hm1L⟩) = χ (c.vert (finNext c.pos ⟨m + 1, hm1L⟩)) then 1 else 0) := by
      simp only [monoCountAux, hmL, ↓reduceDIte, hv1, hv2]
    have hstep2 : monoCountAux χ c (m + 1 + 1) =
        monoCountAux χ c (m + 1) +
          (if χ (c.vert ⟨m + 1, hm1L⟩) = χ (c.vert (finNext c.pos ⟨m + 1, hm1L⟩)) then 1 else 0) := by
      simp only [monoCountAux, hm1L, ↓reduceDIte]
    omega

theorem monoCount_shiftOne {V : Type} {adj : V → V → Prop} {L : Nat}
    (χ : V → Bool) (c : ClosedWalk adj L) :
    monoCount χ (shiftOne c) = monoCount χ c := by
  have hLpos := c.pos
  have h1 := monoCountAux_shiftOne_eq χ c (L - 1) (by omega)
  have hL1 : L - 1 + 1 = L := by omega
  rw [hL1] at h1
  unfold monoCount
  have hlast : monoCountAux χ (shiftOne c) (L - 1 + 1) =
      monoCountAux χ (shiftOne c) (L - 1) +
        if χ ((shiftOne c).vert ⟨L - 1, by omega⟩) =
           χ ((shiftOne c).vert (finNext c.pos ⟨L - 1, by omega⟩)) then 1 else 0 := by
    simp only [monoCountAux, show L - 1 < L by omega, ↓reduceDIte]
  rw [hL1] at hlast
  have hv1 : (shiftOne c).vert ⟨L - 1, by omega⟩ = c.vert ⟨0, c.pos⟩ := by
    show c.vert ⟨(L - 1 + 1) % L, _⟩ = c.vert ⟨0, c.pos⟩
    congr 1; apply Fin.ext; show (L - 1 + 1) % L = 0; rw [hL1, Nat.mod_self]
  have hv2 : (shiftOne c).vert (finNext c.pos ⟨L - 1, by omega⟩) =
      c.vert (finNext c.pos ⟨0, c.pos⟩) := by
    show c.vert ⟨((L - 1 + 1) % L + 1) % L, _⟩ = c.vert ⟨(0 + 1) % L, _⟩
    congr 1; apply Fin.ext; show ((L - 1 + 1) % L + 1) % L = (0 + 1) % L
    rw [hL1, Nat.mod_self]
  rw [hlast, hv1, hv2]
  omega

theorem rotateWalk_succ {V : Type} {adj : V → V → Prop} {L : Nat}
    (c : ClosedWalk adj L) (s : Nat) :
    rotateWalk c (s + 1) = shiftOne (rotateWalk c s) := by
  cases c
  simp only [rotateWalk, shiftOne]
  congr 1
  funext t
  congr 1
  apply Fin.ext
  show (t.val + (s + 1)) % L = ((t.val + 1) % L + s) % L
  rw [Nat.add_mod ((t.val + 1) % L) s L, Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

theorem rotateWalk_zero {V : Type} {adj : V → V → Prop} {L : Nat}
    (c : ClosedWalk adj L) : rotateWalk c 0 = c := by
  cases c
  simp only [rotateWalk]
  congr 1
  funext t
  congr 1
  exact Fin.ext (by show (t.val + 0) % L = t.val; simp; exact Nat.mod_eq_of_lt t.isLt)

theorem monoCount_rotateWalk {V : Type} {adj : V → V → Prop} {L : Nat}
    (χ : V → Bool) (c : ClosedWalk adj L) (s : Nat) :
    monoCount χ (rotateWalk c s) = monoCount χ c := by
  induction s with
  | zero => rw [rotateWalk_zero]
  | succ m ih => rw [rotateWalk_succ, monoCount_shiftOne, ih]

/-- Reflect a closed walk via `reflectVertex`. -/
def reflectWalk {r k L : Nat} (c : ClosedWalk (Adj r k) L) : ClosedWalk (Adj r k) L where
  pos := c.pos
  vert t := reflectVertex r k (c.vert t)
  step t := adj_reflect (c.step t)

theorem monoCount_reflectWalk {r k L : Nat} (c : ClosedWalk (Adj r k) L) :
    monoCount (wedgeColor r k) (reflectWalk c) = monoCount (wedgeColor r k) c := by
  suffices ∀ n, monoCountAux (wedgeColor r k) (reflectWalk c) n = monoCountAux (wedgeColor r k) c n
    from this L
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold monoCountAux
    rw [ih]
    congr 1
    by_cases hm : m < L
    · simp only [hm, ↓reduceDIte]
      show (if wedgeColor r k (reflectVertex r k (c.vert ⟨m, hm⟩)) =
               wedgeColor r k (reflectVertex r k (c.vert (finNext c.pos ⟨m, hm⟩))) then 1 else 0) =
           (if wedgeColor r k (c.vert ⟨m, hm⟩) =
               wedgeColor r k (c.vert (finNext c.pos ⟨m, hm⟩)) then 1 else 0)
      rw [wedgeColor_reflect, wedgeColor_reflect]
    · simp only [hm, ↓reduceDIte]

/-- If `windingAux c L = L`, every step has `stepSign = 1`. -/
theorem stepSign_eq_one_of_winding_eq {r k L : Nat} (c : ClosedWalk (Adj r k) L) :
    ∀ n (_hn : n ≤ L), windingAux c n = (n : Int) →
      ∀ (t : Nat) (_ht : t < n) (htL : t < L),
        stepSign k (vCoord (c.vert ⟨t, htL⟩)) (vCoord (c.vert (finNext c.pos ⟨t, htL⟩))) = 1 := by
  intro n
  induction n with
  | zero => intro _ _ t ht; omega
  | succ m ih =>
    intro hm hw t ht htL
    have hmL : m < L := by omega
    simp only [windingAux, hmL, ↓reduceDIte] at hw
    have hle : windingAux c m ≤ (m : Int) := by
      clear ih hw t ht htL hm hmL
      induction m with
      | zero => simp [windingAux]
      | succ j ihj =>
        simp only [windingAux]
        by_cases hj : j < L
        · simp only [hj, ↓reduceDIte]; unfold stepSign; split <;> omega
        · simp only [hj, ↓reduceDIte]; omega
    have hstep_le : stepSign k (vCoord (c.vert ⟨m, hmL⟩))
        (vCoord (c.vert (finNext c.pos ⟨m, hmL⟩))) ≤ 1 := by
      unfold stepSign; split <;> omega
    have hwm : windingAux c m = (m : Int) := by omega
    have hsm : stepSign k (vCoord (c.vert ⟨m, hmL⟩))
        (vCoord (c.vert (finNext c.pos ⟨m, hmL⟩))) = 1 := by omega
    by_cases htm : t = m
    · subst htm; exact hsm
    · exact ih (by omega) hwm t (by omega) htL

/-- If `windingAux c L = -L`, every step has `stepSign = -1`. -/
theorem stepSign_eq_neg_one_of_winding_eq_neg {r k L : Nat} (c : ClosedWalk (Adj r k) L) :
    ∀ n (_hn : n ≤ L), windingAux c n = -(n : Int) →
      ∀ (t : Nat) (_ht : t < n) (htL : t < L),
        stepSign k (vCoord (c.vert ⟨t, htL⟩)) (vCoord (c.vert (finNext c.pos ⟨t, htL⟩))) = -1 := by
  intro n
  induction n with
  | zero => intro _ _ t ht; omega
  | succ m ih =>
    intro hm hw t ht htL
    have hmL : m < L := by omega
    simp only [windingAux, hmL, ↓reduceDIte] at hw
    have hge : -(m : Int) ≤ windingAux c m := by
      clear ih hw t ht htL hm hmL
      induction m with
      | zero => simp [windingAux]
      | succ j ihj =>
        simp only [windingAux]
        by_cases hj : j < L
        · simp only [hj, ↓reduceDIte]; unfold stepSign; split <;> omega
        · simp only [hj, ↓reduceDIte]; omega
    have hstep_ge : -1 ≤ stepSign k (vCoord (c.vert ⟨m, hmL⟩))
        (vCoord (c.vert (finNext c.pos ⟨m, hmL⟩))) := by
      unfold stepSign; split <;> omega
    have hwm : windingAux c m = -(m : Int) := by omega
    have hsm : stepSign k (vCoord (c.vert ⟨m, hmL⟩))
        (vCoord (c.vert (finNext c.pos ⟨m, hmL⟩))) = -1 := by omega
    by_cases htm : t = m
    · subst htm; exact hsm
    · exact ih (by omega) hwm t (by omega) htL

/-- For a clockwise non-apex closed walk of length 2k+1 with v_t = t:
    count of left-wall (f: -1 → +1) + right-wall (g: 2k-1 → 2k+1) monochromatic edges
    over steps 0 .. n-1 (n ≤ 2k). -/
private theorem ite_pair_step {x d : Nat} {a1 a2 b1 b2 : Prop}
    [Decidable a1] [Decidable a2] [Decidable b1] [Decidable b2]
    (hih : x ≤ (if a1 then 1 else 0) + (if a2 then 1 else 0))
    (hd : d ≤ 1)
    (h1 : a1 → b1) (h2 : a2 → b2)
    (hgain : d = 0 ∨ (¬ a1 ∧ b1) ∨ (¬ a2 ∧ b2)) :
    x + d ≤ (if b1 then 1 else 0) + (if b2 then 1 else 0) := by
  by_cases ha1 : a1 <;> by_cases ha2 : a2 <;> by_cases hb1 : b1 <;> by_cases hb2 : b2 <;>
    simp_all <;> omega

theorem clockwise_mono_prefix_bound {r k : Nat} (hk : 1 ≤ k)
    (c : ClosedWalk (Adj r k) (2 * k + 1))
    (hno : ∀ t : Fin (2 * k + 1), c.vert t ≠ .apex)
    (hv : ∀ t : Fin (2 * k + 1), vCoord (c.vert t) = t.val) :
    ∀ n (_hn : n ≤ 2 * k),
      monoCountAux (wedgeColor r k) c n ≤
        (if ((n : Int) - (iCoord (c.vert ⟨n, by omega⟩) : Int) ≥ 1 ∧
             (0 : Int) - (iCoord (c.vert ⟨0, c.pos⟩) : Int) ≤ -1) then 1 else 0) +
        (if ((n : Int) + (iCoord (c.vert ⟨n, by omega⟩) : Int) ≥ ((2 * k + 1 : Nat) : Int)) then 1 else 0) := by
  cases h00 : c.vert ⟨0, c.pos⟩ with
  | apex => exact absurd h00 (hno ⟨0, c.pos⟩)
  | layer v00 i0_val hv00 hi00 =>
  simp only [iCoord]
  intro n
  induction n with
  | zero =>
    intro _
    simp [monoCountAux]
  | succ m ih =>
    intro hm
    have hmL : m < 2 * k + 1 := by omega
    have hm1L : m + 1 < 2 * k + 1 := by omega
    have hih := ih (by omega)
    simp only [monoCountAux, hmL, ↓reduceDIte]
    have hnext : finNext c.pos ⟨m, hmL⟩ = ⟨m + 1, hm1L⟩ := by
      apply Fin.ext; show (m + 1) % (2 * k + 1) = m + 1; exact Nat.mod_eq_of_lt hm1L
    rw [hnext]
    have hstep := c.step ⟨m, hmL⟩
    rw [hnext] at hstep
    cases h1 : c.vert ⟨m, hmL⟩ with
    | apex => exact absurd h1 (hno ⟨m, hmL⟩)
    | layer u1 i1 hu1 hi1 =>
      cases h2 : c.vert ⟨m + 1, hm1L⟩ with
      | apex => exact absurd h2 (hno ⟨m + 1, hm1L⟩)
      | layer u2 i2 hu2 hi2 =>
        have hvu1 : u1 = m := by have := hv ⟨m, hmL⟩; rw [h1] at this; exact this
        have hvu2 : u2 = m + 1 := by have := hv ⟨m + 1, hm1L⟩; rw [h2] at this; exact this
        rw [h1, h2] at hstep
        rw [h1] at hih
        have hfg : ((m : Int) - (i1 : Int) ≤ ((m + 1 : Nat) : Int) - (i2 : Int)) ∧
                   ((m : Int) + (i1 : Int) ≤ ((m + 1 : Nat) : Int) + (i2 : Int)) := by
          rcases hstep.2 with ⟨rfl, rfl⟩ | hup | hdn <;> omega
        by_cases hcol : wedgeColor r k (.layer u1 i1 hu1 hi1) =
                        wedgeColor r k (.layer u2 i2 hu2 hi2)
        · simp only [hcol, ↓reduceIte]
          rcases hstep.2 with ⟨hi10, hi20⟩ | hup | hdn
          · subst hi10; subst hi20
            exfalso
            have h0 := (mono_level0_iff hk hi1 hu1 hu2 hstep.1).mp hcol
            omega
          · subst hup
            have hw := (mono_inter_iff hk hu1 hu2 hi1 hi2 hstep.1).mp hcol
            dsimp only at hih ⊢; exact ite_pair_step hih (by omega) (fun _ => by omega) (fun _ => by omega) (by omega)
          · subst hdn
            have hw := (mono_inter_iff hk hu2 hu1 hi2 hi1 (cycleAdj_symm hstep.1)).mp hcol.symm
            have hf0 : (0 : Int) - (i0_val : Int) ≤ (m : Int) - ((i2 + 1 : Nat) : Int) := by
              clear hih hcol hw hfg hstep
              have hmono_f : ∀ t (_ht : t ≤ m),
                  (0 : Int) - (i0_val : Int) ≤ (t : Int) - (iCoord (c.vert ⟨t, by omega⟩) : Int) := by
                intro t
                induction t with
                | zero => intro _; rw [h00]; simp only [iCoord]; omega
                | succ j ihj =>
                  intro hj
                  have h1' := ihj (by omega)
                  have hs := c.step ⟨j, by omega⟩
                  have hn' : finNext c.pos ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := by
                    apply Fin.ext; show (j + 1) % (2 * k + 1) = j + 1
                    exact Nat.mod_eq_of_lt (by omega)
                  rw [hn'] at hs
                  cases ha : c.vert ⟨j, by omega⟩ with
                  | apex => exact absurd ha (hno ⟨j, by omega⟩)
                  | layer _ ia _ _ =>
                    cases hb : c.vert ⟨j + 1, by omega⟩ with
                    | apex => exact absurd hb (hno ⟨j + 1, by omega⟩)
                    | layer _ ib _ _ =>
                      rw [ha, hb] at hs
                      simp only [ha, iCoord] at h1'
                      simp only [iCoord]
                      rcases hs.2 with ⟨rfl, rfl⟩ | hu' | hd' <;> omega
              have := hmono_f m (Nat.le_refl m)
              rw [h1] at this; exact this
            dsimp only at hih ⊢; exact ite_pair_step hih (by omega) (fun _ => by omega) (fun _ => by omega) (by omega)
        · simp only [hcol, ↓reduceIte]
          dsimp only at hih ⊢; exact ite_pair_step hih (by omega) (fun _ => by omega) (fun _ => by omega) (Or.inl rfl)

/-- Complete proof of monoCount = 1 for any clockwise non-apex (2k+1)-walk with v_t = t. -/
theorem clockwise_nonapex_mono_eq_one {r k : Nat} (hk : 1 ≤ k)
    (c : ClosedWalk (Adj r k) (2 * k + 1))
    (hno : ∀ t : Fin (2 * k + 1), c.vert t ≠ .apex)
    (hv : ∀ t : Fin (2 * k + 1), vCoord (c.vert t) = t.val) :
    monoCount (wedgeColor r k) c = 1 := by
  apply monoCount_eq_one_of_le_two (wedgeColor r k) c (by omega)
  have hpref := clockwise_mono_prefix_bound hk c hno hv (2 * k) (Nat.le_refl _)
  unfold monoCount
  simp only [monoCountAux, show 2 * k < 2 * k + 1 by omega, ↓reduceDIte]
  have hnext : finNext c.pos ⟨2 * k, by omega⟩ = ⟨0, c.pos⟩ := by
    apply Fin.ext; show (2 * k + 1) % (2 * k + 1) = 0; exact Nat.mod_self _
  rw [hnext]
  have hstep := c.step ⟨2 * k, by omega⟩
  rw [hnext] at hstep
  cases h2k : c.vert ⟨2 * k, by omega⟩ with
  | apex => exact absurd h2k (hno ⟨2 * k, by omega⟩)
  | layer u2k i2k hu2k hi2k =>
    cases h0 : c.vert ⟨0, c.pos⟩ with
    | apex => exact absurd h0 (hno ⟨0, c.pos⟩)
    | layer u0 i0 hu0 hi0 =>
      have hvu2k : u2k = 2 * k := by have := hv ⟨2 * k, by omega⟩; rw [h2k] at this; exact this
      have hvu0 : u0 = 0 := by have := hv ⟨0, c.pos⟩; rw [h0] at this; exact this
      rw [h2k, h0] at hstep hpref
      simp only [iCoord] at hpref
      by_cases hcol : wedgeColor r k (.layer u2k i2k hu2k hi2k) =
                      wedgeColor r k (.layer u0 i0 hu0 hi0)
      · simp only [hcol, ↓reduceIte]
        rcases hstep.2 with ⟨hi2k0, hi00⟩ | hup | hdn
        · subst hi2k0; subst hi00
          by_cases hc1 : ((2 * k : Nat) : Int) - ((0 : Nat) : Int) ≥ 1 ∧ (0 : Int) - ((0 : Nat) : Int) ≤ -1
          · omega
          · by_cases hc2 : ((2 * k : Nat) : Int) + ((0 : Nat) : Int) ≥ ((2 * k + 1 : Nat) : Int)
            · omega
            · simp only [hc1, hc2, ↓reduceIte] at hpref; omega
        · subst hup
          exfalso
          have hw := (mono_inter_iff hk hu2k hu0 hi2k hi0 hstep.1).mp hcol
          omega
        · subst hdn
          exfalso
          have hw := (mono_inter_iff hk hu0 hu2k hi0 hi2k (cycleAdj_symm hstep.1)).mp hcol.symm
          omega
      · simp only [hcol, ↓reduceIte]
        have h1 : (if ((2 * k : Nat) : Int) - (i2k : Int) ≥ 1 ∧ (0 : Int) - (i0 : Int) ≤ -1 then 1 else 0) ≤ 1 := by
          split <;> omega
        have h2 : (if ((2 * k : Nat) : Int) + (i2k : Int) ≥ ((2 * k + 1 : Nat) : Int) then 1 else 0) ≤ 1 := by
          split <;> omega
        have hle2 : monoCountAux (wedgeColor r k) c (2 * k) ≤ 2 :=
          Nat.le_trans hpref (Nat.add_le_add h1 h2)
        omega

/-- Theorem 7a (All Non-Apex Shortest Odd Cycles): Every non-apex closed walk of
    length 2k+1 in M_r(C_{2k+1}) has monoCount = 1 under wedgeColor. -/
theorem nonapex_shortest_mono_eq_one {r k : Nat} (hk : 1 ≤ k)
    (c : ClosedWalk (Adj r k) (2 * k + 1))
    (hno : ∀ t : Fin (2 * k + 1), c.vert t ≠ .apex) :
    monoCount (wedgeColor r k) c = 1 := by
  have ⟨hmod, ⟨hlo, hhi⟩, hpar⟩ := windingAux_props hk c hno (2 * k + 1) (Nat.le_refl _)
  have hfin0 : (⟨(2 * k + 1) % (2 * k + 1), Nat.mod_lt _ c.pos⟩ : Fin (2 * k + 1)) = ⟨0, c.pos⟩ :=
    Fin.ext (Nat.mod_self _)
  rw [hfin0] at hmod
  have hvlt : vCoord (c.vert ⟨0, c.pos⟩) < 2 * k + 1 := by
    cases h : c.vert ⟨0, c.pos⟩ with
    | layer v _ hv _ => exact hv
    | apex => exact absurd h (hno ⟨0, c.pos⟩)
  have hdiv : ((2 * k + 1 : Nat) : Int) ∣ windingAux c (2 * k + 1) := by
    let v0 : Int := (vCoord (c.vert ⟨0, c.pos⟩) : Int)
    let M : Int := ((2 * k + 1 : Nat) : Int)
    have hq : v0 + windingAux c (2 * k + 1) =
        M * ((v0 + windingAux c (2 * k + 1)) / M) + (v0 + windingAux c (2 * k + 1)) % M :=
      (Int.mul_ediv_add_emod (v0 + windingAux c (2 * k + 1)) M).symm
    change (v0 + windingAux c (2 * k + 1)) % M = v0 at hmod
    rw [hmod] at hq
    refine ⟨(v0 + windingAux c (2 * k + 1)) / M, ?_⟩
    change windingAux c (2 * k + 1) = M * ((v0 + windingAux c (2 * k + 1)) / M)
    omega
  rcases hdiv with ⟨q, hq⟩
  have hwind : windingAux c (2 * k + 1) = ((2 * k + 1 : Nat) : Int) ∨
               windingAux c (2 * k + 1) = -((2 * k + 1 : Nat) : Int) := by
    have hqne : q ≠ 0 := by intro h0; rw [h0] at hq; omega
    by_cases hq1 : q = 1
    · left; rw [hq1] at hq; omega
    · by_cases hqm1 : q = -1
      · right; rw [hqm1] at hq; omega
      · exfalso
        by_cases hq2 : q ≥ 2
        · have : ((2 * k + 1 : Nat) : Int) * 2 ≤ ((2 * k + 1 : Nat) : Int) * q :=
            Int.mul_le_mul_of_nonneg_left hq2 (by omega)
          omega
        · have hqm2 : q ≤ -2 := by omega
          have : ((2 * k + 1 : Nat) : Int) * q ≤ ((2 * k + 1 : Nat) : Int) * (-2) :=
            Int.mul_le_mul_of_nonneg_left hqm2 (by omega)
          omega
  have solve_cw : ∀ (w : ClosedWalk (Adj r k) (2 * k + 1)),
      (∀ t : Fin (2 * k + 1), w.vert t ≠ .apex) →
      (∀ t : Fin (2 * k + 1), (vCoord (w.vert t) + 1) % (2 * k + 1) = vCoord (w.vert (finNext w.pos t))) →
      monoCount (wedgeColor r k) w = 1 := by
    intro w hnow hcw
    have hformula : ∀ t : Nat, (ht : t < 2 * k + 1) →
        vCoord (w.vert ⟨t, ht⟩) = (vCoord (w.vert ⟨0, w.pos⟩) + t) % (2 * k + 1) := by
      intro t
      induction t with
      | zero =>
        intro _
        cases h : w.vert ⟨0, w.pos⟩ with
        | layer v _ hv _ => simp [vCoord]; exact (Nat.mod_eq_of_lt hv).symm
        | apex => exact absurd h (hnow ⟨0, w.pos⟩)
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hstep := hcw ⟨m, by omega⟩
        have hn : finNext w.pos ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
          apply Fin.ext; show (m + 1) % (2 * k + 1) = m + 1; exact Nat.mod_eq_of_lt hm
        rw [hn] at hstep
        rw [← hstep, hprev]
        rw [Nat.add_mod ((vCoord (w.vert ⟨0, w.pos⟩) + m) % (2 * k + 1)) 1 (2 * k + 1),
            Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    let v0 := vCoord (w.vert ⟨0, w.pos⟩)
    let s := (2 * k + 1 - v0) % (2 * k + 1)
    let w' := rotateWalk w s
    rw [← monoCount_rotateWalk (wedgeColor r k) w s]
    apply clockwise_nonapex_mono_eq_one hk w'
    · intro t; exact hnow _
    · intro t
      show vCoord (w.vert ⟨(t.val + s) % (2 * k + 1), _⟩) = t.val
      rw [hformula ((t.val + s) % (2 * k + 1)) (Nat.mod_lt _ w.pos)]
      have hv0lt : v0 < 2 * k + 1 := by
        show vCoord (w.vert ⟨0, w.pos⟩) < 2 * k + 1
        cases h : w.vert ⟨0, w.pos⟩ with
        | layer v _ hv _ => exact hv
        | apex => exact absurd h (hnow ⟨0, w.pos⟩)
      have htlt := t.isLt
      have h1 : (v0 + (t.val + s) % (2 * k + 1)) % (2 * k + 1) =
          (v0 + (t.val + s)) % (2 * k + 1) := by
        rw [Nat.add_mod v0 ((t.val + s) % (2 * k + 1)), Nat.mod_mod, ← Nat.add_mod]
      change (v0 + (t.val + s) % (2 * k + 1)) % (2 * k + 1) = t.val
      rw [h1]
      have h2 : (v0 + s) % (2 * k + 1) = 0 := by
        show (v0 + (2 * k + 1 - v0) % (2 * k + 1)) % (2 * k + 1) = 0
        rw [Nat.add_mod v0 ((2 * k + 1 - v0) % (2 * k + 1)), Nat.mod_mod, ← Nat.add_mod]
        have : v0 + (2 * k + 1 - v0) = 2 * k + 1 := by omega
        rw [this, Nat.mod_self]
      have h3 : (v0 + (t.val + s)) % (2 * k + 1) = ((v0 + s) % (2 * k + 1) + t.val) % (2 * k + 1) := by
        rw [Nat.add_mod ((v0 + s) % (2 * k + 1)) t.val, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [h3, h2, Nat.zero_add, Nat.mod_eq_of_lt htlt]
  rcases hwind with hpos | hneg
  · apply solve_cw c hno
    intro t
    have hs := stepSign_eq_one_of_winding_eq c (2 * k + 1) (Nat.le_refl _) hpos t.val t.isLt t.isLt
    unfold stepSign at hs
    split at hs
    · assumption
    · omega
  · rw [← monoCount_reflectWalk c]
    apply solve_cw (reflectWalk c)
    · intro t
      show reflectVertex r k (c.vert t) ≠ .apex
      cases h : c.vert t with
      | layer _ _ _ _ => simp [reflectVertex]
      | apex => exact absurd h (hno t)
    · intro t
      have hs := stepSign_eq_neg_one_of_winding_eq_neg c (2 * k + 1) (Nat.le_refl _) hneg t.val t.isLt t.isLt
      have hstep := c.step t
      cases h1 : c.vert t with
      | apex => exact absurd h1 (hno t)
      | layer u1 i1 hu1 hi1 =>
        cases h2 : c.vert (finNext c.pos t) with
        | apex => exact absurd h2 (hno (finNext c.pos t))
        | layer u2 i2 hu2 hi2 =>
          rw [h1, h2] at hstep hs
          show (vCoord (reflectVertex r k (c.vert t)) + 1) % (2 * k + 1) =
               vCoord (reflectVertex r k (c.vert (finNext c.pos t)))
          rw [h1, h2]
          simp only [reflectVertex, vCoord] at hs ⊢
          have hne : (u1 + 1) % (2 * k + 1) ≠ u2 := by
            unfold stepSign at hs; split at hs <;> omega
          have hrev : (u2 + 1) % (2 * k + 1) = u1 := by
            rcases hstep.1 with ha | ha
            · exact absurd ha hne
            · exact ha
          rcases mod_succ_cases hu2 hrev with ⟨_, rfl⟩ | ⟨heq, rfl⟩
          · have : 2 * k - (u2 + 1) + 1 = 2 * k - u2 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          · have : 2 * k - 0 + 1 = 2 * k + 1 := by omega
            rw [this, Nat.mod_self]; omega

/-! ## Section 7: MonoCount = 1 on Apex Shortest Odd Cycles (L = 2r + 1) -/

/-- The wedge predicate: i ≤ v ≤ 2k - i. -/
abbrev inWedge (k v i : Nat) : Prop := i ≤ v ∧ v ≤ 2 * k - i

/-- Key Invariant (`outside_wedge_closed_upward`): Once a strictly ascending leg leaves
    the wedge, it can NEVER re-enter the wedge at any higher level. -/
theorem outside_wedge_closed_upward {k u v i : Nat}
    (hu : u < 2 * k + 1) (hv : v < 2 * k + 1)
    (hadj : cycleAdj k u v) (hout : ¬ inWedge k u i) :
    ¬ inWedge k v (i + 1) := by
  rcases cycleAdj_cases hu hv hadj with h1 | h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Number of monochromatic edges on a strictly ascending path of vertices
    (w 0, 0) → (w 1, 1) → ... → (w (r-1), r-1). -/
def ascLegMono (r k : Nat) (w : Nat → Nat) (hw : ∀ i, i < r → w i < 2 * k + 1) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      ascLegMono r k w hw n +
      if h : n + 1 < r then
        if wedgeColor r k (.layer (w n) n (hw n (by omega)) (by omega)) =
           wedgeColor r k (.layer (w (n + 1)) (n + 1) (hw (n + 1) h) h)
        then 1 else 0
      else 0

/-- Along any strictly ascending leg, `ascLegMono n` is 0 while still inside the wedge,
    and at most 1 once outside the wedge! -/
theorem ascLegMono_bound {r k : Nat} (hk : 1 ≤ k) (w : Nat → Nat)
    (hw : ∀ i, i < r → w i < 2 * k + 1)
    (hadj : ∀ i, i + 1 < r → cycleAdj k (w i) (w (i + 1))) :
    ∀ n (_hn : n < r),
      ascLegMono r k w hw n ≤ if inWedge k (w n) n then 0 else 1 := by
  intro n
  induction n with
  | zero =>
    intro _; simp [ascLegMono]
  | succ m ih =>
    intro hm
    have hih := ih (by omega)
    simp only [ascLegMono, hm, ↓reduceDIte]
    by_cases hwin1 : inWedge k (w m) m
    · simp only [eq_true hwin1, ↓reduceIte] at hih
      by_cases hwin2 : inWedge k (w (m + 1)) (m + 1)
      · simp only [eq_true hwin2, ↓reduceIte]
        have hbichrom : wedgeColor r k (.layer (w m) m (hw m (by omega)) (by omega)) ≠
            wedgeColor r k (.layer (w (m + 1)) (m + 1) (hw (m + 1) hm) hm) := by
          intro hcol
          have h := (mono_inter_iff hk (hw m (by omega)) (hw (m + 1) hm) (by omega) hm (hadj m hm)).mp hcol
          omega
        simp only [eq_false hbichrom, ↓reduceIte]; omega
      · simp only [eq_false hwin2, ↓reduceIte]
        split <;> omega
    · simp only [eq_false hwin1, ↓reduceIte] at hih
      have hwin2 : ¬ inWedge k (w (m + 1)) (m + 1) :=
        outside_wedge_closed_upward (hw m (by omega)) (hw (m + 1) hm) (hadj m hm) hwin1
      simp only [eq_false hwin2, ↓reduceIte]
      have hbichrom : wedgeColor r k (.layer (w m) m (hw m (by omega)) (by omega)) ≠
          wedgeColor r k (.layer (w (m + 1)) (m + 1) (hw (m + 1) hm) hm) := by
        intro hcol
        have h := (mono_inter_iff hk (hw m (by omega)) (hw (m + 1) hm) (by omega) hm (hadj m hm)).mp hcol
        omega
      simp only [eq_false hbichrom, ↓reduceIte]; omega

/-- Total monochromatic edges on an entire ascending leg (including the apex edge) is ≤ 1. -/
theorem ascLeg_total_le_one {r k : Nat} (hk : 1 ≤ k) (hr : 1 ≤ r) (w : Nat → Nat)
    (hw : ∀ i, i < r → w i < 2 * k + 1)
    (hadj : ∀ i, i + 1 < r → cycleAdj k (w i) (w (i + 1))) :
    ascLegMono r k w hw (r - 1) +
      (if wedgeColor r k (.layer (w (r - 1)) (r - 1) (hw (r - 1) (by omega)) (by omega)) =
          wedgeColor r k .apex then 1 else 0) ≤ 1 := by
  have h := ascLegMono_bound hk w hw hadj (r - 1) (by omega)
  by_cases hwin : inWedge k (w (r - 1)) (r - 1)
  · simp only [eq_true hwin, ↓reduceIte] at h
    split <;> omega
  · simp only [eq_false hwin, ↓reduceIte] at h
    have hap : wedgeColor r k (.layer (w (r - 1)) (r - 1) (hw (r - 1) (by omega)) (by omega)) ≠
        wedgeColor r k .apex := by
      intro hcol
      have ⟨h1, h2, _⟩ := (mono_apex_iff hr (hw (r - 1) (by omega))).mp hcol
      exact hwin ⟨h1, h2⟩
    simp only [hap, ↓reduceIte]; omega

/-- Key Zero-Mono Lemma: Any strictly ascending leg starting at w(0) = 0 has
    ZERO monochromatic edges (including its apex edge)! -/
theorem ascLeg_from_zero_eq_zero {r k : Nat} (hk : 1 ≤ k) (hr : 1 ≤ r) (w : Nat → Nat)
    (hw : ∀ i, i < r → w i < 2 * k + 1)
    (hadj : ∀ i, i + 1 < r → cycleAdj k (w i) (w (i + 1)))
    (hw0 : w 0 = 0) :
    ascLegMono r k w hw (r - 1) +
      (if wedgeColor r k (.layer (w (r - 1)) (r - 1) (hw (r - 1) (by omega)) (by omega)) =
          wedgeColor r k .apex then 1 else 0) = 0 := by
  have hinv : ∀ n (hn : n < r),
      ascLegMono r k w hw n = 0 ∧ (inWedge k (w n) n → w n = n) := by
    intro n
    induction n with
    | zero =>
      intro _; exact ⟨rfl, fun _ => hw0⟩
    | succ m ih =>
      intro hm
      have ⟨hmono_m, hwm_eq⟩ := ih (by omega)
      simp only [ascLegMono, hm, ↓reduceDIte, hmono_m, Nat.zero_add]
      by_cases hwin1 : inWedge k (w m) m
      · have hm_eq := hwm_eq hwin1
        have hstep := hadj m hm
        have hbichrom : wedgeColor r k (.layer (w m) m (hw m (by omega)) (by omega)) ≠
            wedgeColor r k (.layer (w (m + 1)) (m + 1) (hw (m + 1) hm) hm) := by
          intro hcol
          have h := (mono_inter_iff hk (hw m (by omega)) (hw (m + 1) hm) (by omega) hm hstep).mp hcol
          omega
        simp only [eq_false hbichrom, ↓reduceIte]
        refine ⟨trivial, ?_⟩
        intro hwin2
        rcases cycleAdj_cases (hw m (by omega)) (hw (m + 1) hm) hstep with h1 | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · have hwin2 : ¬ inWedge k (w (m + 1)) (m + 1) :=
          outside_wedge_closed_upward (hw m (by omega)) (hw (m + 1) hm) (hadj m hm) hwin1
        have hbichrom : wedgeColor r k (.layer (w m) m (hw m (by omega)) (by omega)) ≠
            wedgeColor r k (.layer (w (m + 1)) (m + 1) (hw (m + 1) hm) hm) := by
          intro hcol
          have h := (mono_inter_iff hk (hw m (by omega)) (hw (m + 1) hm) (by omega) hm (hadj m hm)).mp hcol
          omega
        simp only [eq_false hbichrom, ↓reduceIte]
        exact ⟨trivial, fun h => absurd h hwin2⟩
  have ⟨hmono_r, hwr_eq⟩ := hinv (r - 1) (by omega)
  rw [hmono_r, Nat.zero_add]
  have hap : wedgeColor r k (.layer (w (r - 1)) (r - 1) (hw (r - 1) (by omega)) (by omega)) ≠
      wedgeColor r k .apex := by
    intro hcol
    have ⟨h1, h2, hp⟩ := (mono_apex_iff hr (hw (r - 1) (by omega))).mp hcol
    have heq := hwr_eq ⟨h1, h2⟩
    omega
  simp only [hap, ↓reduceIte]

/-- Theorem 7b (All Apex Shortest Odd Cycles): Every closed walk of length 2r+1
    visiting `apex` has `monoCount = 1` under `wedgeColor`. -/
theorem apex_shortest_mono_eq_one {r k : Nat} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (c : ClosedWalk (Adj r k) (2 * r + 1))
    (hap : ∃ t : Fin (2 * r + 1), c.vert t = .apex) :
    monoCount (wedgeColor r k) c = 1 := by
  rcases hap with ⟨t0, ht0⟩
  rw [← monoCount_rotateWalk (wedgeColor r k) c t0.val]
  let w := rotateWalk c t0.val
  have hw0 : w.vert ⟨0, w.pos⟩ = .apex := by
    show c.vert ⟨(0 + t0.val) % (2 * r + 1), _⟩ = .apex
    have : (⟨(0 + t0.val) % (2 * r + 1), Nat.mod_lt _ c.pos⟩ : Fin (2 * r + 1)) = t0 := by
      apply Fin.ext; show (0 + t0.val) % (2 * r + 1) = t0.val; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt t0.isLt
    rw [this, ht0]
  have hd0 : distApex (w.vert ⟨0, w.pos⟩) = 0 := by rw [hw0]; rfl
  have ⟨t1, ht1⟩ := exists_level0_edge_of_odd_walk w (by omega)
  have ⟨u1, v1, hu1, hv1, _, hwt1, hwt1n⟩ := levelParity_flips_unless_level0 (w.step t1) ht1
  have hd1 : distApex (w.vert t1) = r := by rw [hwt1]; simp [distApex]
  have hd2 : distApex (w.vert (finNext w.pos t1)) = r := by rw [hwt1n]; simp [distApex]
  have ht1_ge : r ≤ t1.val := by
    have := distApex_bound_walk w t1.val t1.isLt
    rw [hd0, hd1] at this; omega
  have ht1_le : t1.val ≤ r := by
    by_cases hlast : t1.val + 1 = 2 * r + 1
    · have : finNext w.pos t1 = ⟨0, w.pos⟩ := by
        apply Fin.ext; show (t1.val + 1) % (2 * r + 1) = 0; rw [hlast, Nat.mod_self]
      rw [this, hd0] at hd2; omega
    · have hlt : t1.val + 1 < 2 * r + 1 := by omega
      have hfn : finNext w.pos t1 =
          ⟨((2 * r + 1) - ((2 * r + 1) - (t1.val + 1))) % (2 * r + 1), Nat.mod_lt _ w.pos⟩ := by
        apply Fin.ext
        show (t1.val + 1) % (2 * r + 1) = ((2 * r + 1) - ((2 * r + 1) - (t1.val + 1))) % (2 * r + 1)
        have : (2 * r + 1) - ((2 * r + 1) - (t1.val + 1)) = t1.val + 1 := by omega
        rw [this]
      have := distApex_bound_walk_rev w ((2 * r + 1) - (t1.val + 1)) (by omega)
      rw [← hfn, hd0, hd2] at this; omega
  have ht1_eq : t1.val = r := by omega
  -- Helper: distance increases by at most d over d forward steps
  have hwalk_diff : ∀ (a d : Nat) (had : a + d < 2 * r + 1),
      distApex (w.vert ⟨a + d, had⟩) ≤ distApex (w.vert ⟨a, by omega⟩) + d ∧
      distApex (w.vert ⟨a, by omega⟩) ≤ distApex (w.vert ⟨a + d, had⟩) + d := by
    intro a d
    induction d with
    | zero =>
      intro had
      have hz : (⟨a + 0, had⟩ : Fin (2 * r + 1)) = ⟨a, by omega⟩ := by
        apply Fin.ext; show a + 0 = a; omega
      rw [hz]; exact ⟨by omega, by omega⟩
    | succ j ihj =>
      intro hj
      have ⟨h1, h2⟩ := ihj (by omega)
      have hs := distApex_step (w.step ⟨a + j, by omega⟩)
      have hn : finNext w.pos ⟨a + j, by omega⟩ = ⟨a + (j + 1), hj⟩ := by
        apply Fin.ext; show (a + j + 1) % (2 * r + 1) = a + (j + 1)
        have : a + j + 1 = a + (j + 1) := by omega
        rw [this, Nat.mod_eq_of_lt hj]
      rw [hn] at hs
      exact ⟨by omega, by omega⟩
  have hdist_desc : ∀ m (hm : m ≤ r), distApex (w.vert ⟨m, by omega⟩) = m := by
    intro m hm
    have hup := distApex_bound_walk w m (by omega)
    rw [hd0] at hup
    have hrm := (hwalk_diff m (r - m) (by omega)).1
    have hmr : (⟨m + (r - m), by omega⟩ : Fin (2 * r + 1)) = t1 := by
      apply Fin.ext; show m + (r - m) = t1.val; omega
    rw [hmr, hd1] at hrm
    omega
  have hdist_asc : ∀ m (hm : m < r), distApex (w.vert ⟨r + 1 + m, by omega⟩) = r - m := by
    intro m hm
    have hrev := distApex_bound_walk_rev w (r - m) (by omega)
    have heq : (⟨((2 * r + 1) - (r - m)) % (2 * r + 1), Nat.mod_lt _ w.pos⟩ : Fin (2 * r + 1)) =
        ⟨r + 1 + m, by omega⟩ := by
      apply Fin.ext
      show ((2 * r + 1) - (r - m)) % (2 * r + 1) = r + 1 + m
      have : (2 * r + 1) - (r - m) = r + 1 + m := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [heq, hd0] at hrev
    have h0' := (hwalk_diff (r + 1) m (by omega)).2
    have hr1 : (⟨r + 1, by omega⟩ : Fin (2 * r + 1)) = finNext w.pos t1 := by
      apply Fin.ext; show r + 1 = (t1.val + 1) % (2 * r + 1)
      rw [ht1_eq, Nat.mod_eq_of_lt (by omega)]
    rw [hr1, hd2] at h0'
    omega
  let uLeg : Nat → Nat := fun i =>
    if h : i < r then vCoord (w.vert ⟨r - i, by omega⟩) else 0
  let vLeg : Nat → Nat := fun i =>
    if h : i < r then vCoord (w.vert ⟨r + 1 + i, by omega⟩) else 0
  have huLeg_vert : ∀ i (hi : i < r),
      ∃ hu : uLeg i < 2 * k + 1, w.vert ⟨r - i, by omega⟩ = .layer (uLeg i) i hu hi := by
    intro i hi
    have hd := hdist_desc (r - i) (by omega)
    cases hv : w.vert ⟨r - i, by omega⟩ with
    | apex => rw [hv] at hd; simp [distApex] at hd; omega
    | layer vv ii hvv hii =>
      rw [hv] at hd; simp only [distApex] at hd
      have hieq : ii = i := by omega
      have hveq : uLeg i = vv := by simp [uLeg, hi, hv, vCoord]
      subst hieq
      refine ⟨hveq ▸ hvv, ?_⟩
      congr 1; exact hveq.symm
  have hvLeg_vert : ∀ i (hi : i < r),
      ∃ hv : vLeg i < 2 * k + 1, w.vert ⟨r + 1 + i, by omega⟩ = .layer (vLeg i) i hv hi := by
    intro i hi
    have hd := hdist_asc i hi
    cases hv : w.vert ⟨r + 1 + i, by omega⟩ with
    | apex => rw [hv] at hd; simp [distApex] at hd; omega
    | layer vv ii hvv hii =>
      rw [hv] at hd; simp only [distApex] at hd
      have hieq : ii = i := by omega
      have hveq : vLeg i = vv := by simp [vLeg, hi, hv, vCoord]
      subst hieq
      refine ⟨hveq ▸ hvv, ?_⟩
      congr 1; exact hveq.symm
  have huLeg_lt : ∀ i, i < r → uLeg i < 2 * k + 1 := fun i hi => (huLeg_vert i hi).1
  have hvLeg_lt : ∀ i, i < r → vLeg i < 2 * k + 1 := fun i hi => (hvLeg_vert i hi).1
  have huLeg_adj : ∀ i, i + 1 < r → cycleAdj k (uLeg i) (uLeg (i + 1)) := by
    intro i hi
    have hs := w.step ⟨r - (i + 1), by omega⟩
    have hn : finNext w.pos ⟨r - (i + 1), by omega⟩ = ⟨r - i, by omega⟩ := by
      apply Fin.ext; show (r - (i + 1) + 1) % (2 * r + 1) = r - i
      have : r - (i + 1) + 1 = r - i := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hn] at hs
    have ⟨_, h1⟩ := huLeg_vert (i + 1) hi
    have ⟨_, h2⟩ := huLeg_vert i (by omega)
    rw [h1, h2] at hs
    exact cycleAdj_symm hs.1
  have hvLeg_adj : ∀ i, i + 1 < r → cycleAdj k (vLeg i) (vLeg (i + 1)) := by
    intro i hi
    have hs := w.step ⟨r + 1 + i, by omega⟩
    have hn : finNext w.pos ⟨r + 1 + i, by omega⟩ = ⟨r + 1 + (i + 1), by omega⟩ := by
      apply Fin.ext; show (r + 1 + i + 1) % (2 * r + 1) = r + 1 + (i + 1)
      have : r + 1 + i + 1 = r + 1 + (i + 1) := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hn] at hs
    have ⟨_, h1⟩ := hvLeg_vert i (by omega)
    have ⟨_, h2⟩ := hvLeg_vert (i + 1) hi
    rw [h1, h2] at hs
    exact hs.1
  have hdesc_sum : ∀ m (hm : m < r),
      monoCountAux (wedgeColor r k) w (r - m) + ascLegMono r k uLeg huLeg_lt m =
      monoCountAux (wedgeColor r k) w r := by
    intro m
    induction m with
    | zero => intro _; simp [ascLegMono]
    | succ j ih =>
      intro hj
      have hih := ih (by omega)
      have hrm : r - (j + 1) + 1 = r - j := by omega
      have hstep_m : monoCountAux (wedgeColor r k) w (r - (j + 1) + 1) =
          monoCountAux (wedgeColor r k) w (r - (j + 1)) +
          if wedgeColor r k (w.vert ⟨r - (j + 1), by omega⟩) =
             wedgeColor r k (w.vert (finNext w.pos ⟨r - (j + 1), by omega⟩))
          then 1 else 0 := by
        simp only [monoCountAux, show r - (j + 1) < 2 * r + 1 by omega, ↓reduceDIte]
      rw [hrm] at hstep_m
      have hn : finNext w.pos ⟨r - (j + 1), by omega⟩ = ⟨r - j, by omega⟩ := by
        apply Fin.ext; show (r - (j + 1) + 1) % (2 * r + 1) = r - j
        rw [hrm, Nat.mod_eq_of_lt (by omega)]
      rw [hn] at hstep_m
      have ⟨hu1', h1'⟩ := huLeg_vert (j + 1) hj
      have ⟨hu2', h2'⟩ := huLeg_vert j (by omega)
      rw [h1', h2'] at hstep_m
      simp only [ascLegMono, hj, ↓reduceDIte]
      have heq_if : (if wedgeColor r k (.layer (uLeg (j + 1)) (j + 1) hu1' hj) =
                        wedgeColor r k (.layer (uLeg j) j hu2' (by omega)) then 1 else 0) =
                    (if wedgeColor r k (.layer (uLeg j) j (huLeg_lt j (by omega)) (by omega)) =
                        wedgeColor r k (.layer (uLeg (j + 1)) (j + 1) (huLeg_lt (j + 1) hj) hj)
                     then 1 else 0) := by
        by_cases h : wedgeColor r k (.layer (uLeg j) j (huLeg_lt j (by omega)) (by omega)) =
                     wedgeColor r k (.layer (uLeg (j + 1)) (j + 1) (huLeg_lt (j + 1) hj) hj)
        · simp only [eq_true h, eq_true h.symm, ↓reduceIte]
        · simp only [eq_false h, eq_false (Ne.symm h), ↓reduceIte]
      omega
  have hasc_sum : ∀ m (hm : m < r),
      monoCountAux (wedgeColor r k) w (r + 1 + m) =
      monoCountAux (wedgeColor r k) w (r + 1) + ascLegMono r k vLeg hvLeg_lt m := by
    intro m
    induction m with
    | zero => intro _; simp [ascLegMono]
    | succ j ih =>
      intro hj
      have hih := ih (by omega)
      have hrm : r + 1 + (j + 1) = (r + 1 + j) + 1 := by omega
      have hstep_w : monoCountAux (wedgeColor r k) w ((r + 1 + j) + 1) =
          monoCountAux (wedgeColor r k) w (r + 1 + j) +
          if wedgeColor r k (w.vert ⟨r + 1 + j, by omega⟩) =
             wedgeColor r k (w.vert (finNext w.pos ⟨r + 1 + j, by omega⟩)) then 1 else 0 := by
        simp only [monoCountAux, show r + 1 + j < 2 * r + 1 by omega, ↓reduceDIte]
      have hn : finNext w.pos ⟨r + 1 + j, by omega⟩ = ⟨r + 1 + (j + 1), by omega⟩ := by
        apply Fin.ext; show (r + 1 + j + 1) % (2 * r + 1) = r + 1 + (j + 1)
        rw [← hrm, Nat.mod_eq_of_lt (by omega)]
      rw [hn] at hstep_w
      have ⟨hv1', h1'⟩ := hvLeg_vert j (by omega)
      have ⟨hv2', h2'⟩ := hvLeg_vert (j + 1) hj
      rw [h1', h2'] at hstep_w
      rw [hrm, hstep_w, hih]
      simp only [ascLegMono, hj, ↓reduceDIte]
      omega
  have htotal : monoCount (wedgeColor r k) w =
      (ascLegMono r k uLeg huLeg_lt (r - 1) +
        if wedgeColor r k (.layer (uLeg (r - 1)) (r - 1) (huLeg_lt (r - 1) (by omega)) (by omega)) =
           wedgeColor r k .apex then 1 else 0) +
      (if wedgeColor r k (.layer (uLeg 0) 0 (huLeg_lt 0 (by omega)) (by omega)) =
          wedgeColor r k (.layer (vLeg 0) 0 (hvLeg_lt 0 (by omega)) (by omega)) then 1 else 0) +
      (ascLegMono r k vLeg hvLeg_lt (r - 1) +
        if wedgeColor r k (.layer (vLeg (r - 1)) (r - 1) (hvLeg_lt (r - 1) (by omega)) (by omega)) =
           wedgeColor r k .apex then 1 else 0) := by
    have h1 := hdesc_sum (r - 1) (by omega)
    have hr1 : r - (r - 1) = 1 := by omega
    rw [hr1] at h1
    have h0step : monoCountAux (wedgeColor r k) w 1 =
        if wedgeColor r k (.layer (uLeg (r - 1)) (r - 1) (huLeg_lt (r - 1) (by omega)) (by omega)) =
           wedgeColor r k .apex then 1 else 0 := by
      simp only [monoCountAux, w.pos, ↓reduceDIte, Nat.zero_add]
      have hn : finNext w.pos ⟨0, w.pos⟩ = ⟨r - (r - 1), by omega⟩ := by
        apply Fin.ext; show (0 + 1) % (2 * r + 1) = r - (r - 1)
        rw [hr1, Nat.mod_eq_of_lt (by omega)]
      rw [hn, hw0]
      have ⟨_, hu_top⟩ := huLeg_vert (r - 1) (by omega)
      rw [hu_top]
      by_cases h : wedgeColor r k (.layer (uLeg (r - 1)) (r - 1) (huLeg_lt (r - 1) (by omega)) (by omega)) =
                   wedgeColor r k .apex
      · simp only [eq_true h, eq_true h.symm, ↓reduceIte]
      · simp only [eq_false h, eq_false (Ne.symm h), ↓reduceIte]
    have he0 : monoCountAux (wedgeColor r k) w (r + 1) =
        monoCountAux (wedgeColor r k) w r +
        if wedgeColor r k (.layer (uLeg 0) 0 (huLeg_lt 0 (by omega)) (by omega)) =
           wedgeColor r k (.layer (vLeg 0) 0 (hvLeg_lt 0 (by omega)) (by omega)) then 1 else 0 := by
      simp only [monoCountAux, show r < 2 * r + 1 by omega, ↓reduceDIte]
      have hn : finNext w.pos ⟨r, by omega⟩ = ⟨r + 1 + 0, by omega⟩ := by
        apply Fin.ext; show (r + 1) % (2 * r + 1) = r + 1 + 0
        exact Nat.mod_eq_of_lt (by omega)
      rw [hn]
      have ⟨_, hu0⟩ := huLeg_vert 0 (by omega)
      have ⟨_, hv0⟩ := hvLeg_vert 0 (by omega)
      have hr0 : (⟨r, by omega⟩ : Fin (2 * r + 1)) = ⟨r - 0, by omega⟩ := by
        apply Fin.ext; show r = r - 0; omega
      rw [hr0, hu0, hv0]
    have h2 := hasc_sum (r - 1) (by omega)
    have h2r : r + 1 + (r - 1) = 2 * r := by omega
    rw [h2r] at h2
    have hlast : monoCount (wedgeColor r k) w =
        monoCountAux (wedgeColor r k) w (2 * r) +
        if wedgeColor r k (.layer (vLeg (r - 1)) (r - 1) (hvLeg_lt (r - 1) (by omega)) (by omega)) =
           wedgeColor r k .apex then 1 else 0 := by
      unfold monoCount
      simp only [monoCountAux, show 2 * r < 2 * r + 1 by omega, ↓reduceDIte]
      have hn : finNext w.pos ⟨2 * r, by omega⟩ = ⟨0, w.pos⟩ := by
        apply Fin.ext; show (2 * r + 1) % (2 * r + 1) = 0; exact Nat.mod_self _
      rw [hn, hw0]
      have ⟨_, hv_top⟩ := hvLeg_vert (r - 1) (by omega)
      have h2r' : (⟨2 * r, by omega⟩ : Fin (2 * r + 1)) = ⟨r + 1 + (r - 1), by omega⟩ := by
        apply Fin.ext; show 2 * r = r + 1 + (r - 1); omega
      rw [h2r', hv_top]
    omega
  apply monoCount_eq_one_of_le_two (wedgeColor r k) w (by omega)
  rw [htotal]
  have hle_u := ascLeg_total_le_one hk hr uLeg huLeg_lt huLeg_adj
  have hle_v := ascLeg_total_le_one hk hr vLeg hvLeg_lt hvLeg_adj
  by_cases hseam : wedgeColor r k (.layer (uLeg 0) 0 (huLeg_lt 0 (by omega)) (by omega)) =
                   wedgeColor r k (.layer (vLeg 0) 0 (hvLeg_lt 0 (by omega)) (by omega))
  · simp only [hseam, ↓reduceIte]
    have he0_adj : cycleAdj k (uLeg 0) (vLeg 0) := by
      have hs := w.step ⟨r, by omega⟩
      have hn : finNext w.pos ⟨r, by omega⟩ = ⟨r + 1 + 0, by omega⟩ := by
        apply Fin.ext; show (r + 1) % (2 * r + 1) = r + 1 + 0
        exact Nat.mod_eq_of_lt (by omega)
      rw [hn] at hs
      have ⟨_, hu0⟩ := huLeg_vert 0 (by omega)
      have ⟨_, hv0⟩ := hvLeg_vert 0 (by omega)
      have hr0 : (⟨r, by omega⟩ : Fin (2 * r + 1)) = ⟨r - 0, by omega⟩ := by
        apply Fin.ext; show r = r - 0; omega
      rw [hr0, hu0, hv0] at hs
      exact hs.1
    have hpair := (mono_level0_iff hk (by omega) (huLeg_lt 0 (by omega)) (hvLeg_lt 0 (by omega)) he0_adj).mp hseam
    rcases hpair with ⟨hu0_zero, _⟩ | ⟨_, hv0_zero⟩
    · have hzu := ascLeg_from_zero_eq_zero hk hr uLeg huLeg_lt huLeg_adj hu0_zero
      omega
    · have hzv := ascLeg_from_zero_eq_zero hk hr vLeg hvLeg_lt hvLeg_adj hv0_zero
      omega
  · simp only [hseam, ↓reduceIte]
    omega

/-! ## Section 8: Master Theorem & Boundary Corollaries -/

/-- Theorem 2 (Universal Wedge 2-Coloring): Every shortest odd cycle of M_r(C_{2k+1})
    (length min(2k+1, 2r+1)) has exactly one monochromatic edge under wedgeColor. -/
theorem shortest_odd_cycle_mono_eq_one {r k : Nat} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (c : OddCycle (Adj r k) (oddGirthFormula r k)) :
    monoCount (wedgeColor r k) c.toClosedWalk = 1 := by
  by_cases hap : ∃ t : Fin (oddGirthFormula r k), c.vert t = .apex
  · have hge := apex_odd_walk_ge c.toClosedWalk c.odd hap
    have hle : oddGirthFormula r k ≤ 2 * r + 1 := Nat.min_le_right _ _
    have hlen : oddGirthFormula r k = 2 * r + 1 := Nat.le_antisymm hle hge
    revert c hap
    rw [hlen]
    intro c hap
    exact apex_shortest_mono_eq_one hk hr c.toClosedWalk hap
  · have hno : ∀ t : Fin (oddGirthFormula r k), c.vert t ≠ .apex := fun t ht => hap ⟨t, ht⟩
    have hge := nonapex_odd_walk_ge hk c.toClosedWalk c.odd hno
    have hle : oddGirthFormula r k ≤ 2 * k + 1 := Nat.min_le_left _ _
    have hlen : oddGirthFormula r k = 2 * k + 1 := Nat.le_antisymm hle hge
    revert c hno
    rw [hlen]
    intro c _ hno
    exact nonapex_shortest_mono_eq_one hk c.toClosedWalk hno

/-- Master Theorem (Complete Affirmative Settlement of Almási–Simonyi Question 4):
    For ALL r ≥ 1 and k ≥ 1, the explicit orientation `wedgeOrient r k` of M_r(C_{2k+1})
    is a valid orientation in which EVERY shortest odd cycle is alternating. -/
theorem almasi_simonyi_q4_all_r_k (r k : Nat) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    IsOrientation (Adj r k) (wedgeOrient r k) ∧
    (∀ c : OddCycle (Adj r k) (oddGirthFormula r k),
      IsAlternatingCycle (wedgeOrient r k) c) := by
  refine ⟨wedgeOrient_isOrientation hk, ?_⟩
  intro c
  exact alternating_of_unique_mono
    (fun _ _ h => adj_symm h)
    (wedgeColor r k)
    (vertexRank r k)
    (fun _ _ h => vertexRank_injective h)
    c
    (shortest_odd_cycle_mono_eq_one hr hk c)

/-- Explicit Boundary Corollary 1: M_1(C_3) ≅ K_4 (r = 1, k = 1, odd girth 3). -/
theorem boundary_k1_r1_K4 :
    oddGirthFormula 1 1 = 3 ∧
    IsOrientation (Adj 1 1) (wedgeOrient 1 1) ∧
    (∀ c : OddCycle (Adj 1 1) 3, IsAlternatingCycle (wedgeOrient 1 1) c) := by
  have ⟨hor, halt⟩ := almasi_simonyi_q4_all_r_k 1 1 (by omega) (by omega)
  exact ⟨rfl, hor, halt⟩

/-- Explicit Boundary Corollary 2: Wedge tip (k, k) at r = k + 1 has odd girth 2k+1,
    zero monochromatic apex edges, and every shortest odd cycle is alternating. -/
theorem boundary_wedge_tip_r_eq_k_plus_1 (k : Nat) (hk : 1 ≤ k) :
    oddGirthFormula (k + 1) k = 2 * k + 1 ∧
    (∀ (v : Nat) (hv : v < 2 * k + 1),
      wedgeColor (k + 1) k (.layer v k hv (by omega)) ≠ wedgeColor (k + 1) k .apex) ∧
    (∀ c : OddCycle (Adj (k + 1) k) (2 * k + 1),
      IsAlternatingCycle (wedgeOrient (k + 1) k) c) := by
  have hog : oddGirthFormula (k + 1) k = 2 * k + 1 := by
    unfold oddGirthFormula
    exact Nat.min_eq_left (by omega)
  have ⟨_, halt⟩ := almasi_simonyi_q4_all_r_k (k + 1) k (by omega) hk
  refine ⟨hog, ?_, ?_⟩
  · intro v hv
    exact no_mono_apex_of_ge (Nat.le_refl (k + 1)) hv
  · intro c
    revert c
    rw [← hog]
    exact halt

end MycielskianAlternating
