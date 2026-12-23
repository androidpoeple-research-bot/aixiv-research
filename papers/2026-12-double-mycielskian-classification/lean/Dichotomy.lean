import Statement

/-!
# Universal Non-Critical Dichotomy for Generalized Mycielskians (Theorem 1)
and Pull-Back / Lifting Lemmas (Tomar Lemma 2.2, Theorem 2 & Theorem 3 Lifting)

Pure `Init`-only Lean 4.37.1 proof (zero Mathlib, zero `sorry`, zero `native_decide`).
-/

namespace IteratedMycielskian

/-- Helper: `countUpTo n p` depends only on `p` for indices `< n`. -/
theorem countUpTo_congr (n : Nat) (p q : Nat → Bool)
    (h : ∀ i, i < n → p i = q i) : countUpTo n p = countUpTo n q := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold countUpTo
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-- Helper: if `p i = true` for a unique `j < n`, then `countUpTo n p = 1`. -/
theorem countUpTo_eq_one_of_unique (n j : Nat) (p : Nat → Bool)
    (hj : j < n) (hpj : p j = true)
    (huniq : ∀ i, i < n → p i = true → i = j) : countUpTo n p = 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold countUpTo
    by_cases hjk : j = k
    · subst hjk
      have hzero : countUpTo j p = 0 := by
        have hz : ∀ m, (∀ i, i < m → p i = false) → countUpTo m p = 0 := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m' ihm =>
            unfold countUpTo
            rw [ihm (fun i hi => hm i (Nat.lt_succ_of_lt hi)), hm m' (Nat.lt_succ_self m')]
            rfl
        apply hz j
        intro i hi
        cases hpi : p i
        · rfl
        · have := huniq i (Nat.lt_succ_of_lt hi) hpi; omega
      rw [hzero, hpj]; rfl
    · have hjlt : j < k := by omega
      have hpk : p k = false := by
        cases h : p k
        · rfl
        · have := huniq k (Nat.lt_succ_self k) h; omega
      rw [ih hjlt (fun i hi hpi => huniq i (Nat.lt_succ_of_lt hi) hpi), hpk]
      rfl

/-- Helper: if `countUpTo n p = 0`, then `p i = false` for all `i < n`. -/
theorem countUpTo_eq_zero_iff (n : Nat) (p : Nat → Bool) :
    countUpTo n p = 0 ↔ ∀ i, i < n → p i = false := by
  induction n with
  | zero => simp [countUpTo]
  | succ k ih =>
    unfold countUpTo
    constructor
    · intro h i hi
      by_cases hik : i = k
      · subst hik
        cases hpk : p i
        · rfl
        · simp [hpk] at h
      · have hlt : i < k := by omega
        have hk0 : countUpTo k p = 0 := by
          cases hpk : p k <;> rw [hpk] at h <;> omega
        exact (ih.mp hk0) i hlt
    · intro hall
      have hk0 : countUpTo k p = 0 := ih.mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))
      rw [hk0, hall k (Nat.lt_succ_self k)]
      rfl

/-- Helper: if `countUpTo n p = 1`, there is a unique `j < n` with `p j = true`. -/
theorem exists_unique_of_countUpTo_eq_one (n : Nat) (p : Nat → Bool)
    (h1 : countUpTo n p = 1) :
    ∃ j, j < n ∧ p j = true ∧ ∀ i, i < n → p i = true → i = j := by
  induction n with
  | zero => simp [countUpTo] at h1
  | succ k ih =>
    unfold countUpTo at h1
    cases hpk : p k
    · rw [hpk] at h1
      simp at h1
      rcases ih h1 with ⟨j, hj, hpj, huniq⟩
      refine ⟨j, Nat.lt_succ_of_lt hj, hpj, ?_⟩
      intro i hi hpi
      by_cases hik : i = k
      · subst hik; rw [hpk] at hpi; exact absurd hpi Bool.false_ne_true
      · exact huniq i (by omega) hpi
    · rw [hpk] at h1
      simp only [↓reduceIte] at h1
      have hk0 : countUpTo k p = 0 := by omega
      have hfalse := (countUpTo_eq_zero_iff k p).mp hk0
      refine ⟨k, Nat.lt_succ_self k, hpk, ?_⟩
      intro i hi hpi
      by_cases hik : i = k
      · exact hik
      · have := hfalse i (by omega)
        rw [this] at hpi
        exact absurd hpi Bool.false_ne_true

/-- Push a closed walk forward along a graph homomorphism. -/
def Hom.mapWalk {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : Hom G H) {L : Nat} {hL : 0 < L} (w : ClosedWalk G L hL) : ClosedWalk H L hL where
  vert i := φ.toFun (w.vert i)
  step i := φ.map_adj (w.step i)

/-- Pull back an orientation along a graph homomorphism (Tomar Lemma 2.2 mechanism). -/
def Hom.pullbackOrientation {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : Hom G H) (D : Orientation H) : Orientation G where
  dir u v := D.dir (φ.toFun u) (φ.toFun v)
  antisymm h := D.antisymm (φ.map_adj h)

/-- Pull-back lemma for goodness (Tomar, hexagon:2612.05181v1, Lemma 2.2):
    if `φ : G → H` is a homomorphism and `H` is good at length `g`, then `G` is good at length `g`. -/
theorem pullback_good {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : Hom G H) {g : Nat} {hg : 0 < g}
    (hH : IsGoodAt H g hg) : IsGoodAt G g hg := by
  rcases hH with ⟨D, hD⟩
  refine ⟨φ.pullbackOrientation D, ?_⟩
  intro w
  exact hD (φ.mapWalk w)

/-- Pull-back lemma for 1-monochromatic 2-colorability. -/
theorem pullback_one_mono {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : Hom G H) {g : Nat} {hg : 0 < g}
    (hH : IsOneMonoAt H g hg) : IsOneMonoAt G g hg := by
  rcases hH with ⟨chi, hchi⟩
  refine ⟨fun v => chi (φ.toFun v), ?_⟩
  intro w
  exact hchi (φ.mapWalk w)

/-- Every 1-monochromatic 2-coloring induces a good orientation (given any antisymmetric
    tie-breaker on monochromatic edges, e.g. `<` on `Fin n`). -/
theorem one_mono_implies_good {V : Type} {G : SimpleGraph V} {g : Nat} (hg : 3 ≤ g)
    (tie : V → V → Bool) (htie : ∀ {u v}, G.adj u v → tie u v = !tie v u)
    (hmono : IsOneMonoAt G g (by omega)) : IsGoodAt G g (by omega) := by
  have hg0 : 0 < g := by omega
  rcases hmono with ⟨chi, hchi⟩
  let D : Orientation G := {
    dir := fun u v => if chi u != chi v then !chi u else tie u v
    antisymm := by
      intro u v hadj
      cases hcu : chi u <;> cases hcv : chi v <;> simp [htie hadj]
  }
  refine ⟨D, ?_⟩
  intro w
  have hw1 : monoCount chi w = 1 := hchi w
  rcases exists_unique_of_countUpTo_eq_one g _ hw1 with ⟨j, hj, hmj, huniq⟩
  -- `j` is the unique index where `chi (w.vert j) == chi (w.vert (next j))`
  let jFin : Fin g := ⟨j, hj⟩
  let j1 := nextIdx hg0 jFin
  let j2 := nextIdx hg0 j1
  have hcj : chi (w.vert jFin) = chi (w.vert j1) := by
    simp [hj] at hmj
    exact hmj
  -- Previous index of `j`: `(j + g - 1) % g`
  let jm : Fin g := ⟨(j + g - 1) % g, Nat.mod_lt _ hg0⟩
  have hnext_jm : nextIdx hg0 jm = jFin := by
    apply Fin.ext
    simp only [nextIdx, jm, jFin]
    by_cases hz : j = 0
    · subst hz
      have h1 : (0 + g - 1) % g = g - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show g - 1 + 1 = g by omega, Nat.mod_self]
    · have h1 : j + g - 1 = g + (j - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j - 1 < g),
          show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]
  have hjm_ne_j : jm.val ≠ j := by
    intro heq
    have : nextIdx hg0 jm = nextIdx hg0 jFin := by congr 1; exact Fin.ext heq
    rw [hnext_jm] at this
    have hv := congrArg Fin.val this
    simp [nextIdx, jFin] at hv
    by_cases hlt : j + 1 < g
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : j + 1 = g := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hj1_ne_j : j1.val ≠ j := by
    simp [j1, nextIdx, jFin]
    by_cases hlt : j + 1 < g
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have : j + 1 = g := by omega
      rw [this, Nat.mod_self]; omega
  -- For any `i ≠ j`, edge `(i, next i)` is bichromatic
  have hbichrom : ∀ (k : Fin g), k.val ≠ j → chi (w.vert k) ≠ chi (w.vert (nextIdx hg0 k)) := by
    intro k hk heq
    have htrue : (if h : k.val < g then
        (chi (w.vert ⟨k.val, h⟩) == chi (w.vert (nextIdx hg0 ⟨k.val, h⟩))) else false) = true := by
      simp [k.isLt, heq]
    exact hk (huniq k.val k.isLt htrue)
  -- Check direction on bichromatic edge `k`
  have hdir_bi : ∀ (k : Fin g), k.val ≠ j →
      D.dir (w.vert k) (w.vert (nextIdx hg0 k)) = !chi (w.vert k) := by
    intro k hk
    have hne := hbichrom k hk
    simp only [D]
    have hbn : (chi (w.vert k) != chi (w.vert (nextIdx hg0 k))) = true := by
      cases h1 : chi (w.vert k) <;> cases h2 : chi (w.vert (nextIdx hg0 k)) <;> simp_all
    simp [hbn]
  -- At any `k` with `k ≠ jm` and `k ≠ j`, vertex `next k` is NOT transitive
  have hnot_trans : ∀ (k : Fin g), k.val ≠ jm.val → k.val ≠ j →
      (D.dir (w.vert k) (w.vert (nextIdx hg0 k)) ==
       D.dir (w.vert (nextIdx hg0 k)) (w.vert (nextIdx hg0 (nextIdx hg0 k)))) = false := by
    intro k hkm hkj
    have hk1_ne_j : (nextIdx hg0 k).val ≠ j := by
      intro heq
      apply hkm
      have hnk : nextIdx hg0 k = jFin := Fin.ext heq
      rw [← hnext_jm] at hnk
      -- nextIdx is injective
      have hv := congrArg Fin.val hnk
      simp [nextIdx] at hv
      have hklt := k.isLt
      have hmlt := jm.isLt
      by_cases c1 : k.val + 1 < g <;> by_cases c2 : jm.val + 1 < g
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
      · have h2 : jm.val + 1 = g := by omega
        rw [Nat.mod_eq_of_lt c1, h2, Nat.mod_self] at hv; omega
      · have h1 : k.val + 1 = g := by omega
        rw [h1, Nat.mod_self, Nat.mod_eq_of_lt c2] at hv; omega
      · omega
    rw [hdir_bi k hkj, hdir_bi (nextIdx hg0 k) hk1_ne_j]
    have hne := hbichrom k hkj
    cases h1 : chi (w.vert k) <;> cases h2 : chi (w.vert (nextIdx hg0 k)) <;> simp_all
  -- At `jm` and `j`, check the two directions
  have hdir_jm : D.dir (w.vert jm) (w.vert jFin) = chi (w.vert jFin) := by
    have h1 := hdir_bi jm hjm_ne_j
    rw [hnext_jm] at h1
    have hne := hbichrom jm hjm_ne_j
    rw [hnext_jm] at hne
    rw [h1]
    cases h2 : chi (w.vert jm) <;> cases h3 : chi (w.vert jFin) <;> simp_all
  have hdir_j1 : D.dir (w.vert j1) (w.vert j2) = !chi (w.vert jFin) := by
    have h1 := hdir_bi j1 hj1_ne_j
    rw [h1, hcj]
  -- Let `b = D.dir (w.vert jFin) (w.vert j1)`. Either `b = chi (w.vert jFin)` (unique trans at `jm`)
  -- or `b = !chi (w.vert jFin)` (unique trans at `j`).
  unfold IsAlternating transCount
  by_cases hb : D.dir (w.vert jFin) (w.vert j1) = chi (w.vert jFin)
  · apply countUpTo_eq_one_of_unique g jm.val _ jm.isLt
    · simp only [jm.isLt, ↓reduceDIte]
      change (D.dir (w.vert jm) (w.vert (nextIdx hg0 jm)) ==
              D.dir (w.vert (nextIdx hg0 jm)) (w.vert (nextIdx hg0 (nextIdx hg0 jm)))) = true
      rw [hnext_jm, hdir_jm]
      change (chi (w.vert jFin) == D.dir (w.vert jFin) (w.vert j1)) = true
      rw [hb]; simp
    · intro i hi hti
      simp only [hi, ↓reduceDIte] at hti
      let iFin : Fin g := ⟨i, hi⟩
      by_cases him : i = jm.val
      · exact him
      · exfalso
        by_cases hij : i = j
        · have heq : iFin = jFin := Fin.ext hij
          change (D.dir (w.vert iFin) (w.vert (nextIdx hg0 iFin)) ==
                  D.dir (w.vert (nextIdx hg0 iFin)) (w.vert (nextIdx hg0 (nextIdx hg0 iFin)))) = true at hti
          rw [heq] at hti
          change (D.dir (w.vert jFin) (w.vert j1) == D.dir (w.vert j1) (w.vert j2)) = true at hti
          rw [hb, hdir_j1] at hti
          cases h : chi (w.vert jFin) <;> simp [h] at hti
        · have hnt := hnot_trans iFin him hij
          rw [hnt] at hti
          exact Bool.false_ne_true hti
  · have hb' : D.dir (w.vert jFin) (w.vert j1) = !chi (w.vert jFin) := by
      cases h1 : D.dir (w.vert jFin) (w.vert j1) <;> cases h2 : chi (w.vert jFin) <;> simp_all
    apply countUpTo_eq_one_of_unique g j _ hj
    · simp only [hj, ↓reduceDIte]
      change (D.dir (w.vert jFin) (w.vert j1) == D.dir (w.vert j1) (w.vert j2)) = true
      rw [hb', hdir_j1]; simp
    · intro i hi hti
      simp only [hi, ↓reduceDIte] at hti
      let iFin : Fin g := ⟨i, hi⟩
      by_cases hij : i = j
      · exact hij
      · exfalso
        by_cases him : i = jm.val
        · have heq : iFin = jm := Fin.ext him
          change (D.dir (w.vert iFin) (w.vert (nextIdx hg0 iFin)) ==
                  D.dir (w.vert (nextIdx hg0 iFin)) (w.vert (nextIdx hg0 (nextIdx hg0 iFin)))) = true at hti
          rw [heq, hnext_jm, hdir_jm] at hti
          change (chi (w.vert jFin) == D.dir (w.vert jFin) (w.vert j1)) = true at hti
          rw [hb'] at hti
          cases h : chi (w.vert jFin) <;> simp [h] at hti
        · have hnt := hnot_trans iFin him hij
          rw [hnt] at hti
          exact Bool.false_ne_true hti

/-! ### Level Geometry of `M_r(G)` -/

/-- Level of a vertex in `M_r(G)`: `i` for `(v, i)` and `r` for apex `ω`. -/
def mycLevel {V : Type} {r : Nat} : MycVert V r → Nat
  | some (_, i) => i.val
  | none => r

/-- Level-parity 2-coloring of `M_r(G)`: `χ(v, i) = i mod 2`, `χ(ω) = r mod 2`. -/
def levelParityChi {V : Type} (r : Nat) (x : MycVert V r) : Bool :=
  mycLevel x % 2 == 1

/-- Every edge of `M_r(G)` either changes `mycLevel` by `±1` or connects two level-0 vertices. -/
theorem mycAdj_level_step {V : Type} {G : SimpleGraph V} {r : Nat}
    {x y : MycVert V r} (h : (GenMycielskian G r).adj x y) :
    (mycLevel x = 0 ∧ mycLevel y = 0) ∨
    mycLevel x + 1 = mycLevel y ∨
    mycLevel y + 1 = mycLevel x := by
  cases x with
  | none =>
    cases y with
    | none => exact False.elim h
    | some vj => exact Or.inr (Or.inr h)
  | some ui =>
    cases y with
    | none => exact Or.inr (Or.inl h)
    | some vj => exact h.2

/-- Under `levelParityChi`, an edge of `M_r(G)` is monochromatic iff both endpoints are at level 0. -/
theorem levelParityChi_eq_iff {V : Type} {G : SimpleGraph V} {r : Nat}
    {x y : MycVert V r} (h : (GenMycielskian G r).adj x y) :
    (levelParityChi r x == levelParityChi r y) = true ↔ (mycLevel x = 0 ∧ mycLevel y = 0) := by
  unfold levelParityChi
  rcases mycAdj_level_step h with ⟨h0, h1⟩ | h1 | h1
  · simp [h0, h1]
  · constructor
    · intro heq
      have hmod : mycLevel y % 2 = (mycLevel x + 1) % 2 := by rw [h1]
      have hmx := Nat.mod_lt (mycLevel x) (by omega : 0 < 2)
      by_cases hx : mycLevel x % 2 = 0
      · have hy : mycLevel y % 2 = 1 := by omega
        simp [hx, hy] at heq
      · have hx1 : mycLevel x % 2 = 1 := by omega
        have hy : mycLevel y % 2 = 0 := by omega
        simp [hx1, hy] at heq
    · intro ⟨h0, h2⟩; omega
  · constructor
    · intro heq
      have hmod : mycLevel x % 2 = (mycLevel y + 1) % 2 := by rw [h1]
      have hmy := Nat.mod_lt (mycLevel y) (by omega : 0 < 2)
      by_cases hy : mycLevel y % 2 = 0
      · have hx : mycLevel x % 2 = 1 := by omega
        simp [hx, hy] at heq
      · have hy1 : mycLevel y % 2 = 1 := by omega
        have hx : mycLevel x % 2 = 0 := by omega
        simp [hx, hy1] at heq
    · intro ⟨h0, h2⟩; omega

/-- Advance an index in `Fin L` by `d` steps cyclically. -/
def shiftIdx {L : Nat} (hL : 0 < L) (i : Fin L) (d : Nat) : Fin L :=
  ⟨(i.val + d) % L, Nat.mod_lt _ hL⟩

theorem shiftIdx_zero {L : Nat} (hL : 0 < L) (i : Fin L) : shiftIdx hL i 0 = i := by
  apply Fin.ext; simp [shiftIdx, Nat.mod_eq_of_lt i.isLt]

theorem shiftIdx_succ {L : Nat} (hL : 0 < L) (i : Fin L) (d : Nat) :
    shiftIdx hL i (d + 1) = nextIdx hL (shiftIdx hL i d) := by
  apply Fin.ext
  simp [shiftIdx, nextIdx, Nat.add_assoc]

theorem shiftIdx_len {L : Nat} (hL : 0 < L) (i : Fin L) : shiftIdx hL i L = i := by
  apply Fin.ext
  simp [shiftIdx, Nat.mod_eq_of_lt i.isLt]

/-- Along `d` steps of a walk in `M_r(G)`, `mycLevel` changes by at most `d`. -/
theorem mycLevel_diff_le {V : Type} {G : SimpleGraph V} {r L : Nat} {hL : 0 < L}
    (w : ClosedWalk (GenMycielskian G r) L hL) (i : Fin L) (d : Nat) :
    mycLevel (w.vert i) ≤ mycLevel (w.vert (shiftIdx hL i d)) + d ∧
    mycLevel (w.vert (shiftIdx hL i d)) ≤ mycLevel (w.vert i) + d := by
  induction d with
  | zero => rw [shiftIdx_zero]; omega
  | succ k ih =>
    rw [shiftIdx_succ]
    have hstep := mycAdj_level_step (w.step (shiftIdx hL i k))
    omega

/-- Strict descent rigidity: if `mycLevel` drops by exactly `d` in `d` steps from `i`,
    then every intermediate step strictly decreases `mycLevel` by `1` (so no level-0 edge occurs). -/
theorem mycLevel_strict_drop {V : Type} {G : SimpleGraph V} {r L : Nat} {hL : 0 < L}
    (w : ClosedWalk (GenMycielskian G r) L hL) (i : Fin L) (d : Nat)
    (hdrop : mycLevel (w.vert i) = mycLevel (w.vert (shiftIdx hL i d)) + d) :
    ∀ t, t < d →
      mycLevel (w.vert (shiftIdx hL i t)) = mycLevel (w.vert (shiftIdx hL i (t + 1))) + 1 := by
  induction d with
  | zero => intro t ht; omega
  | succ k ih =>
    intro t ht
    have hprev := mycLevel_diff_le w i k
    have hlast := mycAdj_level_step (w.step (shiftIdx hL i k))
    rw [shiftIdx_succ] at hdrop
    have hdropk : mycLevel (w.vert i) = mycLevel (w.vert (shiftIdx hL i k)) + k := by omega
    have hstepk : mycLevel (w.vert (shiftIdx hL i k)) =
        mycLevel (w.vert (nextIdx hL (shiftIdx hL i k))) + 1 := by omega
    by_cases htk : t < k
    · exact ih hdropk t htk
    · have hteq : t = k := by omega
      subst hteq
      rw [shiftIdx_succ]
      exact hstepk

/-- Strict ascent rigidity: if `mycLevel` rises by exactly `d` in `d` steps from `i`,
    then every intermediate step strictly increases `mycLevel` by `1`. -/
theorem mycLevel_strict_rise {V : Type} {G : SimpleGraph V} {r L : Nat} {hL : 0 < L}
    (w : ClosedWalk (GenMycielskian G r) L hL) (i : Fin L) (d : Nat)
    (hrise : mycLevel (w.vert (shiftIdx hL i d)) = mycLevel (w.vert i) + d) :
    ∀ t, t < d →
      mycLevel (w.vert (shiftIdx hL i (t + 1))) = mycLevel (w.vert (shiftIdx hL i t)) + 1 := by
  induction d with
  | zero => intro t ht; omega
  | succ k ih =>
    intro t ht
    have hprev := mycLevel_diff_le w i k
    have hlast := mycAdj_level_step (w.step (shiftIdx hL i k))
    rw [shiftIdx_succ] at hrise
    have hrisek : mycLevel (w.vert (shiftIdx hL i k)) = mycLevel (w.vert i) + k := by omega
    have hstepk : mycLevel (w.vert (nextIdx hL (shiftIdx hL i k))) =
        mycLevel (w.vert (shiftIdx hL i k)) + 1 := by omega
    by_cases htk : t < k
    · exact ih hrisek t htk
    · have hteq : t = k := by omega
      subst hteq
      rw [shiftIdx_succ]
      exact hstepk

/-- If a closed walk of length `L` in `M_r(G)` has no level-0 edge, then `L` is even. -/
theorem walk_no_level0_even {V : Type} {G : SimpleGraph V} {r L : Nat} {hL : 0 < L}
    (w : ClosedWalk (GenMycielskian G r) L hL)
    (hno0 : ∀ i : Fin L, ¬ (mycLevel (w.vert i) = 0 ∧ mycLevel (w.vert (nextIdx hL i)) = 0)) :
    L % 2 = 0 := by
  have hpar : ∀ d, mycLevel (w.vert (shiftIdx hL ⟨0, hL⟩ d)) % 2 =
      (mycLevel (w.vert ⟨0, hL⟩) + d) % 2 := by
    intro d
    induction d with
    | zero => rw [shiftIdx_zero]; simp
    | succ k ih =>
      rw [shiftIdx_succ]
      have hstep := mycAdj_level_step (w.step (shiftIdx hL ⟨0, hL⟩ k))
      have hne := hno0 (shiftIdx hL ⟨0, hL⟩ k)
      rcases hstep with h0 | h1 | h1
      · exact False.elim (hne h0)
      · omega
      · omega
  have hLpar := hpar L
  rw [shiftIdx_len] at hLpar
  omega

/-- Every odd closed walk in `M_r(G)` contains at least one level-0 edge. -/
theorem odd_walk_has_level0 {V : Type} {G : SimpleGraph V} {r L : Nat} {hL : 0 < L}
    (hodd : L % 2 = 1) (w : ClosedWalk (GenMycielskian G r) L hL) :
    ∃ q : Fin L, mycLevel (w.vert q) = 0 ∧ mycLevel (w.vert (nextIdx hL q)) = 0 := by
  apply Classical.byContradiction
  intro h
  have hno0 : ∀ i : Fin L, ¬ (mycLevel (w.vert i) = 0 ∧ mycLevel (w.vert (nextIdx hL i)) = 0) := by
    intro i hi; exact h ⟨i, hi⟩
  have heven := walk_no_level0_even w hno0
  omega

/-- Any closed walk in `M_r(G)` that visits the apex `ω` and contains a level-0 edge
    has length `L ≥ 2 * r + 1`. -/
theorem walk_apex_level0_len {V : Type} {G : SimpleGraph V} {r L : Nat} {hL : 0 < L}
    (w : ClosedWalk (GenMycielskian G r) L hL)
    (p q : Fin L) (hp : w.vert p = none)
    (hq0 : mycLevel (w.vert q) = 0) (hq1 : mycLevel (w.vert (nextIdx hL q)) = 0) :
    2 * r + 1 ≤ L := by
  let d1 := (q.val + L - p.val) % L
  have hd1_lt : d1 < L := Nat.mod_lt _ hL
  have hshift1 : shiftIdx hL p d1 = q := by
    apply Fin.ext
    calc (p.val + (q.val + L - p.val) % L) % L
        = (p.val + (q.val + L - p.val)) % L := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (q.val + L) % L := by congr 1; omega
      _ = q.val % L := Nat.add_mod_right _ _
      _ = q.val := Nat.mod_eq_of_lt q.isLt
  have hr1 : r ≤ d1 := by
    have hle := (mycLevel_diff_le w p d1).1
    rw [hp, hshift1, hq0] at hle
    simpa [mycLevel] using hle
  let d2 := L - 1 - d1
  have hshift2 : shiftIdx hL (nextIdx hL q) d2 = p := by
    apply Fin.ext
    have hqeq : q.val = (p.val + d1) % L := by
      have := congrArg Fin.val hshift1; simpa [shiftIdx] using this.symm
    simp [shiftIdx, nextIdx]
    rw [hqeq]
    have h2 : ((p.val + d1) % L + 1 + d2) % L = (p.val + (d1 + 1 + d2)) % L := by
      rw [Nat.add_assoc ((p.val + d1) % L), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [h2]
    have h3 : d1 + 1 + d2 = L := by omega
    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
  have hr2 : r ≤ d2 := by
    have hle := (mycLevel_diff_le w (nextIdx hL q) d2).2
    rw [hshift2, hp, hq1] at hle
    simpa [mycLevel] using hle
  omega

/-- **Theorem 1(1) (Strict Sub-Girth Regime)**:
    If `G` has no closed walk of length `2*r + 1` (in particular whenever `2*r + 1 < g_odd(G)`,
    including all bipartite `G`), then `M_r(G)` is 1-mono-2-colorable at length `2*r + 1`
    via the level-parity coloring `levelParityChi r`. -/
theorem sub_girth_level_parity_one_mono {V : Type} (G : SimpleGraph V) (r : Nat)
    (hno : ClosedWalk G (2 * r + 1) (by omega) → False) :
    IsOneMonoAt (GenMycielskian G r) (2 * r + 1) (by omega) := by
  have hL : 0 < 2 * r + 1 := by omega
  refine ⟨levelParityChi r, ?_⟩
  intro w
  -- Step 1: `w` must visit the apex `ω`, else projecting `some (v, _) ↦ v` gives a walk in `G`.
  have hapex : ∃ p : Fin (2 * r + 1), w.vert p = none := by
    apply Classical.byContradiction
    intro hno_apex
    have hsome : ∀ i : Fin (2 * r + 1), ∃ vi, w.vert i = some vi := by
      intro i
      cases hv : w.vert i with
      | none => exact False.elim (hno_apex ⟨i, hv⟩)
      | some vi => exact ⟨vi, rfl⟩
    let projV : Fin (2 * r + 1) → V := fun i =>
      match w.vert i with
      | some (v, _) => v
      | none => (hsome i).choose.1
    have hprojStep : ∀ i : Fin (2 * r + 1), G.adj (projV i) (projV (nextIdx hL i)) := by
      intro i
      have hst := w.step i
      rcases hsome i with ⟨⟨u, ui⟩, hu⟩
      rcases hsome (nextIdx hL i) with ⟨⟨v, vi⟩, hv⟩
      simp only [projV, hu, hv]
      rw [hu, hv] at hst
      exact hst.1
    exact hno ⟨projV, hprojStep⟩
  rcases hapex with ⟨p, hp⟩
  -- Step 2: `w` has at least one level-0 edge `q`.
  rcases odd_walk_has_level0 (by omega : (2 * r + 1) % 2 = 1) w with ⟨q, hq0, hq1⟩
  -- Step 3: Rigidity forces `q` to be the UNIQUE level-0 edge on `w`.
  let L := 2 * r + 1
  let d1 := (q.val + L - p.val) % L
  have hd1_lt : d1 < L := Nat.mod_lt _ hL
  have hshift1 : shiftIdx hL p d1 = q := by
    apply Fin.ext
    calc (p.val + (q.val + L - p.val) % L) % L
        = (p.val + (q.val + L - p.val)) % L := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (q.val + L) % L := by congr 1; omega
      _ = q.val % L := Nat.add_mod_right _ _
      _ = q.val := Nat.mod_eq_of_lt q.isLt
  have hr1 : r ≤ d1 := by
    have hle := (mycLevel_diff_le w p d1).1
    rw [hp, hshift1, hq0] at hle
    simpa [mycLevel] using hle
  let d2 := L - 1 - d1
  have hshift2 : shiftIdx hL (nextIdx hL q) d2 = p := by
    apply Fin.ext
    have hqeq : q.val = (p.val + d1) % L := by
      have := congrArg Fin.val hshift1; simpa [shiftIdx] using this.symm
    simp [shiftIdx, nextIdx]
    rw [hqeq]
    have h2 : ((p.val + d1) % L + 1 + d2) % L = (p.val + (d1 + 1 + d2)) % L := by
      rw [Nat.add_assoc ((p.val + d1) % L), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [h2]
    have h3 : d1 + 1 + d2 = L := by omega
    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
  have hr2 : r ≤ d2 := by
    have hle := (mycLevel_diff_le w (nextIdx hL q) d2).2
    rw [hshift2, hp, hq1] at hle
    simpa [mycLevel] using hle
  have hd1_eq : d1 = r := by omega
  have hd2_eq : d2 = r := by omega
  have hdrop_eq : mycLevel (w.vert p) = mycLevel (w.vert (shiftIdx hL p d1)) + d1 := by
    rw [hp, hshift1, hq0, hd1_eq]; simp [mycLevel]
  have hrise_eq : mycLevel (w.vert (shiftIdx hL (nextIdx hL q) d2)) =
      mycLevel (w.vert (nextIdx hL q)) + d2 := by
    rw [hshift2, hp, hq1, hd2_eq]; simp [mycLevel]
  have hdrop := mycLevel_strict_drop w p d1 hdrop_eq
  have hrise := mycLevel_strict_rise w (nextIdx hL q) d2 hrise_eq
  -- Now prove `monoCount (levelParityChi r) w = 1` with unique witness `q.val`.
  unfold IsOneMono monoCount
  apply countUpTo_eq_one_of_unique L q.val _ q.isLt
  · simp only [q.isLt, ↓reduceDIte]
    exact (levelParityChi_eq_iff (w.step q)).mpr ⟨hq0, hq1⟩
  · intro i hi hmi
    have hi' : i < 2 * r + 1 := hi
    simp only [hi', ↓reduceDIte] at hmi
    let iFin : Fin L := ⟨i, hi⟩
    have hi0 := (levelParityChi_eq_iff (w.step iFin)).mp hmi
    -- Express `iFin = shiftIdx hL p t` for `t = (i + L - p.val) % L < L`
    let t := (i + L - p.val) % L
    have ht_lt : t < L := Nat.mod_lt _ hL
    have hshift_t : shiftIdx hL p t = iFin := by
      apply Fin.ext
      calc (p.val + (i + L - p.val) % L) % L
          = (p.val + (i + L - p.val)) % L := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (i + L) % L := by congr 1; omega
        _ = i % L := Nat.add_mod_right _ _
        _ = i := Nat.mod_eq_of_lt hi
    by_cases hlt : t < d1
    · have hst := hdrop t hlt
      rw [shiftIdx_succ, hshift_t] at hst
      omega
    · by_cases heq : t = d1
      · have hqi : q = iFin := by rw [← hshift1, ← heq, hshift_t]
        exact (congrArg Fin.val hqi).symm
      · -- `d1 < t < L`, so `t' = t - d1 - 1 < d2`
        let t' := t - d1 - 1
        have ht'_lt : t' < d2 := by omega
        have hshift_t' : shiftIdx hL (nextIdx hL q) t' = iFin := by
          apply Fin.ext
          have hqeq : q.val = (p.val + d1) % L := by
            have := congrArg Fin.val hshift1; simpa [shiftIdx] using this.symm
          have hieq : i = (p.val + t) % L := by
            have := congrArg Fin.val hshift_t; simpa [shiftIdx, iFin] using this.symm
          simp [shiftIdx, nextIdx, iFin]
          rw [hqeq]
          have h2 : ((p.val + d1) % L + 1 + t') % L = (p.val + (d1 + 1 + t')) % L := by
            rw [Nat.add_assoc ((p.val + d1) % L), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
          rw [h2]
          have h3 : d1 + 1 + t' = t := by omega
          rw [h3, ← hieq]
        have hst := hrise t' ht'_lt
        rw [shiftIdx_succ, hshift_t'] at hst
        omega

/-- **Theorem 1(2) (Strict Super-Girth Regime — Goodness)**:
    For odd `g < 2*r + 1` (with `r ≥ 1`), no `g`-walk of `M_r(G)` visits `ω`, so
    `M_r(G)` is good at length `g` iff `G` is good at length `g`. -/
theorem super_girth_good_iff {V : Type} (G : SimpleGraph V) (r g : Nat)
    (hr : 0 < r) (hg : 0 < g) (hodd : g % 2 = 1) (hlt : g < 2 * r + 1) :
    IsGoodAt (GenMycielskian G r) g hg ↔ IsGoodAt G g hg := by
  constructor
  · exact pullback_good (levelZeroHom G r hr)
  · intro ⟨D, hD⟩
    -- Orient `M_r(G)` by pulling back `D` along `(v, i) ↦ v` on `M_r(G) \ {ω}` (and arbitrary at `ω`).
    let D' : Orientation (GenMycielskian G r) := {
      dir := fun x y =>
        match x, y with
        | some (u, _), some (v, _) => D.dir u v
        | none, some _ => true
        | some _, none => false
        | none, none => false
      antisymm := by
        intro x y hadj
        cases x with
        | none =>
          cases y with
          | none => exact False.elim hadj
          | some _ => rfl
        | some ui =>
          cases y with
          | none => rfl
          | some vj => exact D.antisymm hadj.1
    }
    refine ⟨D', ?_⟩
    intro w
    -- No vertex of `w` can be `none`, else `2*r + 1 ≤ g`, contradicting `hlt`.
    have hno_apex : ∀ i : Fin g, w.vert i ≠ none := by
      intro i hi
      rcases odd_walk_has_level0 hodd w with ⟨q, hq0, hq1⟩
      have hge := walk_apex_level0_len w i q hi hq0 hq1
      omega
    have hsome : ∀ i : Fin g, ∃ vi, w.vert i = some vi := by
      intro i
      cases hv : w.vert i with
      | none => exact False.elim (hno_apex i hv)
      | some vi => exact ⟨vi, rfl⟩
    let wG : ClosedWalk G g hg := {
      vert := fun i => (hsome i).choose.1
      step := by
        intro i
        have hst := w.step i
        have hu := (hsome i).choose_spec
        have hv := (hsome (nextIdx hg i)).choose_spec
        rw [hu, hv] at hst
        exact hst.1
    }
    have hG := hD wG
    unfold IsAlternating transCount at hG ⊢
    rw [← hG]
    apply countUpTo_congr
    intro i hi
    simp only [hi, ↓reduceDIte]
    have hdir_eq : ∀ a b : Fin g, D'.dir (w.vert a) (w.vert b) = D.dir (wG.vert a) (wG.vert b) := by
      intro a b
      have ha := (hsome a).choose_spec
      have hb := (hsome b).choose_spec
      dsimp only [D', wG]
      conv => lhs; rw [ha, hb]
    rw [hdir_eq, hdir_eq]

/-- **Theorem 1(2) (Strict Super-Girth Regime — 1-Mono-2-Colorability)**:
    For odd `g < 2*r + 1` (with `r ≥ 1`), `M_r(G)` is 1-mono-2-colorable at length `g`
    iff `G` is 1-mono-2-colorable at length `g`. -/
theorem super_girth_one_mono_iff {V : Type} (G : SimpleGraph V) (r g : Nat)
    (hr : 0 < r) (hg : 0 < g) (hodd : g % 2 = 1) (hlt : g < 2 * r + 1) :
    IsOneMonoAt (GenMycielskian G r) g hg ↔ IsOneMonoAt G g hg := by
  constructor
  · exact pullback_one_mono (levelZeroHom G r hr)
  · intro ⟨chi, hchi⟩
    let chi' : MycVert V r → Bool := fun x =>
      match x with
      | some (v, _) => chi v
      | none => false
    refine ⟨chi', ?_⟩
    intro w
    have hno_apex : ∀ i : Fin g, w.vert i ≠ none := by
      intro i hi
      rcases odd_walk_has_level0 hodd w with ⟨q, hq0, hq1⟩
      have hge := walk_apex_level0_len w i q hi hq0 hq1
      omega
    have hsome : ∀ i : Fin g, ∃ vi, w.vert i = some vi := by
      intro i
      cases hv : w.vert i with
      | none => exact False.elim (hno_apex i hv)
      | some vi => exact ⟨vi, rfl⟩
    let wG : ClosedWalk G g hg := {
      vert := fun i => (hsome i).choose.1
      step := by
        intro i
        have hst := w.step i
        have hu := (hsome i).choose_spec
        have hv := (hsome (nextIdx hg i)).choose_spec
        rw [hu, hv] at hst
        exact hst.1
    }
    have hG := hchi wG
    unfold IsOneMono monoCount at hG ⊢
    rw [← hG]
    apply countUpTo_congr
    intro i hi
    simp only [hi, ↓reduceDIte]
    have hchi_eq : ∀ a : Fin g, chi' (w.vert a) = chi (wG.vert a) := by
      intro a
      have ha := (hsome a).choose_spec
      dsimp only [chi', wG]
      conv => lhs; rw [ha]
    rw [hchi_eq, hchi_eq]

/-- **Iterated Lifting for Non-Goodness (used for Theorem 2)**:
    If `H` is not good at length `g`, then `M_r^{(t)}(H)` is not good at length `g` for all `t ≥ 0`. -/
theorem iterMyc_not_good {V : Type} (H : SimpleGraph V) (r g : Nat)
    (hr : 0 < r) (hg : 0 < g) (hnot : ¬ IsGoodAt H g hg) :
    ∀ t : Nat, ¬ IsGoodAt (iterMyc H r t) g hg := by
  intro t
  induction t with
  | zero => exact hnot
  | succ k ih =>
    intro hgood
    exact ih (pullback_good (levelZeroHom (iterMyc H r k) r hr) hgood)

/-- **Iterated Super-Girth Preservation (used for Theorem 3 Infinite Family)**:
    If `H` is good at odd length `g < 2*r + 1` yet not 1-mono-2-colorable at length `g`,
    then `M_r^{(t)}(H)` preserves BOTH properties for every `t ≥ 0`. -/
theorem iterMyc_super_girth_separation {V : Type} (H : SimpleGraph V) (r g : Nat)
    (hr : 0 < r) (hg : 0 < g) (hodd : g % 2 = 1) (hlt : g < 2 * r + 1)
    (hgood : IsGoodAt H g hg) (hnotmono : ¬ IsOneMonoAt H g hg) :
    ∀ t : Nat, IsGoodAt (iterMyc H r t) g hg ∧ ¬ IsOneMonoAt (iterMyc H r t) g hg := by
  intro t
  induction t with
  | zero => exact ⟨hgood, hnotmono⟩
  | succ k ih =>
    rcases ih with ⟨hg_k, hnm_k⟩
    constructor
    · exact (super_girth_good_iff (iterMyc H r k) r g hr hg hodd hlt).mpr hg_k
    · intro hmono_succ
      exact hnm_k ((super_girth_one_mono_iff (iterMyc H r k) r g hr hg hodd hlt).mp hmono_succ)

end IteratedMycielskian
