import Statement
import Dichotomy
import SingleStepWedge

/-!
# Theorem 1 (Universal All-`r` Peak-Source Staircase Orientation at `r₁ = 2r - 1`)

For every integer `r ≥ 2`, the doubly iterated generalized Mycielskian
`G_{r, 2r-1} := M_r(M_{2r-1}(C_{2r+1}))` is **good** at odd girth `2r + 1`.

Explicit witness `peakSourceOrientation r hr tie htie`:
1. Start from the 2D staircase-wedge 2-coloring `χ := staircaseWedgeColor r (2 * r - 1)`.
2. Orient every bichromatic edge of `χ` from color `0` (`false`) to color `1` (`true`).
3. Orient every monochromatic edge incident to the unique peak vertex
   `v_peak = some (some (⟨r - 1, _⟩, ⟨r, _⟩), ⟨r - 1, _⟩)` **outward** from `v_peak`.
4. Orient all remaining monochromatic edges via an **arbitrary** antisymmetric tie-breaker `tie`.

Proof outline (100% pure-`Init` Lean 4, zero Mathlib):
- **Type II walks** (visiting outer apex `ω₂`): `staircaseF_mono` and `staircaseF_indep`
  hold for `r₁ = 2r - 1`, so `apex_walk_monotone_f_one_mono` gives `monoCount χ w = 1`.
  Since `D` agrees with `χ` on all bichromatic edges of `χ`, `alternating_of_one_mono_compat`
  immediately yields `IsAlternating D w`.
- **Type I walks** (avoiding `ω₂`): Since `r ≥ 2`, `2r - 1 > r`, so the inner walk `w₁`
  has `mycLevel ≤ r < 2r - 1` and avoids `ω₁`. On every Type I vertex `x = (b, a, v)`
  with `a ≤ r` and `b ≤ r - 1`, `a + b + 1 ≤ 2r` with equality in the wedge iff `x = v_peak`.
  Thus `χ` agrees with the lifted single-step 1-mono-2-coloring `ψ = singleChi r ∘ π`
  at every vertex of `w` EXCEPT `v_peak`, where `ψ(v_peak) = false` and `χ(v_peak) = true`.
  Consequently, on every `ψ`-bichromatic edge of `w`, `D` directs the edge identically
  to the `ψ`-orientation (`!ψ u`), so `alternating_of_one_mono_compat` applied to `ψ`
  yields `IsAlternating D w`.
-/

namespace GoodnessThreshold

open IteratedMycielskian
open DoubleMycielskian

/-- Walk-local compatibility lemma: if `monoCount chi w = 1` and an orientation `D`
    agrees with `chi` (`D.dir u v = !chi u`) on every `chi`-bichromatic edge of `w`,
    then `w` is alternating under `D` (`transCount D w = 1`), regardless of how `D`
    orients monochromatic edges. -/
theorem alternating_of_one_mono_compat {V : Type} {G : SimpleGraph V} {g : Nat} (hg : 3 ≤ g)
    (D : Orientation G) (chi : V → Bool) (w : ClosedWalk G g (by omega))
    (hw1 : monoCount chi w = 1)
    (hcompat : ∀ k : Fin g,
      chi (w.vert k) ≠ chi (w.vert (nextIdx (by omega) k)) →
      D.dir (w.vert k) (w.vert (nextIdx (by omega) k)) = !chi (w.vert k)) :
    IsAlternating D w := by
  have hg0 : 0 < g := by omega
  rcases exists_unique_of_countUpTo_eq_one g _ hw1 with ⟨j, hj, hmj, huniq⟩
  let jFin : Fin g := ⟨j, hj⟩
  let j1 := nextIdx hg0 jFin
  let j2 := nextIdx hg0 j1
  have hcj : chi (w.vert jFin) = chi (w.vert j1) := by
    simp [hj] at hmj
    exact hmj
  let jm : Fin g := ⟨(j + g - 1) % g, Nat.mod_lt _ hg0⟩
  have hnext_jm : nextIdx hg0 jm = jFin := by
    apply Fin.ext
    simp only [nextIdx, jm, jFin]
    by_cases hz : j = 0
    · subst hz
      have h1 : (0 + g - 1) % g = g - 1 := by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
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
  have hbichrom : ∀ (k : Fin g), k.val ≠ j → chi (w.vert k) ≠ chi (w.vert (nextIdx hg0 k)) := by
    intro k hk heq
    have htrue : (if h : k.val < g then
        (chi (w.vert ⟨k.val, h⟩) == chi (w.vert (nextIdx hg0 ⟨k.val, h⟩))) else false) = true := by
      simp [k.isLt, heq]
    exact hk (huniq k.val k.isLt htrue)
  have hdir_bi : ∀ (k : Fin g), k.val ≠ j →
      D.dir (w.vert k) (w.vert (nextIdx hg0 k)) = !chi (w.vert k) := by
    intro k hk
    exact hcompat k (hbichrom k hk)
  have hnot_trans : ∀ (k : Fin g), k.val ≠ jm.val → k.val ≠ j →
      (D.dir (w.vert k) (w.vert (nextIdx hg0 k)) ==
       D.dir (w.vert (nextIdx hg0 k)) (w.vert (nextIdx hg0 (nextIdx hg0 k)))) = false := by
    intro k hkm hkj
    have hk1_ne_j : (nextIdx hg0 k).val ≠ j := by
      intro heq
      apply hkm
      have hnk : nextIdx hg0 k = jFin := Fin.ext heq
      rw [← hnext_jm] at hnk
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

/-- The unique peak vertex indicator `v_peak = (b = r - 1, a = r, v = r - 1)` in
    `M_r(M_{2r-1}(C_{2r+1}))`. -/
def isPeak (r : Nat) : DoubleMyc (Fin (2 * r + 1)) (2 * r - 1) r → Bool
  | some (some (v, a), b) => decide (b.val = r - 1 ∧ a.val = r ∧ v.val = r - 1)
  | _ => false

private theorem isPeak_unique {r : Nat}
    {u v : DoubleMyc (Fin (2 * r + 1)) (2 * r - 1) r}
    (hu : isPeak r u = true) (hv : isPeak r v = true) : u = v := by
  cases u with
  | none => simp [isPeak] at hu
  | some ub =>
    rcases ub with ⟨ui, bu⟩
    cases ui with
    | none => simp [isPeak] at hu
    | some vau =>
      rcases vau with ⟨vu, au⟩
      cases v with
      | none => simp [isPeak] at hv
      | some vb =>
        rcases vb with ⟨vi, bv⟩
        cases vi with
        | none => simp [isPeak] at hv
        | some vav =>
          rcases vav with ⟨vv, av⟩
          simp only [isPeak, decide_eq_true_eq] at hu hv
          have h1 : vu = vv := Fin.ext (by omega)
          have h2 : au = av := Fin.ext (by omega)
          have h3 : bu = bv := Fin.ext (by omega)
          subst h1; subst h2; subst h3; rfl

/-- Canonical integer encoding of vertices in `M_r(M_{r₁}(C_{2r+1}))` for a concrete
    antisymmetric tie-breaker. -/
def doubleVertRank (r r₁ : Nat) : DoubleMyc (Fin (2 * r + 1)) r₁ r → Nat
  | none => 0
  | some (none, b) => 1 + b.val
  | some (some (v, a), b) =>
      1 + r + ((b.val * r₁ + a.val) * (2 * r + 1) + v.val)

theorem doubleVertRank_injective (r r₁ : Nat)
    {u v : DoubleMyc (Fin (2 * r + 1)) r₁ r}
    (h : doubleVertRank r r₁ u = doubleVertRank r r₁ v) : u = v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some vb =>
      rcases vb with ⟨vi, bv⟩
      cases vi <;> simp [doubleVertRank] at h <;> omega
  | some ub =>
    rcases ub with ⟨ui, bu⟩
    cases ui with
    | none =>
      cases v with
      | none => simp [doubleVertRank] at h
      | some vb =>
        rcases vb with ⟨vi, bv⟩
        cases vi with
        | none =>
          simp [doubleVertRank] at h
          have : bu = bv := Fin.ext (by omega)
          subst this; rfl
        | some vav =>
          simp [doubleVertRank] at h
          have := bu.isLt; omega
    | some vau =>
      rcases vau with ⟨vu, au⟩
      cases v with
      | none => simp [doubleVertRank] at h
      | some vb =>
        rcases vb with ⟨vi, bv⟩
        cases vi with
        | none =>
          simp [doubleVertRank] at h
          have := bv.isLt; omega
        | some vav =>
          rcases vav with ⟨vv, av⟩
          simp only [doubleVertRank] at h
          have hq : (bu.val * r₁ + au.val) * (2 * r + 1) + vu.val =
                    (bv.val * r₁ + av.val) * (2 * r + 1) + vv.val := by omega
          have hvu : vu.val < 2 * r + 1 := vu.isLt
          have hvv : vv.val < 2 * r + 1 := vv.isLt
          have hv_eq : vu.val = vv.val := by
            have hmod := congrArg (· % (2 * r + 1)) hq
            rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
                Nat.mod_eq_of_lt hvu, Nat.mod_eq_of_lt hvv] at hmod
            exact hmod
          have hab : bu.val * r₁ + au.val = bv.val * r₁ + av.val := by
            have hmul : (bu.val * r₁ + au.val) * (2 * r + 1) = (bv.val * r₁ + av.val) * (2 * r + 1) := by omega
            exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * r + 1) hmul
          have hau : au.val < r₁ := au.isLt
          have hav : av.val < r₁ := av.isLt
          have hr1pos : 0 < r₁ := by omega
          have ha_eq : au.val = av.val := by
            have hmod := congrArg (· % r₁) hab
            rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
                Nat.mod_eq_of_lt hau, Nat.mod_eq_of_lt hav] at hmod
            exact hmod
          have hb_eq : bu.val = bv.val := by
            have hmul : bu.val * r₁ = bv.val * r₁ := by omega
            exact Nat.eq_of_mul_eq_mul_right hr1pos hmul
          have h1 : vu = vv := Fin.ext hv_eq
          have h2 : au = av := Fin.ext ha_eq
          have h3 : bu = bv := Fin.ext hb_eq
          subst h1; subst h2; subst h3; rfl

/-- Canonical antisymmetric tie-breaker `<` on `doubleVertRank`. -/
def canonicalTie (r r₁ : Nat) (u v : DoubleMyc (Fin (2 * r + 1)) r₁ r) : Bool :=
  decide (doubleVertRank r r₁ u < doubleVertRank r r₁ v)

theorem canonicalTie_antisymm {r r₁ : Nat} (hr : 1 ≤ r)
    {u v : DoubleMyc (Fin (2 * r + 1)) r₁ r}
    (hadj : (DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) r₁ r).adj u v) :
    canonicalTie r r₁ u v = !canonicalTie r r₁ v u := by
  have hne : u ≠ v := fun heq => by
    subst heq; exact (DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) r₁ r).loopless u hadj
  have hrne : doubleVertRank r r₁ u ≠ doubleVertRank r r₁ v := fun heq =>
    hne (doubleVertRank_injective r r₁ heq)
  unfold canonicalTie
  by_cases hlt : doubleVertRank r r₁ u < doubleVertRank r r₁ v
  · have hgt : ¬ (doubleVertRank r r₁ v < doubleVertRank r r₁ u) := by omega
    simp [hlt, hgt]
  · have hgt : doubleVertRank r r₁ v < doubleVertRank r r₁ u := by omega
    simp [hlt, hgt]

/-- The Peak-Source Staircase Orientation `D_r` on `M_r(M_{2r-1}(C_{2r+1}))`,
    parameterized by an arbitrary antisymmetric tie-breaker `tie` on non-peak
    monochromatic edges. -/
def peakSourceOrientation (r : Nat) (hr : 2 ≤ r)
    (tie : DoubleMyc (Fin (2 * r + 1)) (2 * r - 1) r →
           DoubleMyc (Fin (2 * r + 1)) (2 * r - 1) r → Bool)
    (htie : ∀ {u v}, (DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) (2 * r - 1) r).adj u v →
      tie u v = !tie v u) :
    Orientation (DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) (2 * r - 1) r) where
  dir u v :=
    let χ := staircaseWedgeColor r (2 * r - 1)
    if χ u != χ v then !χ u
    else if isPeak r u then true
    else if isPeak r v then false
    else tie u v
  antisymm := by
    intro u v hadj
    have hne : u ≠ v := fun heq => by
      subst heq
      exact (DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) (2 * r - 1) r).loopless u hadj
    dsimp only
    cases hcu : staircaseWedgeColor r (2 * r - 1) u <;>
    cases hcv : staircaseWedgeColor r (2 * r - 1) v
    · -- both false
      cases hpu : isPeak r u <;> cases hpv : isPeak r v
      · simp [htie hadj]
      · simp
      · simp
      · exact False.elim (hne (isPeak_unique hpu hpv))
    · simp
    · simp
    · -- both true
      cases hpu : isPeak r u <;> cases hpv : isPeak r v
      · simp [htie hadj]
      · simp
      · simp
      · exact False.elim (hne (isPeak_unique hpu hpv))

/-! ### Auxiliary Lemmas for `staircaseF` and Type I Projection -/

private theorem staircaseF_mono_gen (r r₁ : Nat) (hr : 1 ≤ r)
    (x y : MycVert (Fin (2 * r + 1)) r₁) (b : Fin r) (hb : b.val + 1 < r)
    (hadj : (GenMycielskian (cycleGraph (2 * r + 1) (by omega)) r₁).adj x y)
    (hy : staircaseF r r₁ (some (y, ⟨b.val + 1, hb⟩)) = true) :
    staircaseF r r₁ (some (x, b)) = true := by
  cases y with
  | none => simp [staircaseF] at hy
  | some ya =>
    rcases ya with ⟨vy, ay⟩
    simp only [staircaseF, decide_eq_true_eq] at hy
    rcases hy with ⟨hsum, hlo, hhi, hpar⟩
    cases x with
    | none =>
      have hay : ay.val + 1 = r₁ := hadj
      omega
    | some xa =>
      rcases xa with ⟨vx, ax⟩
      simp only [GenMycielskian] at hadj
      rcases hadj with ⟨hcadj, hstep⟩
      have hax_le : ax.val ≤ ay.val + 1 := by
        rcases hstep with ⟨h1, h2⟩ | hup | hdn <;> omega
      have hvx_lo_hi : b.val ≤ vx.val ∧ vx.val + b.val + 2 ≤ 2 * r ∧ (vx.val - b.val) % 2 = 0 := by
        have hvxlt := vx.isLt
        have hvylt := vy.isLt
        rcases hcadj with hup | hdn
        · by_cases hwrap : vx.val + 1 < 2 * r + 1
          · rw [Nat.mod_eq_of_lt hwrap] at hup; omega
          · have : vx.val + 1 = 2 * r + 1 := by omega
            rw [this, Nat.mod_self] at hup; omega
        · by_cases hwrap : vy.val + 1 < 2 * r + 1
          · rw [Nat.mod_eq_of_lt hwrap] at hdn; omega
          · have : vy.val + 1 = 2 * r + 1 := by omega
            rw [this, Nat.mod_self] at hdn; omega
      simp only [staircaseF, decide_eq_true_eq]
      exact ⟨by omega, hvx_lo_hi.1, hvx_lo_hi.2.1, hvx_lo_hi.2.2⟩

private theorem staircaseF_indep_gen (r r₁ : Nat) (hr : 1 ≤ r)
    (x y : MycVert (Fin (2 * r + 1)) r₁)
    (hadj : (GenMycielskian (cycleGraph (2 * r + 1) (by omega)) r₁).adj x y)
    (hx : staircaseF r r₁ (some (x, ⟨0, hr⟩)) = true) :
    staircaseF r r₁ (some (y, ⟨0, hr⟩)) = false := by
  cases x with
  | none => simp [staircaseF] at hx
  | some xa =>
    rcases xa with ⟨vx, ax⟩
    simp only [staircaseF, decide_eq_true_eq] at hx
    rcases hx with ⟨_, _, hhi, hpar⟩
    cases y with
    | none => rfl
    | some ya =>
      rcases ya with ⟨vy, ay⟩
      simp only [GenMycielskian] at hadj
      rcases hadj with ⟨hcadj, _⟩
      simp only [staircaseF, decide_eq_false_iff_not]
      intro ⟨_, _, hhi_y, hpar_y⟩
      have hvxlt := vx.isLt
      have hvylt := vy.isLt
      rcases hcadj with hup | hdn
      · by_cases hwrap : vx.val + 1 < 2 * r + 1
        · rw [Nat.mod_eq_of_lt hwrap] at hup; omega
        · have : vx.val + 1 = 2 * r + 1 := by omega
          rw [this, Nat.mod_self] at hup; omega
      · by_cases hwrap : vy.val + 1 < 2 * r + 1
        · rw [Nat.mod_eq_of_lt hwrap] at hdn; omega
        · have : vy.val + 1 = 2 * r + 1 := by omega
          rw [this, Nat.mod_self] at hdn; omega

private theorem mycLevel_shift_le {V : Type} {G : SimpleGraph V} {r L : Nat} {hL : 0 < L}
    (w : ClosedWalk (GenMycielskian G r) L hL) (j₀ : Fin L) :
    ∀ s : Nat, mycLevel (w.vert (shiftIdx hL j₀ s)) ≤ mycLevel (w.vert j₀) + s := by
  intro s
  induction s with
  | zero => simp [shiftIdx_zero]
  | succ s ih =>
    have hstep := mycAdj_level_step (w.step (shiftIdx hL j₀ s))
    rw [← shiftIdx_succ] at hstep
    omega

private theorem mycLevel_rev_le {V : Type} {G : SimpleGraph V} {r L : Nat} {hL : 0 < L}
    (w : ClosedWalk (GenMycielskian G r) L hL) (j₀ : Fin L) :
    ∀ s : Nat, s ≤ L → mycLevel (w.vert (shiftIdx hL j₀ (L - s))) ≤ mycLevel (w.vert j₀) + s := by
  intro s hs
  induction s with
  | zero =>
    have hsh : shiftIdx hL j₀ L = j₀ := by
      apply Fin.ext; simp only [shiftIdx, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt]
    simp [Nat.sub_zero, hsh]
  | succ s ih =>
    have hstep := mycAdj_level_step (w.step (shiftIdx hL j₀ (L - (s + 1))))
    have hnx : nextIdx hL (shiftIdx hL j₀ (L - (s + 1))) = shiftIdx hL j₀ (L - s) := by
      rw [← shiftIdx_succ]; congr 1; omega
    rw [hnx] at hstep
    have hih := ih (by omega)
    omega

private theorem odd_walk_mycLevel_le_half {V : Type} {G : SimpleGraph V} {r r₁ : Nat}
    (w : ClosedWalk (GenMycielskian G r₁) (2 * r + 1) (by omega)) :
    ∀ i : Fin (2 * r + 1), mycLevel (w.vert i) ≤ r := by
  have hL : 0 < 2 * r + 1 := by omega
  obtain ⟨j₀, hj₀, _⟩ := odd_walk_has_level0 (by omega) w
  intro i
  let d := (i.val + (2 * r + 1) - j₀.val) % (2 * r + 1)
  have hd_lt : d < 2 * r + 1 := Nat.mod_lt _ hL
  have hsh : shiftIdx hL j₀ d = i := by
    apply Fin.ext; simp only [shiftIdx, d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : j₀.val + (i.val + (2 * r + 1) - j₀.val) = i.val + (2 * r + 1) := by
      have := j₀.isLt; omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  rw [← hsh]
  by_cases hle : d ≤ r
  · have := mycLevel_shift_le w j₀ d; omega
  · have hrev := mycLevel_rev_le w j₀ (2 * r + 1 - d) (by omega)
    have hsub : 2 * r + 1 - (2 * r + 1 - d) = d := by omega
    rw [hsub] at hrev
    omega

/-- Lifted single-step 2-coloring `ψ` on `M_r(M_{2r-1}(C_{2r+1}))`. -/
def liftedSingleChi (r : Nat) : DoubleMyc (Fin (2 * r + 1)) (2 * r - 1) r → Bool
  | some (some (v, _), b) => singleChi r (some (v, b))
  | _ => false

private theorem chi_eq_psi_of_not_peak {r : Nat} (hr : 2 ≤ r)
    (v : Fin (2 * r + 1)) (a : Fin (2 * r - 1)) (b : Fin r)
    (ha : a.val ≤ r)
    (hnp : isPeak r (some (some (v, a), b)) = false) :
    staircaseWedgeColor r (2 * r - 1) (some (some (v, a), b)) =
    liftedSingleChi r (some (some (v, a), b)) := by
  simp only [staircaseWedgeColor, staircaseF, liftedSingleChi, singleChi, singleF]
  have hb : b.val < r := b.isLt
  by_cases hle : a.val + b.val + 1 ≤ 2 * r - 1
  · simp [hle]
  · -- `a.val + b.val + 1 = 2 * r`, so `a.val = r` and `b.val = r - 1`.
    have ha_eq : a.val = r := by omega
    have hb_eq : b.val = r - 1 := by omega
    have hsingle_false : ¬ (b.val ≤ v.val ∧ v.val + b.val + 2 ≤ 2 * r ∧ (v.val - b.val) % 2 = 0) := by
      intro ⟨h1, h2, _⟩
      have hv_eq : v.val = r - 1 := by omega
      simp [isPeak, hb_eq, ha_eq, hv_eq] at hnp
    simp [hle, hsingle_false]

private theorem chi_and_psi_at_peak {r : Nat} (hr : 2 ≤ r)
    (x : DoubleMyc (Fin (2 * r + 1)) (2 * r - 1) r)
    (hp : isPeak r x = true) :
    staircaseWedgeColor r (2 * r - 1) x = true ∧ liftedSingleChi r x = false := by
  cases x with
  | none => simp [isPeak] at hp
  | some xb =>
    rcases xb with ⟨xi, b⟩
    cases xi with
    | none => simp [isPeak] at hp
    | some va =>
      rcases va with ⟨v, a⟩
      simp only [isPeak, decide_eq_true_eq] at hp
      rcases hp with ⟨hb, ha, hv⟩
      have hpar : (r - b.val) % 2 = 1 := by omega
      have hsf_false : ¬ (a.val + b.val + 1 ≤ 2 * r - 1) := by omega
      have hwf_true : b.val ≤ v.val ∧ v.val + b.val + 2 ≤ 2 * r ∧ (v.val - b.val) % 2 = 0 := by
        refine ⟨by omega, by omega, ?_⟩
        have : v.val - b.val = 0 := by omega
        rw [this]
      constructor
      · simp [staircaseWedgeColor, staircaseF, hsf_false, hpar]
      · simp [liftedSingleChi, singleChi, singleF, hwf_true, hpar]

/-- **Theorem 1 (Universal All-`r` Peak-Source Staircase Orientation, Parameterized)**:
    For every `r ≥ 2` and every antisymmetric tie-breaker `tie`, `peakSourceOrientation r hr tie htie`
    makes every closed `(2r + 1)`-walk in `M_r(M_{2r-1}(C_{2r+1}))` alternating. -/

private def projDouble {V : Type} {r₁ r : Nat}
    (x : DoubleMyc V r₁ r) (hx : x ≠ none) (hix : unMyc x hx ≠ none) : MycVert V r :=
  match x, hx, hix with
  | none, hx, _ => False.elim (hx rfl)
  | some (none, _), _, hix => False.elim (hix rfl)
  | some (some (v, _), b), _, _ => some (v, b)

private theorem projDouble_ne_none {V : Type} {r₁ r : Nat}
    (x : DoubleMyc V r₁ r) (hx : x ≠ none) (hix : unMyc x hx ≠ none) :
    projDouble x hx hix ≠ none := by
  cases x with
  | none => exact False.elim (hx rfl)
  | some xb =>
    rcases xb with ⟨xi, b⟩
    cases xi with
    | none => exact False.elim (hix rfl)
    | some va => simp [projDouble]

private theorem projDouble_adj {V : Type} {G : SimpleGraph V} {r₁ r : Nat}
    {x y : DoubleMyc V r₁ r}
    (hx : x ≠ none) (hix : unMyc x hx ≠ none)
    (hy : y ≠ none) (hiy : unMyc y hy ≠ none)
    (hadj : (DoubleMycGraph G r₁ r).adj x y) :
    (GenMycielskian G r).adj (projDouble x hx hix) (projDouble y hy hiy) := by
  cases x with
  | none => exact False.elim (hx rfl)
  | some xb =>
    rcases xb with ⟨xi, bx⟩
    cases xi with
    | none => exact False.elim (hix rfl)
    | some vax =>
      cases y with
      | none => exact False.elim (hy rfl)
      | some yb =>
        rcases yb with ⟨yi, by_⟩
        cases yi with
        | none => exact False.elim (hiy rfl)
        | some vay =>
          exact ⟨hadj.1.1, hadj.2⟩

private theorem liftedSingleChi_eq_proj {r : Nat}
    (x : DoubleMyc (Fin (2 * r + 1)) (2 * r - 1) r) (hx : x ≠ none) (hix : unMyc x hx ≠ none) :
    liftedSingleChi r x = singleChi r (projDouble x hx hix) := by
  cases x with
  | none => exact False.elim (hx rfl)
  | some xb =>
    rcases xb with ⟨xi, b⟩
    cases xi with
    | none => exact False.elim (hix rfl)
    | some va => rfl

theorem peakSourceOrientation_is_good (r : Nat) (hr : 2 ≤ r)
    (tie : DoubleMyc (Fin (2 * r + 1)) (2 * r - 1) r →
           DoubleMyc (Fin (2 * r + 1)) (2 * r - 1) r → Bool)
    (htie : ∀ {u v}, (DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) (2 * r - 1) r).adj u v →
      tie u v = !tie v u) :
    ∀ w : ClosedWalk (DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) (2 * r - 1) r)
            (2 * r + 1) (by omega),
      IsAlternating (peakSourceOrientation r hr tie htie) w := by
  let G := DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) (2 * r - 1) r
  let D := peakSourceOrientation r hr tie htie
  intro w
  by_cases hapex : ∃ t₀ : Fin (2 * r + 1), w.vert t₀ = none
  · -- Type II walk (visits outer apex `ω₂`)
    rcases hapex with ⟨t₀, ht₀⟩
    have hchi_eq : staircaseWedgeColor r (2 * r - 1) =
        fun x => xor (staircaseF r (2 * r - 1) x) ((r - mycLevel x) % 2 == 1) := by
      funext x; cases x with
      | none => simp [staircaseWedgeColor, staircaseF, mycLevel]
      | some xb => rfl
    have hw1 : monoCount (staircaseWedgeColor r (2 * r - 1)) w = 1 := by
      rw [hchi_eq]
      exact apex_walk_monotone_f_one_mono r (by omega) (staircaseF r (2 * r - 1)) rfl
        (staircaseF_mono_gen r (2 * r - 1) (by omega))
        (staircaseF_indep_gen r (2 * r - 1) (by omega)) w t₀ ht₀
    apply alternating_of_one_mono_compat (by omega) D (staircaseWedgeColor r (2 * r - 1)) w hw1
    intro k hne
    change (if (staircaseWedgeColor r (2 * r - 1) (w.vert k) !=
                staircaseWedgeColor r (2 * r - 1) (w.vert (nextIdx (by omega) k)))
            then !staircaseWedgeColor r (2 * r - 1) (w.vert k)
            else _) = !staircaseWedgeColor r (2 * r - 1) (w.vert k)
    have hbn : (staircaseWedgeColor r (2 * r - 1) (w.vert k) !=
                staircaseWedgeColor r (2 * r - 1) (w.vert (nextIdx (by omega) k))) = true := by
      cases h1 : staircaseWedgeColor r (2 * r - 1) (w.vert k) <;>
      cases h2 : staircaseWedgeColor r (2 * r - 1) (w.vert (nextIdx (by omega) k)) <;>
      simp_all
    simp [hbn]
  · -- Type I walk (avoids outer apex `ω₂`)
    have hno : ∀ i : Fin (2 * r + 1), w.vert i ≠ none := fun i hi => hapex ⟨i, hi⟩
    let w₁ : ClosedWalk (GenMycielskian (cycleGraph (2 * r + 1) (by omega)) (2 * r - 1))
               (2 * r + 1) (by omega) := {
      vert := fun i => unMyc (w.vert i) (hno i)
      step := fun i => unMyc_adj (hno i) (hno (nextIdx (by omega) i)) (w.step i)
    }
    have hinner_le : ∀ i : Fin (2 * r + 1), mycLevel (w₁.vert i) ≤ r :=
      odd_walk_mycLevel_le_half w₁
    have hno_inner : ∀ i : Fin (2 * r + 1), unMyc (w.vert i) (hno i) ≠ none := by
      intro i hnone
      have hle := hinner_le i
      change mycLevel (unMyc (w.vert i) (hno i)) ≤ r at hle
      rw [hnone] at hle
      simp [mycLevel] at hle
      omega
    let wSingle : ClosedWalk (GenMycielskian (cycleGraph (2 * r + 1) (by omega)) r)
                    (2 * r + 1) (by omega) := {
      vert := fun i => projDouble (w.vert i) (hno i) (hno_inner i)
      step := fun i => projDouble_adj (hno i) (hno_inner i)
                (hno (nextIdx (by omega) i)) (hno_inner (nextIdx (by omega) i)) (w.step i)
    }
    have hproj_ne : ∀ i : Fin (2 * r + 1), wSingle.vert i ≠ none :=
      fun i => projDouble_ne_none (w.vert i) (hno i) (hno_inner i)
    have hsingle : monoCount (singleChi r) wSingle = 1 :=
      singleChi_nonapex_one_mono r (by omega) wSingle hproj_ne
    have hpsi_eq : ∀ i : Fin (2 * r + 1), liftedSingleChi r (w.vert i) = singleChi r (wSingle.vert i) :=
      fun i => liftedSingleChi_eq_proj (w.vert i) (hno i) (hno_inner i)
    have hw1 : monoCount (liftedSingleChi r) w = 1 := by
      unfold monoCount at hsingle ⊢
      refine (countUpTo_congr (2 * r + 1) _ _ ?_).trans hsingle
      intro i hi
      simp only [hi, dite_true]
      rw [hpsi_eq ⟨i, hi⟩, hpsi_eq (nextIdx (by omega) ⟨i, hi⟩)]
    have hchi_eq_psi_x : ∀ (x : DoubleMyc (Fin (2 * r + 1)) (2 * r - 1) r)
        (hx : x ≠ none) (hix : unMyc x hx ≠ none),
        mycLevel (unMyc x hx) ≤ r → isPeak r x = false →
        staircaseWedgeColor r (2 * r - 1) x = liftedSingleChi r x := by
      intro x hx hix ha_le hnp
      cases x with
      | none => exact False.elim (hx rfl)
      | some xb =>
        rcases xb with ⟨xi, b⟩
        cases xi with
        | none => exact False.elim (hix rfl)
        | some va =>
          rcases va with ⟨v, a⟩
          exact chi_eq_psi_of_not_peak hr v a b ha_le hnp
    have hchi_eq_psi : ∀ i : Fin (2 * r + 1),
        isPeak r (w.vert i) = false →
        staircaseWedgeColor r (2 * r - 1) (w.vert i) = liftedSingleChi r (w.vert i) :=
      fun i hnp => hchi_eq_psi_x (w.vert i) (hno i) (hno_inner i) (hinner_le i) hnp
    apply alternating_of_one_mono_compat (by omega) D (liftedSingleChi r) w hw1
    intro k hne
    let u := w.vert k
    let v := w.vert (nextIdx (by omega) k)
    have hadj_uv : G.adj u v := w.step k
    have huv_ne : u ≠ v := fun heq => G.loopless u (heq ▸ hadj_uv)
    change (if (staircaseWedgeColor r (2 * r - 1) u != staircaseWedgeColor r (2 * r - 1) v)
            then !staircaseWedgeColor r (2 * r - 1) u
            else if isPeak r u then true
            else if isPeak r v then false
            else tie u v) = !liftedSingleChi r u
    cases hpu : isPeak r u <;> cases hpv : isPeak r v
    · have hu : staircaseWedgeColor r (2 * r - 1) u = liftedSingleChi r u := hchi_eq_psi k hpu
      have hv : staircaseWedgeColor r (2 * r - 1) v = liftedSingleChi r v := hchi_eq_psi (nextIdx (by omega) k) hpv
      rw [hu, hv]
      have hne' : liftedSingleChi r u ≠ liftedSingleChi r v := hne
      cases h1 : liftedSingleChi r u <;> cases h2 : liftedSingleChi r v <;> simp_all
    · have ⟨hcv, hpv_psi⟩ := chi_and_psi_at_peak hr v hpv
      have hu : staircaseWedgeColor r (2 * r - 1) u = liftedSingleChi r u := hchi_eq_psi k hpu
      have hpu_psi : liftedSingleChi r u = true := by
        cases h1 : liftedSingleChi r u
        · exact False.elim (hne (by rw [h1, hpv_psi]))
        · rfl
      have hcu : staircaseWedgeColor r (2 * r - 1) u = true := hu.trans hpu_psi
      simp [hcu, hcv, hpu_psi]
    · have ⟨hcu, hpu_psi⟩ := chi_and_psi_at_peak hr u hpu
      have hv : staircaseWedgeColor r (2 * r - 1) v = liftedSingleChi r v := hchi_eq_psi (nextIdx (by omega) k) hpv
      have hpv_psi : liftedSingleChi r v = true := by
        cases h2 : liftedSingleChi r v
        · exact False.elim (hne (by rw [hpu_psi, h2]))
        · rfl
      have hcv : staircaseWedgeColor r (2 * r - 1) v = true := hv.trans hpv_psi
      simp [hcu, hcv, hpu_psi]
    · exact False.elim (huv_ne (isPeak_unique hpu hpv))

/-- **Theorem 1 (Universal All-`r` Goodness at `r₁ = 2r - 1`)**:
    For every integer `r ≥ 2`, `M_r(M_{2r-1}(C_{2r+1}))` is good at odd girth `2r + 1`. -/
theorem critical_boundary_good (r : Nat) (hr : 2 ≤ r) :
    IsGoodAt (DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) (2 * r - 1) r)
      (2 * r + 1) (by omega) :=
  ⟨peakSourceOrientation r hr (canonicalTie r (2 * r - 1)) (canonicalTie_antisymm (by omega)),
   peakSourceOrientation_is_good r hr (canonicalTie r (2 * r - 1)) (canonicalTie_antisymm (by omega))⟩

end GoodnessThreshold
