import Statement
import Dichotomy
import SingleStepWedge

/-!
# Theorem 2a (Critical-Boundary Sufficiency): `r₁ ≥ 2r`

For all `r ≥ 1` and `r₁ ≥ 2r`, `M_r(M_{r₁}(C_{2r+1}))` is `1`-mono-`2`-colorable at
length `2r + 1` via the explicit 2D staircase-wedge 2-coloring `staircaseWedgeColor r r₁`.

Proof structure:
1. **Type II walks** (visiting outer apex `ω₂`): Follow immediately from
   `apex_walk_monotone_f_one_mono` applied to `staircaseF r r₁`.
2. **Type I walks** (avoiding outer apex `ω₂`):
   - The inner projection `w₁` is a `(2r+1)`-walk on `M_{r₁}(C_{2r+1})`.
   - Since `r₁ ≥ 2r > r`, `w₁` cannot visit the inner apex `ω₁` (else `2r₁+1 ≤ 2r+1`).
   - By `odd_walk_has_level0`, `w₁` visits inner level `0` at some index `j₀`, and since
     every circular distance in `Fin (2r+1)` is at most `r`, every vertex of `w` has
     inner level `a ≤ r` and outer level `b ≤ r - 1`, so `a + b + 1 ≤ 2r ≤ r₁`.
   - Hence `staircaseWedgeColor r r₁` coincides on every vertex of `w` with `singleChi r`
     composed with the projection `(v, a, b) ↦ (v, b)` to `M_r(C_{2r+1})`.
   - Apply `singleChi_nonapex_one_mono`!
-/

namespace DoubleMycielskian

open IteratedMycielskian

/-- `staircaseF r r₁` is downward-monotone across outer-level edges `b ↔ b+1`. -/
theorem staircaseF_mono (r r₁ : Nat) (hr : 1 ≤ r) (_hr1 : 2 * r ≤ r₁)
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
      -- `adj none (some (vy, ay))` requires `ay.val + 1 = r₁`, contradicting `ay.val + (b.val + 1) + 1 ≤ r₁`.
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

/-- Level-0 support of `staircaseF r r₁` is an independent set in `M_{r₁}(C_{2r+1})`. -/
theorem staircaseF_indep (r r₁ : Nat) (hr : 1 ≤ r)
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

/-- Helper: `mycLevel` along a closed walk changes by at most `1` per step, so `mycLevel`
    at `shiftIdx hL j₀ s` is at most `mycLevel (w.vert j₀) + s`. -/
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

/-- Helper: backward bound `mycLevel (w.vert (shiftIdx hL j₀ (L - s))) ≤ mycLevel (w.vert j₀) + s`. -/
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

/-- In any closed walk of odd length `2r + 1` on `M_{r₁}(G)`, every vertex has `mycLevel ≤ r`. -/
theorem odd_walk_mycLevel_le_half {V : Type} {G : SimpleGraph V} {r r₁ : Nat}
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

/-- Projection from non-apex double-Mycielskian vertices `(some (some (v, a), b))`
    to single-Mycielskian vertices `some (v, b)`. -/
private def projDoubleToSingle {V : Type} {r₁ r : Nat}
    (x : DoubleMyc V r₁ r) (hx : x ≠ none) (hinner : unMyc x hx ≠ none) :
    MycVert V r :=
  match x, hx, hinner with
  | none, hx, _ => False.elim (hx rfl)
  | some (none, _), _, hinner => False.elim (hinner rfl)
  | some (some (v, _), b), _, _ => some (v, b)

private theorem projDoubleToSingle_ne_none {V : Type} {r₁ r : Nat}
    (x : DoubleMyc V r₁ r) (hx : x ≠ none) (hinner : unMyc x hx ≠ none) :
    projDoubleToSingle x hx hinner ≠ none := by
  cases x with
  | none => exact False.elim (hx rfl)
  | some xb =>
    rcases xb with ⟨xi, b⟩
    cases xi with
    | none => exact False.elim (hinner rfl)
    | some va => simp [projDoubleToSingle]

private theorem projDoubleToSingle_adj {V : Type} {G : SimpleGraph V} {r₁ r : Nat}
    {x y : DoubleMyc V r₁ r}
    (hx : x ≠ none) (hix : unMyc x hx ≠ none)
    (hy : y ≠ none) (hiy : unMyc y hy ≠ none)
    (hadj : (DoubleMycGraph G r₁ r).adj x y) :
    (GenMycielskian G r).adj (projDoubleToSingle x hx hix) (projDoubleToSingle y hy hiy) := by
  cases x with
  | none => exact False.elim (hx rfl)
  | some xb =>
    rcases xb with ⟨xi, bx⟩
    cases xi with
    | none => exact False.elim (hix rfl)
    | some vax =>
      rcases vax with ⟨vx, ax⟩
      cases y with
      | none => exact False.elim (hy rfl)
      | some yb =>
        rcases yb with ⟨yi, by_⟩
        cases yi with
        | none => exact False.elim (hiy rfl)
        | some vay =>
          rcases vay with ⟨vy, ay⟩
          simp only [DoubleMycGraph, GenMycielskian] at hadj
          simp only [projDoubleToSingle, GenMycielskian]
          exact ⟨hadj.1.1, hadj.2⟩

private theorem staircaseWedgeColor_eq_singleChi {r r₁ : Nat}
    (x : DoubleMyc (Fin (2 * r + 1)) r₁ r) (hx : x ≠ none) (hix : unMyc x hx ≠ none)
    (hsum : mycLevel (unMyc x hx) + mycLevel x + 1 ≤ r₁) :
    staircaseWedgeColor r r₁ x = singleChi r (projDoubleToSingle x hx hix) := by
  cases x with
  | none => exact False.elim (hx rfl)
  | some xb =>
    rcases xb with ⟨xi, b⟩
    cases xi with
    | none => exact False.elim (hix rfl)
    | some va =>
      rcases va with ⟨v, a⟩
      simp only [unMyc, mycLevel] at hsum
      simp only [staircaseWedgeColor, staircaseF, projDoubleToSingle, singleChi, singleF]
      have hcond : a.val + b.val + 1 ≤ r₁ := hsum
      simp only [hcond, true_and]

/-- **Theorem 2a (Critical-Boundary Sufficiency)**:
    For all `r ≥ 1` and `r₁ ≥ 2r`, `M_r(M_{r₁}(C_{2r+1}))` is `1`-mono-`2`-colorable
    at length `2r + 1` via `staircaseWedgeColor r r₁`. -/
theorem critical_double_sufficient (r r₁ : Nat) (hr : 1 ≤ r) (hr1 : 2 * r ≤ r₁) :
    IsOneMonoAt (DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) r₁ r) (2 * r + 1) (by omega) := by
  refine ⟨staircaseWedgeColor r r₁, fun w => ?_⟩
  by_cases hapex : ∃ t₀ : Fin (2 * r + 1), w.vert t₀ = none
  · -- Type II walk: visits outer apex `ω₂`
    rcases hapex with ⟨t₀, ht₀⟩
    have hchi_eq : staircaseWedgeColor r r₁ =
        fun x => xor (staircaseF r r₁ x) ((r - mycLevel x) % 2 == 1) := by
      funext x; cases x with
      | none => simp [staircaseWedgeColor, staircaseF, mycLevel]
      | some xb => rfl
    rw [hchi_eq]
    exact apex_walk_monotone_f_one_mono r hr (staircaseF r r₁) rfl
      (staircaseF_mono r r₁ hr hr1) (staircaseF_indep r r₁ hr) w t₀ ht₀
  · -- Type I walk: avoids outer apex `ω₂`
    have hno : ∀ i : Fin (2 * r + 1), w.vert i ≠ none := fun i hi => hapex ⟨i, hi⟩
    -- Project to `w₁` on `M_{r₁}(C_{2r+1})`
    let w₁ : ClosedWalk (GenMycielskian (cycleGraph (2 * r + 1) (by omega)) r₁) (2 * r + 1) (by omega) := {
      vert := fun i => unMyc (w.vert i) (hno i)
      step := fun i => unMyc_adj (hno i) (hno (nextIdx (by omega) i)) (w.step i)
    }
    -- Every vertex of `w₁` has `mycLevel ≤ r < r₁`, hence `w₁` never visits inner apex `ω₁`!
    have hinner_le : ∀ i : Fin (2 * r + 1), mycLevel (w₁.vert i) ≤ r :=
      odd_walk_mycLevel_le_half w₁
    have hno_inner : ∀ i : Fin (2 * r + 1), unMyc (w.vert i) (hno i) ≠ none := by
      intro i hnone
      have hle := hinner_le i
      change mycLevel (unMyc (w.vert i) (hno i)) ≤ r at hle
      rw [hnone] at hle
      simp [mycLevel] at hle
      omega
    -- Outer level is `< r`, so `inner + outer + 1 ≤ r + (r - 1) + 1 = 2r ≤ r₁`!
    have hsum_le : ∀ i : Fin (2 * r + 1), mycLevel (unMyc (w.vert i) (hno i)) + mycLevel (w.vert i) + 1 ≤ r₁ := by
      intro i
      have ha : mycLevel (unMyc (w.vert i) (hno i)) ≤ r := hinner_le i
      have hb : mycLevel (w.vert i) < r := by
        cases h : w.vert i with
        | none => exact False.elim (hno i h)
        | some xb => exact xb.2.isLt
      omega
    -- Project to `wSingle` on `M_r(C_{2r+1})` avoiding its apex!
    let wSingle : ClosedWalk (GenMycielskian (cycleGraph (2 * r + 1) (by omega)) r) (2 * r + 1) (by omega) := {
      vert := fun i => projDoubleToSingle (w.vert i) (hno i) (hno_inner i)
      step := fun i => projDoubleToSingle_adj (hno i) (hno_inner i)
        (hno (nextIdx (by omega) i)) (hno_inner (nextIdx (by omega) i)) (w.step i)
    }
    have hnoSingle : ∀ i : Fin (2 * r + 1), wSingle.vert i ≠ none :=
      fun i => projDoubleToSingle_ne_none (w.vert i) (hno i) (hno_inner i)
    have hsingle := singleChi_nonapex_one_mono r hr wSingle hnoSingle
    -- Congruence of `monoCount`: `staircaseWedgeColor` equals `singleChi` on every vertex of `w`!
    unfold IsOneMono monoCount at hsingle ⊢
    refine (countUpTo_congr (2 * r + 1) _ _ ?_).trans hsingle
    intro i hi
    simp only [hi, dite_true]
    rw [staircaseWedgeColor_eq_singleChi (w.vert ⟨i, hi⟩) (hno _) (hno_inner _) (hsum_le _),
        staircaseWedgeColor_eq_singleChi (w.vert (nextIdx (by omega) ⟨i, hi⟩)) (hno _) (hno_inner _) (hsum_le _)]

end DoubleMycielskian
