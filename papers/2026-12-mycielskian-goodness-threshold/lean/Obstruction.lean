import Statement
import Dichotomy
import SingleStepWedge

/-!
# Theorem 2b (Critical-Boundary Necessity): `r ≤ r₁ ≤ 2r - 1`

For all `r ≥ 1` and `r ≤ r₁ ≤ 2r - 1`, `M_r(M_{r₁}(C_{2r+1}))` is **NOT** `1`-mono-`2`-colorable
at length `2r + 1`.

Proof structure:
1. **`r = 1, r₁ = 1`**: `M_1(M_1(C_3))` contains `K_5` on `{((0,0),0), ((1,0),0), ((2,0),0), (ω₁,0), ω₂}`.
   By 5-vertex pigeonhole, any 2-coloring contains a monochromatic triangle (`monoCount = 3 ≠ 1`).
2. **`r ≥ 2, r ≤ r₁ ≤ 2r - 1`**:
   - WLOG `χ(ω₂) = false`; set `f(x) = xor (χ x) ((r - mycLevel x) % 2 == 1)` so `f(ω₂) = false`.
   - **`apex_two_leg_sum`**: Any two `H`-paths `x₀..x_{r-1}` and `y₀..y_{r-1}` with `H.adj x₀ y₀`
     yield a Type II `(2r+1)`-walk whose `monoCount = 1` equals
     `left_transitions + [f(x₀,0) = f(y₀,0)] + right_transitions`.
   - **`level0_indep`**: Consequence 1 — `S = {x : f(x,0) = true}` is an independent set in `H`.
   - **`zero_start_leg_all_zero`**: Consequence 2 — If `f(x₀,0) = false` and `x₀` has a neighbor
     in `H`, then `f(x_j, j) = false` for all `0 ≤ j ≤ r - 1` (in particular `f(x_{r-1}, r-1) = false`).
   - **`base_cycle_mono_edge`**: Restricting `χ` to the base cycle `C_0` yields a unique
     monochromatic edge `(v(2r-1), v(2r))` with `f = false` on both endpoints.
   - **`peak_forced_true`**: For every `0 ≤ a_peak ≤ r` with `a_peak < r₁`, an explicit
     Type I `(2r+1)`-walk through `(v(2r-1),0,0)-(v(2r),0,0)` climbing to `((v(r-1), a_peak), r-1)`
     forces `f(((v(r-1), a_peak), r-1)) = true`.
   - **Case 1 (`f(ω₁,0) = false`)**: Leg from `ω₁` down `r-1` steps to `(v(r-1), r₁ - r + 1)`
     gives `f = false`, contradicting `peak_forced_true` (`a* = r₁ - r + 1 ∈ [1, min(r, r₁-1)]`).
   - **Case 2 (`f(ω₁,0) = true`)**: By `level0_indep`, `f((v(0), r₁-1), 0) = false`. Leg down
     `r-1` steps to `(v(r-1), r₁ - r)` gives `f = false`, contradicting `peak_forced_true`
     (`a** = r₁ - r ∈ [0, r-1]`).
-/

namespace DoubleMycielskian

open IteratedMycielskian

private theorem mycLevel_le_r {V : Type} {r : Nat} (x : MycVert V r) : mycLevel x ≤ r := by
  cases x with
  | none => exact Nat.le_refl r
  | some xb => exact Nat.le_of_lt xb.2.isLt

private theorem countUpTo_split' (a b : Nat) (p : Nat → Bool) :
    countUpTo (a + b) p = countUpTo a p + countUpTo b (fun j => p (a + j)) := by
  induction b with
  | zero => simp [countUpTo]
  | succ b ih =>
    rw [← Nat.add_assoc, countUpTo, countUpTo, ih, Nat.add_assoc]

/-- Flipping all colors preserves `monoCount`. -/
private theorem monoCount_not {V : Type} {G : SimpleGraph V} {L : Nat} {hL : 0 < L}
    (chi : V → Bool) (w : ClosedWalk G L hL) :
    monoCount (fun x => !chi x) w = monoCount chi w := by
  unfold monoCount
  apply countUpTo_congr
  intro i hi
  simp only [hi, dite_true]
  cases chi (w.vert ⟨i, hi⟩) <;> cases chi (w.vert (nextIdx hL ⟨i, hi⟩)) <;> rfl

/-- If a `Bool` sequence `g` has `g(j₀) ≠ g(n)` for some `j₀ ≤ n`, then it has at least one transition. -/
private theorem exists_transition_pos (n : Nat) (g : Nat → Bool) :
    ∀ j, j ≤ n → g j ≠ g n → 1 ≤ countUpTo n (fun k => g k != g (k + 1)) := by
  induction n with
  | zero => intro j hj hne; exact False.elim (hne (congrArg g (by omega)))
  | succ n ih =>
    intro j hj hne
    simp only [countUpTo]
    by_cases hlast : (g n != g (n + 1)) = true
    · simp only [hlast, ite_true]; omega
    · have hEq : g n = g (n + 1) := by
        cases h1 : g n <;> cases h2 : g (n + 1) <;> simp [h1, h2] at hlast ⊢
      have hjle : j ≤ n := by
        by_cases hjn : j = n + 1
        · subst hjn; exact False.elim (hne rfl)
        · omega
      have hne' : g j ≠ g n := by rw [hEq]; exact hne
      have := ih j hjle hne'
      omega

/-- If a `Bool` sequence `g` has `0` transitions on `0..n-1`, then `g j = g n` for all `j ≤ n`. -/
private theorem eq_of_zero_transitions (n : Nat) (g : Nat → Bool)
    (h0 : countUpTo n (fun k => g k != g (k + 1)) = 0) :
    ∀ j, j ≤ n → g j = g n := by
  intro j hj
  cases h : decide (g j = g n) with
  | true => exact of_decide_eq_true h
  | false =>
    have hne : g j ≠ g n := of_decide_eq_false h
    have hge := exists_transition_pos n g j hj hne
    omega

/-- Case `r = 1, r₁ = 1`: `M_1(M_1(C_3))` contains `K_5`, hence is not `1`-mono-`2`-colorable at length `3`. -/
private theorem critical_double_not_one_mono_r1 :
    ¬ IsOneMonoAt (DoubleMycGraph (cycleGraph 3 (by omega)) 1 1) 3 (by omega) := by
  rintro ⟨chi, hchi⟩
  let u : Fin 5 → DoubleMyc (Fin 3) 1 1
    | ⟨0, _⟩ => some (some (⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩)
    | ⟨1, _⟩ => some (some (⟨1, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩)
    | ⟨2, _⟩ => some (some (⟨2, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩)
    | ⟨3, _⟩ => some (none, ⟨0, by omega⟩)
    | ⟨4, _⟩ => none
  have hadj : ∀ i j : Fin 5, i ≠ j →
      (DoubleMycGraph (cycleGraph 3 (by omega)) 1 1).adj (u i) (u j) := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hne
    match i, hi, j, hj with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ => exact False.elim (hne rfl)
    | 0, _, 1, _ | 1, _, 2, _ | 2, _, 0, _ => exact ⟨⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
    | 1, _, 0, _ | 2, _, 1, _ | 0, _, 2, _ => exact ⟨⟨Or.inr rfl, Or.inl ⟨rfl, rfl⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
    | 0, _, 3, _ | 1, _, 3, _ | 2, _, 3, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    | 0, _, 4, _ | 1, _, 4, _ | 2, _, 4, _ | 3, _, 4, _ | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ => rfl
  have htri : ∀ a b c : Fin 5, a ≠ b → b ≠ c → c ≠ a →
      chi (u a) = chi (u b) → chi (u b) = chi (u c) → False := by
    intro a b c hab hbc hca h1 h2
    let w : ClosedWalk (DoubleMycGraph (cycleGraph 3 (by omega)) 1 1) 3 (by omega) := {
      vert := fun
        | ⟨0, _⟩ => u a
        | ⟨1, _⟩ => u b
        | ⟨2, _⟩ => u c
      step := fun ⟨i, hi⟩ => by
        match i, hi with
        | 0, _ => exact hadj a b hab
        | 1, _ => exact hadj b c hbc
        | 2, h2 =>
          have hnx : nextIdx (show 0 < 3 by omega) ⟨2, h2⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [nextIdx])
          rw [hnx]; exact hadj c a hca
    }
    have hmc : monoCount chi w = 1 := hchi w
    have h3 : monoCount chi w = 3 := by
      unfold monoCount
      simp [countUpTo, nextIdx, w, h1, h2]
    omega
  -- 5-vertex pigeonhole on Bool: among u 0..u 4, at least 3 have the same color!
  cases h0 : chi (u 0) <;> cases h1 : chi (u 1) <;> cases h2 : chi (u 2) <;>
  cases h3 : chi (u 3) <;> cases h4 : chi (u 4)
  all_goals (
    first
    | exact htri 0 1 2 (by decide) (by decide) (by decide) (h0.trans h1.symm) (h1.trans h2.symm)
    | exact htri 0 1 3 (by decide) (by decide) (by decide) (h0.trans h1.symm) (h1.trans h3.symm)
    | exact htri 0 1 4 (by decide) (by decide) (by decide) (h0.trans h1.symm) (h1.trans h4.symm)
    | exact htri 0 2 3 (by decide) (by decide) (by decide) (h0.trans h2.symm) (h2.trans h3.symm)
    | exact htri 0 2 4 (by decide) (by decide) (by decide) (h0.trans h2.symm) (h2.trans h4.symm)
    | exact htri 0 3 4 (by decide) (by decide) (by decide) (h0.trans h3.symm) (h3.trans h4.symm)
    | exact htri 1 2 3 (by decide) (by decide) (by decide) (h1.trans h2.symm) (h2.trans h3.symm)
    | exact htri 1 2 4 (by decide) (by decide) (by decide) (h1.trans h2.symm) (h2.trans h4.symm)
    | exact htri 1 3 4 (by decide) (by decide) (by decide) (h1.trans h3.symm) (h3.trans h4.symm)
    | exact htri 2 3 4 (by decide) (by decide) (by decide) (h2.trans h3.symm) (h3.trans h4.symm)
  )

/-- Helper: given any `1`-mono-`2`-coloring `chi` of `M_r(H)` at length `2r+1` with `chi none = false`,
    define `f x = xor (chi x) ((r - mycLevel x) % 2 == 1)`.
    Then for any two paths `x, y : Nat → V` of length `r-1` in `H` with `H.adj (x 0) (y 0)`,
    the two-leg Type II walk through `ω₂` yields:
      `countUpTo r (L_j != L_{j+1}) + [L_0 = R_0] + countUpTo r (R_j != R_{j+1}) = 1`. -/
private theorem apex_two_leg_sum {V : Type} {H : SimpleGraph V} {r : Nat} (hr : 1 ≤ r)
    (chi : MycVert V r → Bool) (hchi_apex : chi none = false)
    (hchi : ∀ w : ClosedWalk (GenMycielskian H r) (2 * r + 1) (by omega), IsOneMono chi w)
    (x y : Nat → V)
    (hx : ∀ j, j + 1 < r → H.adj (x j) (x (j + 1)))
    (hy : ∀ j, j + 1 < r → H.adj (y j) (y (j + 1)))
    (hbot : H.adj (x 0) (y 0)) :
    let f : MycVert V r → Bool := fun z => xor (chi z) ((r - mycLevel z) % 2 == 1)
    let fL : Nat → Bool := fun j => if h : j < r then f (some (x j, ⟨j, h⟩)) else false
    let fR : Nat → Bool := fun j => if h : j < r then f (some (y j, ⟨j, h⟩)) else false
    countUpTo r (fun j => fL j != fL (j + 1)) +
      (if (fL 0 == fR 0) then 1 else 0) +
      countUpTo r (fun j => fR j != fR (j + 1)) = 1 := by
  intro f fL fR
  let L := 2 * r + 1
  have hL : 0 < L := by omega
  let wVert : Fin L → MycVert V r := fun i =>
    if h0 : i.val = 0 then none
    else if h1 : i.val ≤ r then some (x (r - i.val), ⟨r - i.val, by omega⟩)
    else some (y (i.val - r - 1), ⟨i.val - r - 1, by omega⟩)
  let w : ClosedWalk (GenMycielskian H r) L hL := {
    vert := wVert
    step := fun i => by
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · have hnx : (nextIdx hL i).val = 1 := by
          simp only [nextIdx, h0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        simp only [wVert, h0, hnx, dite_true, show (1 : Nat) ≠ 0 by omega, dite_false,
          show 1 ≤ r by omega, GenMycielskian]
        show (r - 1) + 1 = r; omega
      · by_cases hlt : i.val < r
        · have hnx : (nextIdx hL i).val = i.val + 1 := by
            simp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega)
          simp only [wVert, h0, hnx, show i.val + 1 ≠ 0 by omega, show i.val ≤ r by omega,
            show i.val + 1 ≤ r by omega, dite_false, dite_true, GenMycielskian]
          refine ⟨H.symm ?_, Or.inr (Or.inr (show (r - (i.val + 1)) + 1 = r - i.val by omega))⟩
          have hsub : r - (i.val + 1) + 1 = r - i.val := by omega
          rw [← hsub]
          exact hx (r - (i.val + 1)) (by omega)
        · by_cases heq : i.val = r
          · have hnx : (nextIdx hL i).val = r + 1 := by
              simp only [nextIdx, heq]; exact Nat.mod_eq_of_lt (by omega)
            simp only [wVert, heq, hnx, show r ≠ 0 by omega, show r ≤ r by omega,
              show r + 1 ≠ 0 by omega, show ¬ (r + 1 ≤ r) by omega, dite_false, dite_true,
              Nat.sub_self, show r + 1 - r - 1 = 0 by omega, GenMycielskian]
            exact ⟨hbot, Or.inl ⟨rfl, rfl⟩⟩
          · by_cases hlast : i.val < 2 * r
            · have hnx : (nextIdx hL i).val = i.val + 1 := by
                simp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega)
              simp only [wVert, h0, hnx, show i.val + 1 ≠ 0 by omega, show ¬ (i.val ≤ r) by omega,
                show ¬ (i.val + 1 ≤ r) by omega, dite_false, GenMycielskian]
              refine ⟨?_, Or.inr (Or.inl (show (i.val - r - 1) + 1 = i.val + 1 - r - 1 by omega))⟩
              have hsub : i.val + 1 - r - 1 = (i.val - r - 1) + 1 := by omega
              rw [hsub]
              exact hy (i.val - r - 1) (by omega)
            · have hi2r : i.val = 2 * r := by omega
              have hnx : (nextIdx hL i).val = 0 := by
                simp only [nextIdx, hi2r]; exact Nat.mod_self L
              simp only [wVert, hi2r, hnx, show 2 * r ≠ 0 by omega, show ¬ (2 * r ≤ r) by omega,
                dite_false, dite_true, GenMycielskian]
              show (2 * r - r - 1) + 1 = r; omega
  }
  have hmc : monoCount chi w = 1 := hchi w
  -- Helper: chi step iff f != f on adjacent levels
  have hchi_step : ∀ u v : MycVert V r,
      mycLevel u + 1 = mycLevel v ∨ mycLevel v + 1 = mycLevel u →
      (chi u == chi v) = (f u != f v) := by
    intro u v hdiff
    dsimp only [f]
    have hpar : ((r - mycLevel u) % 2 == 1) = !((r - mycLevel v) % 2 == 1) := by
      have hu := mycLevel_le_r u; have hv := mycLevel_le_r v
      rcases hdiff with h | h
      · by_cases h1 : (r - mycLevel u) % 2 = 0
        · have h2 : (r - mycLevel v) % 2 = 1 := by omega
          simp [h1, h2]
        · have h1' : (r - mycLevel u) % 2 = 1 := by omega
          have h2 : (r - mycLevel v) % 2 = 0 := by omega
          simp [h1', h2]
      · by_cases h1 : (r - mycLevel u) % 2 = 0
        · have h2 : (r - mycLevel v) % 2 = 1 := by omega
          simp [h1, h2]
        · have h1' : (r - mycLevel u) % 2 = 1 := by omega
          have h2 : (r - mycLevel v) % 2 = 0 := by omega
          simp [h1', h2]
    rw [hpar]
    cases chi u <;> cases chi v <;> cases ((r - mycLevel v) % 2 == 1) <;> rfl
  have hchi_bot : ∀ u v : MycVert V r,
      mycLevel u = 0 → mycLevel v = 0 → (chi u == chi v) = (f u == f v) := by
    intro u v hu hv
    dsimp only [f]; rw [hu, hv]
    cases chi u <;> cases chi v <;> cases ((r - 0) % 2 == 1) <;> rfl
  have hf_apex : f none = false := by
    simp [f, hchi_apex, mycLevel]
  -- Split `monoCount chi w = countUpTo r + (edge r) + countUpTo r`
  let pred : Nat → Bool := fun i =>
    if h : i < L then chi (w.vert ⟨i, h⟩) == chi (w.vert (nextIdx hL ⟨i, h⟩)) else false
  have hmc' : countUpTo L pred = 1 := hmc
  have hs1 : countUpTo L pred = countUpTo r pred + countUpTo (1 + r) (fun j => pred (r + j)) := by
    have hEq : r + (1 + r) = L := by omega
    have h := countUpTo_split' r (1 + r) pred
    rw [hEq] at h; exact h
  have hs2 : countUpTo (1 + r) (fun j => pred (r + j)) =
      (if pred r then 1 else 0) + countUpTo r (fun j => pred (r + 1 + j)) := by
    have h := countUpTo_split' 1 r (fun j => pred (r + j))
    simp only [countUpTo, Nat.zero_add, Nat.add_zero] at h
    rw [h]; congr 1; apply countUpTo_congr; intro j _; congr 1; omega
  -- Left leg: reverse indices `i = r - 1 - j`
  have hleft : countUpTo r pred = countUpTo r (fun j => fL j != fL (j + 1)) := by
    have hrev : ∀ (n : Nat) (g : Nat → Bool), countUpTo n g = countUpTo n (fun j => g (n - 1 - j)) := by
      intro n g
      induction n with
      | zero => rfl
      | succ n ih =>
        have hs := countUpTo_split' 1 n (fun j => g (n - j))
        have h1n : 1 + n = n + 1 := by omega
        rw [h1n] at hs
        have hcongr1 : countUpTo (n + 1) (fun j => g (n + 1 - 1 - j)) = countUpTo (n + 1) (fun j => g (n - j)) := by
          apply countUpTo_congr; intro i _; congr 1
        have hcongr2 : countUpTo n (fun i => g (n - (1 + i))) = countUpTo n (fun j => g (n - 1 - j)) := by
          apply countUpTo_congr; intro i _; congr 1; omega
        rw [hcongr1, hs, hcongr2, countUpTo, ← ih]
        simp only [countUpTo, Nat.zero_add, Nat.sub_zero]
        exact Nat.add_comm _ _
    rw [hrev r pred]
    apply countUpTo_congr
    intro j hj
    have h1 : r - 1 - j < L := by omega
    simp only [pred, h1, dite_true]
    have hnx : nextIdx hL ⟨r - 1 - j, h1⟩ = ⟨r - j, by omega⟩ := by
      apply Fin.ext; simp only [nextIdx]; rw [show r - 1 - j + 1 = r - j by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hnx]
    have hlv1 : mycLevel (w.vert ⟨r - 1 - j, h1⟩) = j + 1 := by
      dsimp only [w, wVert]
      by_cases hjr : j + 1 = r
      · have hz : r - 1 - j = 0 := by omega
        simp [hz, mycLevel, hjr]
      · have hnz : r - 1 - j ≠ 0 := by omega
        have hle : r - 1 - j ≤ r := by omega
        simp [hnz, hle, mycLevel]; omega
    have hlv2 : mycLevel (w.vert ⟨r - j, by omega⟩) = j := by
      dsimp only [w, wVert]
      have hnz : r - j ≠ 0 := by omega
      have hle : r - j ≤ r := by omega
      simp [hnz, hle, mycLevel]; omega
    rw [hchi_step _ _ (Or.inr (by omega))]
    have hf1 : f (w.vert ⟨r - 1 - j, h1⟩) = fL (j + 1) := by
      dsimp only [w, wVert, fL]
      by_cases hjr : j + 1 < r
      · have hnz : r - 1 - j ≠ 0 := by omega
        have hle : r - 1 - j ≤ r := by omega
        simp only [hnz, hle, hjr, dite_false, dite_true]
        exact congrArg f (congrArg Option.some (Prod.ext (congrArg x (by omega)) (Fin.ext (show r - (r - 1 - j) = j + 1 by omega))))
      · have hz : r - 1 - j = 0 := by omega
        simp only [hz, hjr, dite_true, dite_false, hf_apex]
    have hf2 : f (w.vert ⟨r - j, by omega⟩) = fL j := by
      dsimp only [w, wVert, fL]
      have hnz : r - j ≠ 0 := by omega
      have hle : r - j ≤ r := by omega
      simp only [hnz, hle, hj, dite_false, dite_true]
      exact congrArg f (congrArg Option.some (Prod.ext (congrArg x (by omega)) (Fin.ext (show r - (r - j) = j by omega))))
    rw [hf1, hf2]
    cases fL (j + 1) <;> cases fL j <;> rfl
  -- Bottom edge: `pred r`
  have hbot_eq : pred r = (fL 0 == fR 0) := by
    have hrL : r < L := by omega
    simp only [pred, hrL, dite_true]
    have hnx : nextIdx hL ⟨r, hrL⟩ = ⟨r + 1, by omega⟩ := by
      apply Fin.ext; simp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega)
    rw [hnx]
    have hlv1 : mycLevel (w.vert ⟨r, hrL⟩) = 0 := by
      dsimp only [w, wVert]
      simp [show r ≠ 0 by omega, mycLevel]
    have hlv2 : mycLevel (w.vert ⟨r + 1, by omega⟩) = 0 := by
      dsimp only [w, wVert]
      simp [show ¬ (r + 1 ≤ r) by omega, mycLevel]
    rw [hchi_bot _ _ hlv1 hlv2]
    have hf1 : f (w.vert ⟨r, hrL⟩) = fL 0 := by
      dsimp only [w, wVert, fL]
      simp [show r ≠ 0 by omega]
    have hf2 : f (w.vert ⟨r + 1, by omega⟩) = fR 0 := by
      dsimp only [w, wVert, fR]
      simp only [show r + 1 ≠ 0 by omega, show ¬ (r + 1 ≤ r) by omega, show 0 < r by omega, dite_false, dite_true]
      exact congrArg f (congrArg Option.some (Prod.ext (congrArg y (by omega)) (Fin.ext (show r + 1 - r - 1 = 0 by omega))))
    rw [hf1, hf2]
  -- Right leg: `j = 0..r-1`
  have hright : countUpTo r (fun j => pred (r + 1 + j)) = countUpTo r (fun j => fR j != fR (j + 1)) := by
    apply countUpTo_congr
    intro j hj
    have h1 : r + 1 + j < L := by omega
    simp only [pred, h1, dite_true]
    have hlv1 : mycLevel (w.vert ⟨r + 1 + j, h1⟩) = j := by
      dsimp only [w, wVert]
      simp [show ¬ (r + 1 + j ≤ r) by omega, mycLevel]; omega
    have hf1 : f (w.vert ⟨r + 1 + j, h1⟩) = fR j := by
      dsimp only [w, wVert, fR]
      simp only [show r + 1 + j ≠ 0 by omega, show ¬ (r + 1 + j ≤ r) by omega, hj, dite_false, dite_true]
      exact congrArg f (congrArg Option.some (Prod.ext (congrArg y (by omega)) (Fin.ext (show r + 1 + j - r - 1 = j by omega))))
    by_cases hjr : j + 1 < r
    · have hnx : nextIdx hL ⟨r + 1 + j, h1⟩ = ⟨r + 1 + j + 1, by omega⟩ := by
        apply Fin.ext; simp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega)
      rw [hnx]
      have hlv2 : mycLevel (w.vert ⟨r + 1 + j + 1, by omega⟩) = j + 1 := by
        dsimp only [w, wVert]
        simp [show ¬ (r + 1 + j + 1 ≤ r) by omega, mycLevel]; omega
      rw [hchi_step _ _ (Or.inl (by omega))]
      have hf2 : f (w.vert ⟨r + 1 + j + 1, by omega⟩) = fR (j + 1) := by
        dsimp only [w, wVert, fR]
        simp only [show r + 1 + j + 1 ≠ 0 by omega, show ¬ (r + 1 + j + 1 ≤ r) by omega, hjr, dite_false, dite_true]
        exact congrArg f (congrArg Option.some (Prod.ext (congrArg y (by omega)) (Fin.ext (show r + 1 + j + 1 - r - 1 = j + 1 by omega))))
      rw [hf1, hf2]
    · have hnx : nextIdx hL ⟨r + 1 + j, h1⟩ = ⟨0, hL⟩ := by
        apply Fin.ext; simp only [nextIdx]; rw [show r + 1 + j + 1 = L by omega, Nat.mod_self]
      rw [hnx]
      have hlv2 : mycLevel (w.vert ⟨0, hL⟩) = j + 1 := by
        dsimp only [w, wVert]; simp [mycLevel]; omega
      rw [hchi_step _ _ (Or.inl (by omega))]
      have hf2 : f (w.vert ⟨0, hL⟩) = fR (j + 1) := by
        dsimp only [w, wVert, fR]; simp only [hjr, dite_true, dite_false, hf_apex]
      rw [hf1, hf2]
  rw [hs1, hs2, hleft, hbot_eq, hright] at hmc'
  omega

/-- Consequence 1: `S = {x : f(x,0) = true}` is an independent set in `H`. -/
private theorem level0_indep {V : Type} {H : SimpleGraph V} {r : Nat} (hr : 1 ≤ r)
    (chi : MycVert V r → Bool) (hchi_apex : chi none = false)
    (hchi : ∀ w : ClosedWalk (GenMycielskian H r) (2 * r + 1) (by omega), IsOneMono chi w)
    (u v : V) (hadj : H.adj u v) :
    let f : MycVert V r → Bool := fun z => xor (chi z) ((r - mycLevel z) % 2 == 1)
    ¬ (f (some (u, ⟨0, hr⟩)) = true ∧ f (some (v, ⟨0, hr⟩)) = true) := by
  intro f ⟨hu, hv⟩
  let x : Nat → V := fun j => if j % 2 = 0 then u else v
  let y : Nat → V := fun j => if j % 2 = 0 then v else u
  have hx : ∀ j, j + 1 < r → H.adj (x j) (x (j + 1)) := by
    intro j _; dsimp only [x]
    by_cases h : j % 2 = 0
    · have h' : ¬ ((j + 1) % 2 = 0) := by omega
      simp [h, h', hadj]
    · have h' : (j + 1) % 2 = 0 := by omega
      simp [h, h', H.symm hadj]
  have hy : ∀ j, j + 1 < r → H.adj (y j) (y (j + 1)) := by
    intro j _; dsimp only [y]
    by_cases h : j % 2 = 0
    · have h' : ¬ ((j + 1) % 2 = 0) := by omega
      simp [h, h', H.symm hadj]
    · have h' : (j + 1) % 2 = 0 := by omega
      simp [h, h', hadj]
  have hsum := apex_two_leg_sum hr chi hchi_apex hchi x y hx hy (by simpa [x, y] using hadj)
  dsimp only at hsum
  let fL : Nat → Bool := fun j => if h : j < r then f (some (x j, ⟨j, h⟩)) else false
  let fR : Nat → Bool := fun j => if h : j < r then f (some (y j, ⟨j, h⟩)) else false
  have hL0 : fL 0 = true := by simp only [fL, show 0 < r by omega, dite_true, x, Nat.zero_mod, ite_true]; exact hu
  have hR0 : fR 0 = true := by simp only [fR, show 0 < r by omega, dite_true, y, Nat.zero_mod, ite_true]; exact hv
  have hLr : fL r = false := by simp [fL]
  have hRr : fR r = false := by simp [fR]
  have hgeL := exists_transition_pos r fL 0 (Nat.zero_le r) (by rw [hL0, hLr]; decide)
  have hgeR := exists_transition_pos r fR 0 (Nat.zero_le r) (by rw [hR0, hRr]; decide)
  change countUpTo r (fun j => fL j != fL (j + 1)) +
    (if (fL 0 == fR 0) then 1 else 0) +
    countUpTo r (fun j => fR j != fR (j + 1)) = 1 at hsum
  rw [hL0, hR0] at hsum
  simp only [beq_self_eq_true, ite_true] at hsum
  omega

/-- Consequence 2: If `f(x 0, 0) = false` and `x 0` has a neighbor `y₀` in `H`,
    then `f(x j, j) = false` for ALL `0 ≤ j < r`! -/
private theorem zero_start_leg_all_zero {V : Type} {H : SimpleGraph V} {r : Nat} (hr : 1 ≤ r)
    (chi : MycVert V r → Bool) (hchi_apex : chi none = false)
    (hchi : ∀ w : ClosedWalk (GenMycielskian H r) (2 * r + 1) (by omega), IsOneMono chi w)
    (x : Nat → V) (y₀ : V)
    (hx : ∀ j, j + 1 < r → H.adj (x j) (x (j + 1)))
    (hbot : H.adj (x 0) y₀)
    (hf0 : (xor (chi (some (x 0, ⟨0, hr⟩))) ((r - 0) % 2 == 1)) = false) :
    ∀ j (hj : j < r), xor (chi (some (x j, ⟨j, hj⟩))) ((r - j) % 2 == 1) = false := by
  let f : MycVert V r → Bool := fun z => xor (chi z) ((r - mycLevel z) % 2 == 1)
  let y : Nat → V := fun j => if j % 2 = 0 then y₀ else x 0
  have hy : ∀ j, j + 1 < r → H.adj (y j) (y (j + 1)) := by
    intro j _; dsimp only [y]
    by_cases h : j % 2 = 0
    · have h' : ¬ ((j + 1) % 2 = 0) := by omega
      simp [h, h', H.symm hbot]
    · have h' : (j + 1) % 2 = 0 := by omega
      simp [h, h', hbot]
  have hsum := apex_two_leg_sum hr chi hchi_apex hchi x y hx hy (by simpa [y] using hbot)
  dsimp only at hsum
  let fL : Nat → Bool := fun j => if h : j < r then f (some (x j, ⟨j, h⟩)) else false
  let fR : Nat → Bool := fun j => if h : j < r then f (some (y j, ⟨j, h⟩)) else false
  change countUpTo r (fun j => fL j != fL (j + 1)) +
    (if (fL 0 == fR 0) then 1 else 0) +
    countUpTo r (fun j => fR j != fR (j + 1)) = 1 at hsum
  have hL0 : fL 0 = false := by simp only [fL, f, show 0 < r by omega, dite_true, mycLevel]; exact hf0
  have hRr : fR r = false := by simp [fR]
  have hLzero : countUpTo r (fun j => fL j != fL (j + 1)) = 0 := by
    cases hR0 : fR 0
    · rw [hL0, hR0] at hsum; simp at hsum; omega
    · have hgeR := exists_transition_pos r fR 0 (Nat.zero_le r) (by rw [hR0, hRr]; decide)
      omega
  intro j hj
  have hEq := eq_of_zero_transitions r fL hLzero j (by omega)
  have hLr : fL r = false := by simp [fL]
  rw [hLr] at hEq
  simpa [fL, f, hj, mycLevel] using hEq

/-- Helper: in `C_{2r+1}`, consecutive shifted vertices `v(t) = (v₀ + 1 + t) % (2r+1)` are adjacent. -/
private theorem cycle_shift_adj {m : Nat} (hm : 3 ≤ m) (v₀ t : Nat) :
    (cycleGraph m hm).adj ⟨(v₀ + 1 + t) % m, Nat.mod_lt _ (by omega)⟩
      ⟨(v₀ + 1 + (t + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
  left
  dsimp only
  rw [Nat.add_mod ((v₀ + 1 + t) % m) 1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- Helper: wraparound adjacency `(v₀ + 1 + 2r) % (2r+1) = v₀` to `(v₀ + 1) % (2r+1)`. -/
private theorem cycle_shift_wrap_adj {r : Nat} (hr : 1 ≤ r) (v₀ : Nat) :
    (cycleGraph (2 * r + 1) (by omega)).adj
      ⟨(v₀ + 1 + 2 * r) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩
      ⟨(v₀ + 1 + 0) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩ := by
  left
  dsimp only
  rw [Nat.add_mod ((v₀ + 1 + 2 * r) % (2 * r + 1)) 1, Nat.mod_mod, ← Nat.add_mod]
  have hsum : v₀ + 1 + 2 * r + 1 = (v₀ + 1 + 0) + (2 * r + 1) := by omega
  rw [hsum, Nat.add_mod_right]

/-- **Theorem 2b (Critical-Boundary Necessity)**:
    For all `r ≥ 1` and `r ≤ r₁ ≤ 2r - 1`, `M_r(M_{r₁}(C_{2r+1}))` is NOT `1`-mono-`2`-colorable
    at length `2r + 1`. -/
theorem critical_double_necessary (r r₁ : Nat) (hr : 1 ≤ r) (hlo : r ≤ r₁) (hhi : r₁ ≤ 2 * r - 1) :
    ¬ IsOneMonoAt (DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) r₁ r) (2 * r + 1) (by omega) := by
  by_cases hr1 : r = 1
  · subst hr1
    have hr1_eq : r₁ = 1 := by omega
    subst hr1_eq
    exact critical_double_not_one_mono_r1
  have hr2 : 2 ≤ r := by omega
  rintro ⟨chi₀, hchi₀⟩
  -- Normalize so `chi none = false`
  let chi : DoubleMyc (Fin (2 * r + 1)) r₁ r → Bool :=
    if chi₀ none then (fun x => !chi₀ x) else chi₀
  have hchi_apex : chi none = false := by
    dsimp only [chi]; cases h : chi₀ none <;> simp [h]
  have hchi : ∀ w : ClosedWalk (DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) r₁ r) (2 * r + 1) (by omega),
      IsOneMono chi w := by
    intro w; dsimp only [chi]; cases chi₀ none
    · exact hchi₀ w
    · simp only [ite_true]; unfold IsOneMono; rw [monoCount_not]; exact hchi₀ w
  let H := GenMycielskian (cycleGraph (2 * r + 1) (by omega)) r₁
  let m := 2 * r + 1
  have hm : 0 < m := by omega
  let f : DoubleMyc (Fin m) r₁ r → Bool := fun z => xor (chi z) ((r - mycLevel z) % 2 == 1)
  have hchi_step : ∀ u v : DoubleMyc (Fin m) r₁ r,
      mycLevel u + 1 = mycLevel v ∨ mycLevel v + 1 = mycLevel u →
      (chi u == chi v) = (f u != f v) := by
    intro u v hdiff
    dsimp only [f]
    have hpar : ((r - mycLevel u) % 2 == 1) = !((r - mycLevel v) % 2 == 1) := by
      have hu := mycLevel_le_r u; have hv := mycLevel_le_r v
      rcases hdiff with h | h
      · by_cases h1 : (r - mycLevel u) % 2 = 0
        · have h2 : (r - mycLevel v) % 2 = 1 := by omega
          simp [h1, h2]
        · have h1' : (r - mycLevel u) % 2 = 1 := by omega
          have h2 : (r - mycLevel v) % 2 = 0 := by omega
          simp [h1', h2]
      · by_cases h1 : (r - mycLevel u) % 2 = 0
        · have h2 : (r - mycLevel v) % 2 = 1 := by omega
          simp [h1, h2]
        · have h1' : (r - mycLevel u) % 2 = 1 := by omega
          have h2 : (r - mycLevel v) % 2 = 0 := by omega
          simp [h1', h2]
    rw [hpar]
    cases chi u <;> cases chi v <;> cases ((r - mycLevel v) % 2 == 1) <;> rfl
  have hchi_bot : ∀ u v : DoubleMyc (Fin m) r₁ r,
      mycLevel u = 0 → mycLevel v = 0 → (chi u == chi v) = (f u == f v) := by
    intro u v hu hv
    dsimp only [f]; rw [hu, hv]
    cases chi u <;> cases chi v <;> cases ((r - 0) % 2 == 1) <;> rfl
  -- Step 1: Base cycle `C_0` has a monochromatic edge `(v₀, v₀ + 1)` with `f = false` on both endpoints!
  let baseV : Fin m → DoubleMyc (Fin m) r₁ r :=
    fun v => some (some (v, ⟨0, by omega⟩), ⟨0, hr⟩)
  let wBase : ClosedWalk (DoubleMycGraph (cycleGraph m (by omega)) r₁ r) m hm := {
    vert := baseV
    step := fun i => ⟨⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
  }
  have hbase_mc : monoCount chi wBase = 1 := hchi wBase
  -- Extract an index `i₀ < m` where `chi (baseV i₀) == chi (baseV (nextIdx i₀))` is true
  have hex_mono : ∃ i₀ : Fin m, (chi (baseV i₀) == chi (baseV (nextIdx hm i₀))) = true := by
    have hpos : ∃ j, j < m ∧
        (if h : j < m then chi (baseV ⟨j, h⟩) == chi (baseV (nextIdx hm ⟨j, h⟩)) else false) = true := by
      have hne0 : countUpTo m (fun j =>
          if h : j < m then chi (baseV ⟨j, h⟩) == chi (baseV (nextIdx hm ⟨j, h⟩)) else false) ≠ 0 := by
        rw [show countUpTo m _ = monoCount chi wBase from rfl, hbase_mc]; decide
      -- General fact: countUpTo n g ≠ 0 → ∃ j < n, g j = true
      have haux : ∀ (n : Nat) (g : Nat → Bool), countUpTo n g ≠ 0 → ∃ j, j < n ∧ g j = true := by
        intro n g
        induction n with
        | zero => intro h; exact False.elim (h rfl)
        | succ n ih =>
          intro hne
          simp only [countUpTo] at hne
          cases hgn : g n
          · rw [hgn] at hne; simp at hne
            obtain ⟨j, hj, hgj⟩ := ih hne
            exact ⟨j, by omega, hgj⟩
          · exact ⟨n, by omega, hgn⟩
      exact haux m _ hne0
    obtain ⟨j, hj, htr⟩ := hpos
    simp only [hj, dite_true] at htr
    exact ⟨⟨j, hj⟩, htr⟩
  obtain ⟨i₀, hi₀_mono⟩ := hex_mono
  -- Relabel `v(t) = (i₀ + 2 + t) % m` so that `v(2r-1) = i₀` and `v(2r) = nextIdx i₀`!
  let vOf : Nat → Fin m := fun t => ⟨(i₀.val + 2 + t) % m, Nat.mod_lt _ hm⟩
  have hv_2r1 : vOf (2 * r - 1) = i₀ := by
    apply Fin.ext; dsimp only [vOf]
    have hsum : i₀.val + 2 + (2 * r - 1) = i₀.val + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
  have hv_2r : vOf (2 * r) = nextIdx hm i₀ := by
    apply Fin.ext; dsimp only [vOf, nextIdx]
    have hsum : i₀.val + 2 + 2 * r = (i₀.val + 1) + m := by omega
    rw [hsum, Nat.add_mod_right]
  have hf_2r1_2r : f (baseV (vOf (2 * r - 1))) = false ∧ f (baseV (vOf (2 * r))) = false := by
    rw [hv_2r1, hv_2r]
    have hfeq : (f (baseV i₀) == f (baseV (nextIdx hm i₀))) = true := by
      rw [← hchi_bot _ _ rfl rfl]; exact hi₀_mono
    have hind := level0_indep hr chi hchi_apex hchi
      (some (i₀, ⟨0, by omega⟩)) (some (nextIdx hm i₀, ⟨0, by omega⟩))
      ⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
    dsimp only at hind
    cases h1 : f (baseV i₀) <;> cases h2 : f (baseV (nextIdx hm i₀))
    · exact ⟨rfl, rfl⟩
    · simp [h1, h2] at hfeq
    · simp [h1, h2] at hfeq
    · exact False.elim (hind ⟨h1, h2⟩)
  -- Step 2: Peak-forcing lemma! For ANY `aPeak ≤ r` with `aPeak < r₁`,
  -- `f (some (some (vOf (r - 1), ⟨aPeak, _⟩), ⟨r - 1, _⟩)) = true`!
  have hpeak_true : ∀ (aPeak : Nat) (haPeak : aPeak < r₁), aPeak ≤ r →
      f (some (some (vOf (r - 1), ⟨aPeak, haPeak⟩), ⟨r - 1, by omega⟩)) = true := by
    intro aPeak haPeak haLe
    -- Define outer level profile B(t) for 0 ≤ t ≤ 2r:
    --   0..r-1: t; r..2r-2: 2r - 2 - t; 2r-1, 2r: 0
    let B : Nat → Nat := fun t =>
      if t ≤ r - 1 then t else if t ≤ 2 * r - 2 then 2 * r - 2 - t else 0
    -- Define inner level profile A(t) for 0 ≤ t ≤ 2r:
    --   If aPeak = r: A(t) = t + 1 (0..r-1), 2r - 1 - t (r..2r-2), 0 (2r-1, 2r)
    --   If aPeak < r: A(t) = if t ≤ r - 1 then (if t < r - 1 - aPeak then 0 else t - (r - 1 - aPeak))
    --                        else if t ≤ 2r - 2 then (if 2r - 2 - t < r - 1 - aPeak then 0 else (2r - 2 - t) - (r - 1 - aPeak))
    --                        else 0
    let A : Nat → Nat := fun t =>
      if aPeak = r then
        if t ≤ r - 1 then t + 1 else if t ≤ 2 * r - 2 then 2 * r - 1 - t else 0
      else
        if t ≤ r - 1 then
          if t < r - 1 - aPeak then 0 else t - (r - 1 - aPeak)
        else if t ≤ 2 * r - 2 then
          if 2 * r - 2 - t < r - 1 - aPeak then 0 else (2 * r - 2 - t) - (r - 1 - aPeak)
        else 0
    have hBlt : ∀ t, t < m → B t < r := by
      intro t ht; dsimp only [B]
      by_cases c1 : t ≤ r - 1
      · simp [c1]; omega
      · by_cases c2 : t ≤ 2 * r - 2 <;> simp [c1, c2] <;> omega
    have hAlt : ∀ t, t < m → A t < r₁ := by
      intro t ht; dsimp only [A]
      by_cases hEq : aPeak = r
      · simp only [hEq, ite_true]
        by_cases c1 : t ≤ r - 1
        · simp [c1]; omega
        · by_cases c2 : t ≤ 2 * r - 2 <;> simp [c1, c2] <;> omega
      · simp only [hEq, ite_false]
        by_cases c1 : t ≤ r - 1
        · simp only [c1, ite_true]; split <;> omega
        · by_cases c2 : t ≤ 2 * r - 2
          · simp only [c1, c2, ite_false, ite_true]; split <;> omega
          · simp [c1, c2]; omega
    have hBstep : ∀ t, t < m →
        (B t = 0 ∧ B ((t + 1) % m) = 0) ∨ B t + 1 = B ((t + 1) % m) ∨ B ((t + 1) % m) + 1 = B t := by
      intro t ht
      by_cases hwrap : t + 1 < m
      · rw [Nat.mod_eq_of_lt hwrap]; dsimp only [B]
        by_cases h1 : t + 1 ≤ r - 1
        · right; left
          have c1 : t ≤ r - 1 := by omega
          simp [c1, h1]
        · by_cases h2 : t ≤ 2 * r - 3
          · right; right
            by_cases c1 : t ≤ r - 1
            · have c4 : t + 1 ≤ 2 * r - 2 := by omega
              simp [c1, h1, c4]; omega
            · have c3 : t ≤ 2 * r - 2 := by omega
              have c4 : t + 1 ≤ 2 * r - 2 := by omega
              simp [c1, h1, c3, c4]; omega
          · left
            have c1 : ¬ (t ≤ r - 1) := by omega
            have c4 : ¬ (t + 1 ≤ 2 * r - 2) := by omega
            by_cases c3 : t ≤ 2 * r - 2
            · simp [c1, h1, c3, c4]; omega
            · simp [c1, h1, c3, c4]
      · have ht2r : t = 2 * r := by omega
        rw [ht2r, show 2 * r + 1 = m from rfl, Nat.mod_self]
        dsimp only [B]; left
        have h1 : ¬ (2 * r ≤ r - 1) := by omega
        have h2 : ¬ (2 * r ≤ 2 * r - 2) := by omega
        have h3 : 0 ≤ r - 1 := by omega
        simp [h1, h2, h3]
    have hAstep : ∀ t, t < m →
        (A t = 0 ∧ A ((t + 1) % m) = 0) ∨ A t + 1 = A ((t + 1) % m) ∨ A ((t + 1) % m) + 1 = A t := by
      intro t ht
      by_cases hwrap : t + 1 < m
      · rw [Nat.mod_eq_of_lt hwrap]; dsimp only [A]
        by_cases hEq : aPeak = r
        · simp only [hEq, ite_true]
          by_cases h1 : t + 1 ≤ r - 1
          · right; left
            have c1 : t ≤ r - 1 := by omega
            simp [c1, h1]
          · by_cases h2 : t ≤ 2 * r - 2
            · right; right
              by_cases c1 : t ≤ r - 1
              · have c4 : t + 1 ≤ 2 * r - 2 := by omega
                simp [c1, h1, c4]; omega
              · by_cases c4 : t + 1 ≤ 2 * r - 2
                · simp [c1, h1, h2, c4]; omega
                · simp [c1, h1, h2, c4]; omega
            · left
              have c1 : ¬ (t ≤ r - 1) := by omega
              have c4 : ¬ (t + 1 ≤ 2 * r - 2) := by omega
              simp [c1, h1, h2, c4]
        · simp only [hEq, ite_false]
          by_cases h1 : t + 1 ≤ r - 1
          · have c1 : t ≤ r - 1 := by omega
            simp only [c1, h1, ite_true]
            by_cases d2 : t + 1 < r - 1 - aPeak
            · left
              have d1 : t < r - 1 - aPeak := by omega
              simp [d1, d2]
            · by_cases d1 : t < r - 1 - aPeak
              · left
                simp [d1, d2]; omega
              · right; left
                simp [d1, d2]; omega
          · by_cases h2 : t ≤ 2 * r - 3
            · by_cases c1 : t ≤ r - 1
              · have c4 : t + 1 ≤ 2 * r - 2 := by omega
                simp only [c1, h1, c4, ite_true, ite_false]
                by_cases ha0 : aPeak = 0
                · left
                  have d1 : ¬ (t < r - 1 - aPeak) := by omega
                  have d4 : 2 * r - 2 - (t + 1) < r - 1 - aPeak := by omega
                  simp [d1, d4]; omega
                · right; right
                  have d1 : ¬ (t < r - 1 - aPeak) := by omega
                  by_cases d4 : 2 * r - 2 - (t + 1) < r - 1 - aPeak
                  · simp [d1, d4]; omega
                  · simp [d1, d4]; omega
              · have c3 : t ≤ 2 * r - 2 := by omega
                have c4 : t + 1 ≤ 2 * r - 2 := by omega
                simp only [c1, h1, c3, c4, ite_false, ite_true]
                by_cases d3 : 2 * r - 2 - t < r - 1 - aPeak
                · left
                  have d4 : 2 * r - 2 - (t + 1) < r - 1 - aPeak := by omega
                  simp [d3, d4]
                · by_cases heq0 : 2 * r - 2 - t = r - 1 - aPeak
                  · left
                    have d4 : 2 * r - 2 - (t + 1) < r - 1 - aPeak := by omega
                    simp [d3, d4]; omega
                  · right; right
                    by_cases d4 : 2 * r - 2 - (t + 1) < r - 1 - aPeak
                    · simp [d3, d4]; omega
                    · simp [d3, d4]; omega
            · left
              have c1 : ¬ (t ≤ r - 1) := by omega
              have c4 : ¬ (t + 1 ≤ 2 * r - 2) := by omega
              by_cases c3 : t ≤ 2 * r - 2
              · simp only [c1, h1, c3, c4, ite_false, ite_true]
                by_cases d3 : 2 * r - 2 - t < r - 1 - aPeak
                · simp [d3]
                · simp [d3]; omega
              · simp [c1, h1, c3, c4]
      · have ht2r : t = 2 * r := by omega
        rw [ht2r, show 2 * r + 1 = m from rfl, Nat.mod_self]
        dsimp only [A]
        have h1 : ¬ (2 * r ≤ r - 1) := by omega
        have h2 : ¬ (2 * r ≤ 2 * r - 2) := by omega
        have h3 : 0 ≤ r - 1 := by omega
        by_cases hEq : aPeak = r
        · simp [hEq, h1, h2, h3]
        · have h4 : 0 < r - 1 - aPeak ∨ 0 = r - 1 - aPeak := by omega
          rcases h4 with h4 | h4
          · simp [hEq, h1, h2, h3, h4]
          · simp [hEq, h1, h2, h3, ← h4]
    let wPeak : ClosedWalk (DoubleMycGraph (cycleGraph m (by omega)) r₁ r) m hm := {
      vert := fun i => some (some (vOf i.val, ⟨A i.val, hAlt i.val i.isLt⟩), ⟨B i.val, hBlt i.val i.isLt⟩)
      step := fun i => by
        have hi := i.isLt
        have hnx : (nextIdx hm i).val = (i.val + 1) % m := rfl
        have hcadj : (cycleGraph m (by omega)).adj (vOf i.val) (vOf (nextIdx hm i).val) := by
          rw [hnx]
          by_cases hwrap : i.val + 1 < m
          · rw [Nat.mod_eq_of_lt hwrap]
            have h := cycle_shift_adj (show 3 ≤ m by omega) (i₀.val + 1) i.val
            simpa [vOf, Nat.add_assoc] using h
          · have hi2r : i.val = 2 * r := by omega
            rw [hi2r, show 2 * r + 1 = m from rfl, Nat.mod_self]
            have h := cycle_shift_wrap_adj hr (i₀.val + 1)
            simpa [vOf, Nat.add_assoc] using h
        refine ⟨⟨hcadj, ?_⟩, ?_⟩
        · simpa [hnx] using hAstep i.val hi
        · simpa [hnx] using hBstep i.val hi
    }
    have hmc_peak : monoCount chi wPeak = 1 := hchi wPeak
    let pP : Nat → Bool := fun t =>
      if h : t < m then chi (wPeak.vert ⟨t, h⟩) == chi (wPeak.vert (nextIdx hm ⟨t, h⟩)) else false
    -- Edge `2r - 1` is monochromatic!
    have hp_2r1 : pP (2 * r - 1) = true := by
      have hlt : 2 * r - 1 < m := by omega
      simp only [pP, hlt, dite_true]
      have hnx : nextIdx hm ⟨2 * r - 1, hlt⟩ = ⟨2 * r, by omega⟩ := by
        apply Fin.ext; simp only [nextIdx]; rw [show 2 * r - 1 + 1 = 2 * r by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hnx]
      have hA_zero : ∀ t, 2 * r - 1 ≤ t → A t = 0 := by
        intro t ht; dsimp only [A]
        have c1 : ¬ (t ≤ r - 1) := by omega
        have c2 : ¬ (t ≤ 2 * r - 2) := by omega
        by_cases hEq : aPeak = r <;> simp [hEq, c1, c2]
      have hB_zero : ∀ t, 2 * r - 1 ≤ t → B t = 0 := by
        intro t ht; dsimp only [B]
        have c1 : ¬ (t ≤ r - 1) := by omega
        have c2 : ¬ (t ≤ 2 * r - 2) := by omega
        simp [c1, c2]
      have hw1 : wPeak.vert ⟨2 * r - 1, hlt⟩ = baseV (vOf (2 * r - 1)) := by
        dsimp only [wPeak, baseV]
        exact congrArg Option.some (Prod.ext
          (congrArg Option.some (Prod.ext rfl (Fin.ext (hA_zero (2 * r - 1) (Nat.le_refl _)))))
          (Fin.ext (hB_zero (2 * r - 1) (Nat.le_refl _))))
      have hw2 : wPeak.vert ⟨2 * r, by omega⟩ = baseV (vOf (2 * r)) := by
        dsimp only [wPeak, baseV]
        exact congrArg Option.some (Prod.ext
          (congrArg Option.some (Prod.ext rfl (Fin.ext (hA_zero (2 * r) (by omega)))))
          (Fin.ext (hB_zero (2 * r) (by omega))))
      rw [hw1, hw2, hchi_bot _ _ rfl rfl, hf_2r1_2r.1, hf_2r1_2r.2]; rfl
    -- Since `countUpTo m pP = 1` and `pP (2r-1) = true`, every other `j < m` has `pP j = false`!
    have hp_other : ∀ j, j < m → j ≠ 2 * r - 1 → pP j = false := by
      intro j hj hne
      cases htr : pP j
      · rfl
      · -- Two distinct indices `j` and `2r-1` have `pP = true`, so `countUpTo m pP ≥ 2`!
        have hge2 : ∀ (n : Nat) (g : Nat → Bool) (a b : Nat),
            a < n → b < n → a ≠ b → g a = true → g b = true → 2 ≤ countUpTo n g := by
          intro n g
          induction n with
          | zero => intro a b ha; omega
          | succ n ih =>
            intro a b ha hb hab hga hgb
            simp only [countUpTo]
            have hge1 : ∀ (k : Nat) (h : Nat → Bool) (c : Nat), c < k → h c = true → 1 ≤ countUpTo k h := by
              intro k h; induction k with
              | zero => intro c hc; omega
              | succ k ihk =>
                intro c hc hhc; simp only [countUpTo]
                by_cases hck : c = k
                · rw [← hck, hhc]; simp
                · have := ihk c (by omega) hhc; omega
            by_cases han : a = n
            · rw [han] at hga; rw [hga]; simp only [ite_true]
              have := hge1 n g b (by omega) hgb; omega
            · by_cases hbn : b = n
              · rw [hbn] at hgb; rw [hgb]; simp only [ite_true]
                have := hge1 n g a (by omega) hga; omega
              · have := ih a b (by omega) (by omega) hab hga hgb; omega
        have h2 := hge2 m pP j (2 * r - 1) hj (by omega) hne htr hp_2r1
        change countUpTo m pP = 1 at hmc_peak
        omega
    -- Edge `2r → 0` is non-mono, so `f (wPeak.vert 0) = true`!
    have hf_w0 : f (wPeak.vert ⟨0, hm⟩) = true := by
      have hp2r := hp_other (2 * r) (by omega) (by omega)
      simp only [pP, show 2 * r < m by omega, dite_true] at hp2r
      have hnx : nextIdx hm ⟨2 * r, by omega⟩ = ⟨0, hm⟩ := by
        apply Fin.ext; simp only [nextIdx]; exact Nat.mod_self m
      rw [hnx] at hp2r
      have hlv2r : mycLevel (wPeak.vert ⟨2 * r, by omega⟩) = 0 := by
        dsimp only [wPeak, mycLevel, B]
        have c1 : ¬ (2 * r ≤ r - 1) := by omega
        have c2 : ¬ (2 * r ≤ 2 * r - 2) := by omega
        simp [c1, c2]
      have hlv0 : mycLevel (wPeak.vert ⟨0, hm⟩) = 0 := by
        dsimp only [wPeak, mycLevel, B]; simp [Nat.zero_le]
      rw [hchi_bot _ _ hlv2r hlv0] at hp2r
      have hw2r : wPeak.vert ⟨2 * r, by omega⟩ = baseV (vOf (2 * r)) := by
        dsimp only [wPeak, baseV]
        have c1 : ¬ (2 * r ≤ r - 1) := by omega
        have c2 : ¬ (2 * r ≤ 2 * r - 2) := by omega
        have hA2r : A (2 * r) = 0 := by dsimp only [A]; by_cases hEq : aPeak = r <;> simp [hEq, c1, c2]
        have hB2r : B (2 * r) = 0 := by dsimp only [B]; simp [c1, c2]
        exact congrArg Option.some (Prod.ext
          (congrArg Option.some (Prod.ext rfl (Fin.ext hA2r)))
          (Fin.ext hB2r))
      rw [hw2r, hf_2r1_2r.2] at hp2r
      cases h0 : f (wPeak.vert ⟨0, hm⟩)
      · rw [h0] at hp2r; cases hp2r
      · rfl
    -- Induction along `t = 0..r-1`: `f (wPeak.vert t) = true`!
    have hf_climb : ∀ t, (ht : t ≤ r - 1) → f (wPeak.vert ⟨t, by omega⟩) = true := by
      intro t ht
      induction t with
      | zero => exact hf_w0
      | succ t ih =>
        have hpt := hp_other t (by omega) (by omega)
        simp only [pP, show t < m by omega, dite_true] at hpt
        have hnx : nextIdx hm ⟨t, by omega⟩ = ⟨t + 1, by omega⟩ := by
          apply Fin.ext; simp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnx] at hpt
        have hlv1 : mycLevel (wPeak.vert ⟨t, by omega⟩) = t := by
          dsimp only [wPeak, mycLevel, B]; simp [show t ≤ r - 1 by omega]
        have hlv2 : mycLevel (wPeak.vert ⟨t + 1, by omega⟩) = t + 1 := by
          dsimp only [wPeak, mycLevel, B]; simp [ht]
        rw [hchi_step _ _ (Or.inl (by omega))] at hpt
        have hprev := ih (by omega)
        rw [hprev] at hpt
        cases hcur : f (wPeak.vert ⟨t + 1, by omega⟩) <;> simp [hcur] at hpt ⊢
    have hres := hf_climb (r - 1) (Nat.le_refl _)
    have hw_peak_eq : wPeak.vert ⟨r - 1, by omega⟩ =
        some (some (vOf (r - 1), ⟨aPeak, haPeak⟩), ⟨r - 1, by omega⟩) := by
      dsimp only [wPeak]
      have hAp : A (r - 1) = aPeak := by
        dsimp only [A]
        by_cases hEq : aPeak = r
        · simp only [hEq, ite_true, Nat.le_refl]; omega
        · simp only [hEq, ite_false, Nat.le_refl, ite_true]
          have hnot : ¬ (r - 1 < r - 1 - aPeak) := by omega
          simp only [hnot, ite_false]; omega
      have hBp : B (r - 1) = r - 1 := by dsimp only [B]; simp
      exact congrArg Option.some (Prod.ext
        (congrArg Option.some (Prod.ext rfl (Fin.ext hAp)))
        (Fin.ext hBp))
    rw [hw_peak_eq] at hres
    exact hres
  -- Step 3: Split on `f (some (none, ⟨0, hr⟩))` (whether inner apex `ω₁` has `f = false` or `f = true`)!
  cases hω1 : f (some (none, ⟨0, hr⟩))
  · -- Case 1: `f (ω₁, 0) = false`
    -- Leg: x(0) = none, x(j) = some (vOf j, r₁ - j) for 1 ≤ j ≤ r - 1
    let xLeg : Nat → MycVert (Fin m) r₁ := fun j =>
      if h0 : j = 0 then none
      else if hlt : j ≤ r - 1 then some (vOf j, ⟨r₁ - j, by omega⟩)
      else none
    have hxLeg : ∀ j, j + 1 < r → H.adj (xLeg j) (xLeg (j + 1)) := by
      intro j hj
      by_cases h0 : j = 0
      · subst h0
        simp only [xLeg, dite_true, show (1 : Nat) ≠ 0 by omega, show 1 ≤ r - 1 by omega,
          dite_false, H, GenMycielskian]
        show (r₁ - 1) + 1 = r₁; omega
      · simp only [xLeg, h0, show j + 1 ≠ 0 by omega, show j ≤ r - 1 by omega,
          show j + 1 ≤ r - 1 by omega, dite_false, dite_true, H, GenMycielskian]
        refine ⟨?_, Or.inr (Or.inr (show (r₁ - (j + 1)) + 1 = r₁ - j by omega))⟩
        have h := cycle_shift_adj (show 3 ≤ m by omega) (i₀.val + 1) j
        simpa [vOf, Nat.add_assoc] using h
    have hbot1 : H.adj (xLeg 0) (some (vOf 0, ⟨r₁ - 1, by omega⟩)) := by
      simp only [xLeg, dite_true, H, GenMycielskian]; show (r₁ - 1) + 1 = r₁; omega
    have hzero := zero_start_leg_all_zero hr chi hchi_apex hchi xLeg
      (some (vOf 0, ⟨r₁ - 1, by omega⟩)) hxLeg hbot1
      (by simpa [xLeg, f, mycLevel] using hω1) (r - 1) (by omega)
    have hxEnd : xLeg (r - 1) = some (vOf (r - 1), ⟨r₁ - (r - 1), by omega⟩) := by
      simp [xLeg, show r - 1 ≠ 0 by omega]
    rw [hxEnd] at hzero
    have htrue := hpeak_true (r₁ - (r - 1)) (by omega) (by omega)
    dsimp only [f, mycLevel] at htrue
    rw [htrue] at hzero; cases hzero
  · -- Case 2: `f (ω₁, 0) = true`
    -- By `level0_indep`, `f ((vOf 0, r₁ - 1), 0) = false`!
    have hf_top0 : f (some (some (vOf 0, ⟨r₁ - 1, by omega⟩), ⟨0, hr⟩)) = false := by
      have hind := level0_indep hr chi hchi_apex hchi
        none (some (vOf 0, ⟨r₁ - 1, by omega⟩)) (show (r₁ - 1) + 1 = r₁ by omega)
      dsimp only at hind
      cases h : f (some (some (vOf 0, ⟨r₁ - 1, by omega⟩), ⟨0, hr⟩))
      · rfl
      · exact False.elim (hind ⟨hω1, h⟩)
    -- Leg: x(j) = some (vOf j, r₁ - 1 - j) for 0 ≤ j ≤ r - 1
    let xLeg : Nat → MycVert (Fin m) r₁ := fun j =>
      if hlt : j ≤ r - 1 then some (vOf j, ⟨r₁ - 1 - j, by omega⟩) else none
    have hxLeg : ∀ j, j + 1 < r → H.adj (xLeg j) (xLeg (j + 1)) := by
      intro j hj
      simp only [xLeg, show j ≤ r - 1 by omega, show j + 1 ≤ r - 1 by omega, dite_true,
        H, GenMycielskian]
      refine ⟨?_, Or.inr (Or.inr (show (r₁ - 1 - (j + 1)) + 1 = r₁ - 1 - j by omega))⟩
      have h := cycle_shift_adj (show 3 ≤ m by omega) (i₀.val + 1) j
      simpa [vOf, Nat.add_assoc] using h
    have hbot2 : H.adj (xLeg 0) none := by
      simp only [xLeg, show 0 ≤ r - 1 by omega, dite_true, H, GenMycielskian]; show (r₁ - 1 - 0) + 1 = r₁; omega
    have hzero := zero_start_leg_all_zero hr chi hchi_apex hchi xLeg none hxLeg hbot2
      (by simpa [xLeg, f, mycLevel] using hf_top0) (r - 1) (by omega)
    have hxEnd : xLeg (r - 1) = some (vOf (r - 1), ⟨r₁ - 1 - (r - 1), by omega⟩) := by
      simp [xLeg]
    rw [hxEnd] at hzero
    have htrue := hpeak_true (r₁ - 1 - (r - 1)) (by omega) (by omega)
    dsimp only [f, mycLevel] at htrue
    rw [htrue] at hzero; cases hzero

end DoubleMycielskian
