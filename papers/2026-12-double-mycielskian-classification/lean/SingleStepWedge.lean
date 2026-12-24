import Statement
import Dichotomy
import SubGirthDouble

/-!
# Single-Step Wedge 2-Coloring on `M_r(C_{2k+1})`

Self-contained `Init`-only proof that `M_r(C_{2k+1})` is `1`-mono-`2`-colorable at
length `min(2k+1, 2r+1)` for all `r, k ≥ 1`, using the exact `singleF` / `singleChi`
formulation that aligns with `staircaseWedgeColor` in Theorem 2a.
-/

namespace DoubleMycielskian

open IteratedMycielskian

/-- The 1D wedge support indicator `singleF r` on `M_r(C_{2r+1})`. -/
def singleF (r : Nat) : MycVert (Fin (2 * r + 1)) r → Bool
  | none => false
  | some (v, b) =>
      decide (b.val ≤ v.val ∧ v.val + b.val + 2 ≤ 2 * r ∧ (v.val - b.val) % 2 = 0)

/-- The 1D wedge 2-coloring `singleChi r` on `M_r(C_{2r+1})`. -/
def singleChi (r : Nat) : MycVert (Fin (2 * r + 1)) r → Bool
  | none => false
  | some (v, b) => xor (singleF r (some (v, b))) ((r - b.val) % 2 == 1)

/-- Monotonicity lemma for any Bool sequence `f : Nat → Bool` with `f r = false`
    and `∀ j < r, f (j + 1) = true → f j = true`:
    the number of transitions `f j != f (j + 1)` on `0..r-1` is `1` if `f 0 = true`, else `0`. -/
theorem monotone_bool_leg_count (r : Nat) (f : Nat → Bool)
    (hfr : f r = false)
    (hmono : ∀ j, j < r → f (j + 1) = true → f j = true) :
    countUpTo r (fun j => f j != f (j + 1)) = if f 0 then 1 else 0 := by
  induction r with
  | zero =>
    simp [countUpTo, hfr]
  | succ k ih =>
    rw [countUpTo]
    by_cases hfk : f k = true
    · -- Since f k = true and f (k+1) = false, all j ≤ k have f j = true!
      have hall : ∀ j, j ≤ k → f j = true := by
        intro j hj
        have hstep : ∀ d, d ≤ k → f (k - d) = true := by
          intro d hd
          induction d with
          | zero => simpa using hfk
          | succ d ihd =>
            have h1 := ihd (by omega)
            have h2 := hmono (k - (d + 1)) (by omega)
            have heq : k - (d + 1) + 1 = k - d := by omega
            rw [heq] at h2
            exact h2 h1
        have := hstep (k - j) (by omega)
        have heq : k - (k - j) = j := by omega
        rw [heq] at this
        exact this
      have h0 : f 0 = true := hall 0 (Nat.zero_le k)
      have hzero : countUpTo k (fun j => f j != f (j + 1)) = 0 := by
        rw [countUpTo_eq_zero_iff]
        intro j hj
        rw [hall j (by omega), hall (j + 1) (by omega)]
        rfl
      rw [hzero, hfk, hfr, h0]
      rfl
    · have hfk_false : f k = false := by cases h : f k <;> simp_all
      have hrec := ih hfk_false (fun j hj => hmono j (by omega))
      rw [hrec, hfk_false, hfr]
      simp

/-- `countUpTo` split (local copy for reuse). -/
private theorem countUpTo_split' (n m : Nat) (p : Nat → Bool) :
    countUpTo (n + m) p = countUpTo n p + countUpTo m (fun i => p (n + i)) := by
  induction m with
  | zero => simp [countUpTo]
  | succ m ih =>
    have h1 : n + (m + 1) = (n + m) + 1 := by omega
    rw [h1, countUpTo, countUpTo, ih]
    omega

/-- Re-indexing `countUpTo L` by a cyclic shift `t₀`. -/
theorem countUpTo_shift_fin (L : Nat) (hL : 0 < L) (t₀ : Fin L) (p : Fin L → Bool) :
    countUpTo L (fun i => if h : i < L then p ⟨i, h⟩ else false) =
    countUpTo L (fun s => if _ : s < L then p (shiftIdx hL t₀ s) else false) := by
  let k := L - t₀.val
  have hk : k + t₀.val = L := by omega
  have hk2 : t₀.val + k = L := by omega
  have h1 := countUpTo_split' k t₀.val (fun s => if _ : s < L then p (shiftIdx hL t₀ s) else false)
  rw [hk] at h1
  have h2 := countUpTo_split' t₀.val k (fun i => if h : i < L then p ⟨i, h⟩ else false)
  rw [hk2] at h2
  rw [h1, h2, Nat.add_comm]
  congr 1
  · apply countUpTo_congr
    intro i hi
    have hlt1 : t₀.val + i < L := by omega
    have hlt2 : i < L := by omega
    simp only [hlt1, hlt2, dite_true]
    congr 1; apply Fin.ext; simp only [shiftIdx]
    exact (Nat.mod_eq_of_lt hlt1).symm
  · apply countUpTo_congr
    intro s hs
    have hlt1 : s < L := by omega
    have hlt2 : k + s < L := by omega
    simp only [hlt1, hlt2, dite_true]
    congr 1; apply Fin.ext; simp only [shiftIdx]
    have hsum : t₀.val + (k + s) = L + s := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hlt1]

/-- General apex-walk theorem for ANY `f : MycVert V r → Bool` on `M_r(H)` such that:
    1. `f none = false`,
    2. `f` is monotone non-increasing along upward edges `b → b + 1`,
    3. `{x | f (some (x, 0)) = true}` is an independent set in `H`.
    Then `χ(x) = xor (f x) ((r - mycLevel x) % 2 == 1)` makes every `(2r+1)`-walk
    visiting the apex `none` have **exactly 1** monochromatic edge! -/
theorem apex_walk_monotone_f_one_mono {V : Type} {H : SimpleGraph V} (r : Nat) (hr : 1 ≤ r)
    (f : MycVert V r → Bool)
    (hf_apex : f none = false)
    (hf_mono : ∀ (x y : V) (b : Fin r) (hb : b.val + 1 < r),
      H.adj x y → f (some (y, ⟨b.val + 1, hb⟩)) = true → f (some (x, b)) = true)
    (hf_indep : ∀ (x y : V), H.adj x y →
      f (some (x, ⟨0, hr⟩)) = true → f (some (y, ⟨0, hr⟩)) = false)
    (w : ClosedWalk (GenMycielskian H r) (2 * r + 1) (by omega))
    (t₀ : Fin (2 * r + 1)) (ht₀ : w.vert t₀ = none) :
    IsOneMono (fun x => xor (f x) ((r - mycLevel x) % 2 == 1)) w := by
  let L := 2 * r + 1
  have hL : 0 < L := by omega
  have hodd : L % 2 = 1 := by omega
  let chi : MycVert V r → Bool := fun x => xor (f x) ((r - mycLevel x) % 2 == 1)
  obtain ⟨i0, hi0_0, hi0_1⟩ := odd_walk_has_level0 hodd w
  -- Distance from t₀ to i0 mod L must be r
  have hdist_eq : (i0.val + L - t₀.val) % L = r := by
    let d := (i0.val + L - t₀.val) % L
    have hd_lt : d < L := Nat.mod_lt _ hL
    have hsh1 : shiftIdx hL t₀ d = i0 := by
      apply Fin.ext; simp only [shiftIdx, d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : t₀.val + (i0.val + L - t₀.val) = i0.val + L := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
    have hdrop_le := mycLevel_diff_le w t₀ d
    rw [ht₀, hsh1] at hdrop_le
    have hml_none : mycLevel (none : MycVert V r) = r := rfl
    rw [hml_none, hi0_0] at hdrop_le
    have hsh2 : shiftIdx hL (nextIdx hL i0) (L - 1 - d) = t₀ := by
      apply Fin.ext; simp only [shiftIdx, nextIdx]
      have h1 : ((i0.val + 1) % L + (L - 1 - d)) % L = (i0.val + 1 + (L - 1 - d)) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have hi0_eq : i0.val = (t₀.val + d) % L := by
        have := congrArg Fin.val hsh1; simpa [shiftIdx] using this.symm
      have hmod3 : ((t₀.val + d) % L + 1 + (L - 1 - d)) % L = (t₀.val + d + 1 + (L - 1 - d)) % L := by
        rw [Nat.add_assoc ((t₀.val + d) % L), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [hi0_eq, hmod3]
      have hsum : t₀.val + d + 1 + (L - 1 - d) = t₀.val + L := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt t₀.isLt]
    have hrise_le := mycLevel_diff_le w (nextIdx hL i0) (L - 1 - d)
    rw [hsh2, ht₀, hml_none, hi0_1] at hrise_le
    omega
  have hshift_i0 : shiftIdx hL t₀ r = i0 := by
    apply Fin.ext; simp only [shiftIdx]
    have : t₀.val + r = t₀.val + ((i0.val + L - t₀.val) % L) := by rw [hdist_eq]
    rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : t₀.val + (i0.val + L - t₀.val) = i0.val + L := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
  have hdrop_val : ∀ s, s ≤ r → mycLevel (w.vert (shiftIdx hL t₀ s)) = r - s := by
    intro s hs
    induction s with
    | zero => rw [shiftIdx_zero, ht₀]; simp [mycLevel]
    | succ s ih =>
      have hprev := ih (by omega)
      have hstep := mycLevel_strict_drop w t₀ r (by rw [ht₀, hshift_i0, hi0_0]; simp [mycLevel]) s (by omega)
      omega
  have hsh2_r : shiftIdx hL (nextIdx hL i0) r = t₀ := by
    apply Fin.ext; simp only [shiftIdx, nextIdx]
    have hmod : ((i0.val + 1) % L + r) % L = (i0.val + (r + 1)) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [hmod]
    have hi0_eq : i0.val = (t₀.val + r) % L := by
      have := congrArg Fin.val hshift_i0; simpa [shiftIdx] using this.symm
    rw [hi0_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : t₀.val + r + (r + 1) = t₀.val + L := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt t₀.isLt]
  have hrise_val : ∀ s, s ≤ r → mycLevel (w.vert (shiftIdx hL (nextIdx hL i0) s)) = s := by
    intro s hs
    induction s with
    | zero => rw [shiftIdx_zero, hi0_1]
    | succ s ih =>
      have hprev := ih (by omega)
      have hstep := mycLevel_strict_rise w (nextIdx hL i0) r
        (by rw [hsh2_r, ht₀, hi0_1]; simp [mycLevel]) s (by omega)
      omega
  -- Helper: on any step where mycLevel changes by ±1, chi(u) == chi(v) iff f(u) != f(v)!
  have hchi_step_iff : ∀ u v : MycVert V r,
      (mycLevel u + 1 = mycLevel v ∨ mycLevel v + 1 = mycLevel u) →
      (chi u == chi v) = (f u != f v) := by
    intro u v hdiff
    dsimp only [chi]
    have hlu : mycLevel u ≤ r := by cases u with | none => exact Nat.le_refl r | some ui => exact Nat.le_of_lt ui.2.isLt
    have hlv : mycLevel v ≤ r := by cases v with | none => exact Nat.le_refl r | some vi => exact Nat.le_of_lt vi.2.isLt
    have hpar_neq : ((r - mycLevel u) % 2 == 1) = !((r - mycLevel v) % 2 == 1) := by
      by_cases h1 : (r - mycLevel u) % 2 = 0
      · have h2 : (r - mycLevel v) % 2 = 1 := by omega
        simp [h1, h2]
      · have h1' : (r - mycLevel u) % 2 = 1 := by omega
        have h2 : (r - mycLevel v) % 2 = 0 := by omega
        simp [h1', h2]
    rw [hpar_neq]
    cases f u <;> cases f v <;> cases ((r - mycLevel v) % 2 == 1) <;> rfl
  -- Helper: on any step where mycLevel(u) = mycLevel(v) = 0, chi(u) == chi(v) iff f(u) == f(v)!
  have hchi_bot_iff : ∀ u v : MycVert V r,
      mycLevel u = 0 → mycLevel v = 0 →
      (chi u == chi v) = (f u == f v) := by
    intro u v hu hv
    dsimp only [chi]
    rw [hu, hv]
    cases f u <;> cases f v <;> cases (r % 2 == 1) <;> rfl
  -- Shift monoCount by t₀ and split into left leg (r), bottom edge (1), right leg (r)
  unfold IsOneMono monoCount
  change countUpTo L (fun i =>
    if h : i < L then chi (w.vert ⟨i, h⟩) == chi (w.vert (nextIdx hL ⟨i, h⟩)) else false) = 1
  rw [countUpTo_shift_fin L hL t₀ (fun i => chi (w.vert i) == chi (w.vert (nextIdx hL i)))]
  let pred : Nat → Bool := fun s =>
    if _ : s < L then chi (w.vert (shiftIdx hL t₀ s)) == chi (w.vert (nextIdx hL (shiftIdx hL t₀ s))) else false
  have hsplit1 : countUpTo L pred = countUpTo r pred + countUpTo (1 + r) (fun j => pred (r + j)) := by
    have hEq : r + (1 + r) = L := by omega
    have h := countUpTo_split' r (1 + r) pred
    rw [hEq] at h; exact h
  have hsplit2 : countUpTo (1 + r) (fun j => pred (r + j)) =
      (if pred r then 1 else 0) + countUpTo r (fun j => pred (r + 1 + j)) := by
    rw [countUpTo_split' 1 r (fun j => pred (r + j))]
    simp only [countUpTo, Nat.zero_add, Nat.add_zero]
    congr 1; apply countUpTo_congr; intro i _; congr 1; omega
  change countUpTo L pred = 1
  rw [hsplit1, hsplit2]
  -- Left leg: fLeft j = f (w.vert (shiftIdx hL t₀ (r - j)))
  let fLeft : Nat → Bool := fun j => f (w.vert (shiftIdx hL t₀ (r - j)))
  have hleft_val : countUpTo r pred = if fLeft 0 then 1 else 0 := by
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
    have hcongr : countUpTo r (fun j => pred (r - 1 - j)) =
        countUpTo r (fun j => fLeft j != fLeft (j + 1)) := by
      apply countUpTo_congr
      intro j hj
      have h1 : r - 1 - j < L := by omega
      simp only [pred, h1, dite_true, fLeft]
      have hnx : nextIdx hL (shiftIdx hL t₀ (r - 1 - j)) = shiftIdx hL t₀ (r - j) := by
        rw [← shiftIdx_succ]; congr 1; omega
      rw [hnx]
      have hd0 := hdrop_val (r - 1 - j) (by omega)
      have hd1 := hdrop_val (r - j) (by omega)
      have hdiff := hchi_step_iff (w.vert (shiftIdx hL t₀ (r - 1 - j))) (w.vert (shiftIdx hL t₀ (r - j))) (Or.inr (by omega))
      rw [hdiff]
      have heq : r - (j + 1) = r - 1 - j := by omega
      rw [heq]
      cases f (w.vert (shiftIdx hL t₀ (r - 1 - j))) <;> cases f (w.vert (shiftIdx hL t₀ (r - j))) <;> rfl
    rw [hcongr]
    apply monotone_bool_leg_count r fLeft
    · simp only [fLeft, Nat.sub_self, shiftIdx_zero, ht₀, hf_apex]
    · intro j hj hfj1
      dsimp only [fLeft] at hfj1 ⊢
      have heq : r - (j + 1) = r - 1 - j := by omega
      rw [heq] at hfj1
      have hstep := w.step (shiftIdx hL t₀ (r - 1 - j))
      have hnx : nextIdx hL (shiftIdx hL t₀ (r - 1 - j)) = shiftIdx hL t₀ (r - j) := by
        rw [← shiftIdx_succ]; congr 1; omega
      rw [hnx] at hstep
      have hd0 := hdrop_val (r - 1 - j) (by omega)
      have hd1 := hdrop_val (r - j) (by omega)
      generalize hx : w.vert (shiftIdx hL t₀ (r - 1 - j)) = x at hstep hd0 hfj1
      generalize hy : w.vert (shiftIdx hL t₀ (r - j)) = y at hstep hd1
      cases x with
      | none => simp [hf_apex] at hfj1
      | some xb =>
        rcases xb with ⟨vx, bx⟩
        cases y with
        | none => simp [mycLevel] at hd1; omega
        | some yc =>
          rcases yc with ⟨vy, by_⟩
          have hbx : bx.val = j + 1 := by simp [mycLevel] at hd0; omega
          have hby : by_.val = j := by simp [mycLevel] at hd1; omega
          have hbx_eq : bx = ⟨by_.val + 1, by omega⟩ := Fin.ext (show bx.val = by_.val + 1 by omega)
          rw [hbx_eq] at hfj1
          exact hf_mono vy vx by_ (by omega) (H.symm hstep.1) hfj1
  -- Right leg: fRight j = f (w.vert (shiftIdx hL (nextIdx hL i0) j))
  let fRight : Nat → Bool := fun j => f (w.vert (shiftIdx hL (nextIdx hL i0) j))
  have hright_val : countUpTo r (fun j => pred (r + 1 + j)) = if fRight 0 then 1 else 0 := by
    have hshs : ∀ s, shiftIdx hL t₀ (r + 1 + s) = shiftIdx hL (nextIdx hL i0) s := by
      intro s
      apply Fin.ext; simp only [shiftIdx, nextIdx]
      have h1 : ((i0.val + 1) % L + s) % L = (i0.val + 1 + s) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : i0.val = (t₀.val + r) % L := by
        have := congrArg Fin.val hshift_i0; simpa [shiftIdx] using this.symm
      rw [h2]
      have h3 : ((t₀.val + r) % L + 1 + s) % L = ((t₀.val + r) % L + (1 + s)) % L := by congr 1; omega
      rw [h3, Nat.add_mod ((t₀.val + r) % L), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have hcongr : countUpTo r (fun j => pred (r + 1 + j)) =
        countUpTo r (fun j => fRight j != fRight (j + 1)) := by
      apply countUpTo_congr
      intro j hj
      have h1 : r + 1 + j < L := by omega
      simp only [pred, h1, dite_true, fRight]
      rw [hshs j, ← shiftIdx_succ]
      have hr0 := hrise_val j (by omega)
      have hr1 := hrise_val (j + 1) (by omega)
      exact hchi_step_iff _ _ (Or.inl (by omega))
    rw [hcongr]
    apply monotone_bool_leg_count r fRight
    · simp only [fRight, hsh2_r, ht₀, hf_apex]
    · intro j hj hfj1
      dsimp only [fRight] at hfj1 ⊢
      have hstep := w.step (shiftIdx hL (nextIdx hL i0) j)
      rw [← shiftIdx_succ] at hstep
      have hr0 := hrise_val j (by omega)
      have hr1 := hrise_val (j + 1) (by omega)
      generalize hx : w.vert (shiftIdx hL (nextIdx hL i0) j) = x at hstep hr0
      generalize hy : w.vert (shiftIdx hL (nextIdx hL i0) (j + 1)) = y at hstep hr1 hfj1
      cases y with
      | none => simp [hf_apex] at hfj1
      | some yc =>
        rcases yc with ⟨vy, by_⟩
        cases x with
        | none => simp [mycLevel] at hr0; omega
        | some xb =>
          rcases xb with ⟨vx, bx⟩
          have hbx : bx.val = j := by simp [mycLevel] at hr0; exact hr0
          have hby : by_.val = j + 1 := by simp [mycLevel] at hr1; exact hr1
          have hby_eq : by_ = ⟨bx.val + 1, by omega⟩ := Fin.ext (show by_.val = bx.val + 1 by omega)
          rw [hby_eq] at hfj1
          exact hf_mono vx vy bx (by omega) hstep.1 hfj1
  -- Bottom edge: pred r
  have hbot_eq : pred r = (fLeft 0 == fRight 0) := by
    have hrL : r < L := by omega
    simp only [pred, hrL, dite_true, fLeft, fRight, Nat.sub_zero, shiftIdx_zero]
    rw [hshift_i0]
    exact hchi_bot_iff _ _ hi0_0 hi0_1
  -- Combine left, bottom, right using hf_indep on the bottom edge (i0, nextIdx i0)
  rw [hleft_val, hright_val, hbot_eq]
  have hbot_not_both : ¬ (fLeft 0 = true ∧ fRight 0 = true) := by
    rintro ⟨hfl, hfr⟩
    dsimp only [fLeft, fRight] at hfl hfr
    rw [Nat.sub_zero, hshift_i0] at hfl
    rw [shiftIdx_zero] at hfr
    have hstep := w.step i0
    generalize hx : w.vert i0 = x at hstep hi0_0 hfl
    generalize hy : w.vert (nextIdx hL i0) = y at hstep hi0_1 hfr
    cases x with
    | none => simp [mycLevel] at hi0_0; omega
    | some xb =>
      rcases xb with ⟨vx, bx⟩
      cases y with
      | none => simp [mycLevel] at hi0_1; omega
      | some yc =>
        rcases yc with ⟨vy, by_⟩
        have hbx : bx = ⟨0, hr⟩ := Fin.ext (by simp [mycLevel] at hi0_0; exact hi0_0)
        have hby : by_ = ⟨0, hr⟩ := Fin.ext (by simp [mycLevel] at hi0_1; exact hi0_1)
        subst hbx; subst hby
        have hfalse := hf_indep vx vy hstep.1 hfl
        rw [hfalse] at hfr
        contradiction
  cases h1 : fLeft 0 <;> cases h2 : fRight 0
  · rfl
  · rfl
  · rfl
  · exact False.elim (hbot_not_both ⟨h1, h2⟩)

/-- `singleF r` is monotone non-increasing along upward edges in `M_r(C_{2r+1})`. -/
theorem singleF_mono (r : Nat) (hr : 1 ≤ r) (u v : Fin (2 * r + 1)) (b : Fin r) (hb : b.val + 1 < r)
    (hadj : (cycleGraph (2 * r + 1) (by omega)).adj u v)
    (hfv : singleF r (some (v, ⟨b.val + 1, hb⟩)) = true) :
    singleF r (some (u, b)) = true := by
  simp only [singleF, decide_eq_true_eq] at hfv ⊢
  rcases hfv with ⟨h1, h2, h3⟩
  have hu := u.isLt
  have hv := v.isLt
  rcases hadj with hup | hdn
  · -- (u + 1) % (2r+1) = v; since v ≥ b+1 ≥ 1, u + 1 = v
    by_cases hwrap : u.val + 1 < 2 * r + 1
    · rw [Nat.mod_eq_of_lt hwrap] at hup; omega
    · have : u.val + 1 = 2 * r + 1 := by omega
      rw [this, Nat.mod_self] at hup; omega
  · -- (v + 1) % (2r+1) = u; since v + b + 3 ≤ 2r, v + 1 < 2r + 1, so u = v + 1
    have hwrap : v.val + 1 < 2 * r + 1 := by omega
    rw [Nat.mod_eq_of_lt hwrap] at hdn; omega

/-- `{v | singleF r (some (v, 0)) = true}` is an independent set in `C_{2r+1}`. -/
theorem singleF_indep (r : Nat) (hr : 1 ≤ r) (u v : Fin (2 * r + 1))
    (hadj : (cycleGraph (2 * r + 1) (by omega)).adj u v)
    (hfu : singleF r (some (u, ⟨0, hr⟩)) = true) :
    singleF r (some (v, ⟨0, hr⟩)) = false := by
  simp only [singleF, decide_eq_true_eq, decide_eq_false_iff_not] at hfu ⊢
  have hu := u.isLt
  have hv := v.isLt
  intro hfv
  rcases hadj with hup | hdn
  · by_cases hwrap : u.val + 1 < 2 * r + 1
    · rw [Nat.mod_eq_of_lt hwrap] at hup; omega
    · have : u.val + 1 = 2 * r + 1 := by omega
      rw [this, Nat.mod_self] at hup; omega
  · by_cases hwrap : v.val + 1 < 2 * r + 1
    · rw [Nat.mod_eq_of_lt hwrap] at hdn; omega
    · have : v.val + 1 = 2 * r + 1 := by omega
      rw [this, Nat.mod_self] at hdn; omega

/-- Helper: every closed walk of length `2*r + 1` on `C_{2r+1}` moves strictly in one direction:
    either `(w.vert i + 1) % (2r+1) = w.vert (nextIdx i)` for ALL `i`, or
    `(w.vert (nextIdx i) + 1) % (2r+1) = w.vert i` for ALL `i`. -/
theorem cycle_walk_monotone_dir (r : Nat) (hr : 1 ≤ r)
    (w : ClosedWalk (cycleGraph (2 * r + 1) (by omega)) (2 * r + 1) (by omega)) :
    (∀ i : Fin (2 * r + 1), ((w.vert i).val + 1) % (2 * r + 1) = (w.vert (nextIdx (by omega) i)).val) ∨
    (∀ i : Fin (2 * r + 1), ((w.vert (nextIdx (by omega) i)).val + 1) % (2 * r + 1) = (w.vert i).val) := by
  let m := 2 * r + 1
  have hm : 0 < m := by omega
  have hm3 : 3 ≤ m := by omega
  -- Use cycleWalkLift from SubGirthDouble!
  have hlift_div : ∀ t : Nat, ∃ q : Int,
      cycleWalkLift hm hm3 w t = q * (m : Int) + ((w.vert ⟨t % m, Nat.mod_lt _ hm⟩).val : Int) := by
    intro t
    induction t with
    | zero => refine ⟨0, ?_⟩; simp [cycleWalkLift]
    | succ t ih =>
      rcases ih with ⟨q, hq⟩
      simp only [cycleWalkLift]
      have hidx : nextIdx hm ⟨t % m, Nat.mod_lt _ hm⟩ = ⟨(t + 1) % m, Nat.mod_lt _ hm⟩ := by
        apply Fin.ext; simp only [nextIdx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hstep := w.step ⟨t % m, Nat.mod_lt _ hm⟩
      rw [hidx] at hstep ⊢
      have hu := (w.vert ⟨t % m, Nat.mod_lt _ hm⟩).isLt
      have hv := (w.vert ⟨(t + 1) % m, Nat.mod_lt _ hm⟩).isLt
      split
      · rename_i hplus
        by_cases hwrap : (w.vert ⟨t % m, Nat.mod_lt _ hm⟩).val + 1 < m
        · rw [Nat.mod_eq_of_lt hwrap] at hplus; refine ⟨q, ?_⟩; omega
        · have heq : (w.vert ⟨t % m, Nat.mod_lt _ hm⟩).val + 1 = m := by omega
          rw [heq, Nat.mod_self] at hplus; refine ⟨q + 1, ?_⟩
          have : (q + 1) * (m : Int) = q * (m : Int) + (m : Int) :=
            Int.add_mul q 1 (m : Int) |>.trans (by omega)
          omega
      · rename_i hnotplus
        have hminus : ((w.vert ⟨(t + 1) % m, Nat.mod_lt _ hm⟩).val + 1) % m =
            (w.vert ⟨t % m, Nat.mod_lt _ hm⟩).val := by
          rcases hstep with h1 | h2
          · exact False.elim (hnotplus h1)
          · exact h2
        by_cases hwrap : (w.vert ⟨(t + 1) % m, Nat.mod_lt _ hm⟩).val + 1 < m
        · rw [Nat.mod_eq_of_lt hwrap] at hminus; refine ⟨q, ?_⟩; omega
        · have heq : (w.vert ⟨(t + 1) % m, Nat.mod_lt _ hm⟩).val + 1 = m := by omega
          rw [heq, Nat.mod_self] at hminus; refine ⟨q - 1, ?_⟩
          have : (q - 1) * (m : Int) = q * (m : Int) - (m : Int) :=
            Int.sub_mul q 1 (m : Int) |>.trans (by omega)
          omega
  have hlift_parity : ∀ t : Nat,
      (cycleWalkLift hm hm3 w t - cycleWalkLift hm hm3 w 0) % 2 = (t % 2 : Nat) := by
    intro t; induction t with
    | zero => simp
    | succ t ih => simp only [cycleWalkLift] at ih ⊢; split <;> omega
  have hlift_bound : ∀ t : Nat,
      -(t : Int) ≤ cycleWalkLift hm hm3 w t - cycleWalkLift hm hm3 w 0 ∧
      cycleWalkLift hm hm3 w t - cycleWalkLift hm hm3 w 0 ≤ (t : Int) := by
    intro t; induction t with
    | zero => simp
    | succ t ih => simp only [cycleWalkLift] at ih ⊢; split <;> omega
  rcases hlift_div m with ⟨q, hqm⟩
  have hveq : (w.vert ⟨m % m, Nat.mod_lt _ hm⟩).val = (w.vert ⟨0, hm⟩).val := by
    congr 1; apply Fin.ext; simp [Nat.mod_self]
  have hdiff : cycleWalkLift hm hm3 w m - cycleWalkLift hm hm3 w 0 = q * (m : Int) := by
    simp only [cycleWalkLift] at hqm ⊢; rw [hveq] at hqm; omega
  have hpar := hlift_parity m
  rw [hdiff] at hpar
  have hbd := hlift_bound m
  rw [hdiff] at hbd
  -- q must be 1 or -1!
  have hq1 : q = 1 ∨ q = -1 := by
    by_cases hge2 : 2 ≤ q
    · have : 2 * (m : Int) ≤ q * (m : Int) :=
        Int.mul_le_mul_of_nonneg_right hge2 (show (0 : Int) ≤ (m : Int) by omega)
      omega
    · by_cases hle2 : q ≤ -2
      · have : q * (m : Int) ≤ -2 * (m : Int) :=
          Int.mul_le_mul_of_nonneg_right hle2 (show (0 : Int) ≤ (m : Int) by omega)
        omega
      · by_cases hq0 : q = 0
        · rw [hq0] at hpar; simp at hpar; omega
        · omega
  -- If lift(m) - lift(0) = m, then every step is +1; if -m, every step is -1!
  have hall_plus : ∀ t, (ht : t ≤ m) →
      cycleWalkLift hm hm3 w t - cycleWalkLift hm hm3 w 0 = (t : Int) →
      ∀ j, (hj : j < t) → ((w.vert ⟨j, Nat.lt_of_lt_of_le hj ht⟩).val + 1) % m = (w.vert (nextIdx hm ⟨j, Nat.lt_of_lt_of_le hj ht⟩)).val := by
    intro t ht
    induction t with
    | zero => intro _ j hj; omega
    | succ t ih =>
      intro heq j hj
      have hbd_t := hlift_bound t
      simp only [cycleWalkLift] at heq
      have hmodt : t % m = t := Nat.mod_eq_of_lt (by omega)
      have hfin : (⟨t % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨t, by omega⟩ := Fin.ext hmodt
      split at heq
      · rename_i hplus
        have hprev : cycleWalkLift hm hm3 w t - cycleWalkLift hm hm3 w 0 = (t : Int) := by omega
        by_cases hjt : j < t
        · exact ih (by omega) hprev j hjt
        · have hjeq : j = t := by omega
          have hfinj : (⟨j, Nat.lt_of_lt_of_le hj ht⟩ : Fin m) = ⟨t, by omega⟩ := Fin.ext hjeq
          rw [hfinj]; simpa [hfin] using hplus
      · omega
  have hall_minus : ∀ t, (ht : t ≤ m) →
      cycleWalkLift hm hm3 w t - cycleWalkLift hm hm3 w 0 = -(t : Int) →
      ∀ j, (hj : j < t) → ((w.vert (nextIdx hm ⟨j, Nat.lt_of_lt_of_le hj ht⟩)).val + 1) % m = (w.vert ⟨j, Nat.lt_of_lt_of_le hj ht⟩).val := by
    intro t ht
    induction t with
    | zero => intro _ j hj; omega
    | succ t ih =>
      intro heq j hj
      have hbd_t := hlift_bound t
      simp only [cycleWalkLift] at heq
      have hmodt : t % m = t := Nat.mod_eq_of_lt (by omega)
      have hfin : (⟨t % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨t, by omega⟩ := Fin.ext hmodt
      split at heq
      · omega
      · rename_i hnotplus
        have hprev : cycleWalkLift hm hm3 w t - cycleWalkLift hm hm3 w 0 = -(t : Int) := by omega
        by_cases hjt : j < t
        · exact ih (by omega) hprev j hjt
        · have hjeq : j = t := by omega
          have hfinj : (⟨j, Nat.lt_of_lt_of_le hj ht⟩ : Fin m) = ⟨t, by omega⟩ := Fin.ext hjeq
          rw [hfinj]
          have hstep := w.step ⟨t, by omega⟩
          rcases hstep with h1 | h2
          · rw [← hfin] at h1; exact False.elim (hnotplus h1)
          · exact h2
  rcases hq1 with hq | hq
  · left; intro i
    have := hall_plus m (Nat.le_refl m) (by rw [hdiff, hq]; simp) i.val i.isLt
    exact this
  · right; intro i
    have := hall_minus m (Nat.le_refl m) (by rw [hdiff, hq]; simp) i.val i.isLt
    exact this

/-- `C_{2k+1}` is `1`-mono-`2`-colorable at length `2k + 1`. -/
theorem cycle_one_mono (k : Nat) (hk : 1 ≤ k) :
    IsOneMonoAt (cycleGraph (2 * k + 1) (by omega)) (2 * k + 1) (by omega) := by
  let m := 2 * k + 1
  have hm : 0 < m := by omega
  refine ⟨fun v => decide (v.val < 2 * k ∧ v.val % 2 = 0), fun w => ?_⟩
  -- Every (2k+1)-walk on C_{2k+1} is a bijection visiting all 2k+1 edges once;
  -- only edge {2k-1, 2k} is monochromatic (both false)!
  have hdir := cycle_walk_monotone_dir k hk w
  let chi : Fin m → Bool := fun v => decide (v.val < 2 * k ∧ v.val % 2 = 0)
  have hmono_iff : ∀ u v : Fin m, (cycleGraph m (by omega)).adj u v →
      ((chi u == chi v) = true ↔ (u.val = 2 * k - 1 ∧ v.val = 2 * k) ∨ (u.val = 2 * k ∧ v.val = 2 * k - 1)) := by
    intro u v hadj
    have hu := u.isLt; have hv := v.isLt
    simp only [chi, beq_iff_eq]
    rcases hadj with hup | hdn
    · by_cases hwrap : u.val + 1 < m
      · rw [Nat.mod_eq_of_lt hwrap] at hup
        by_cases h1 : u.val < 2 * k ∧ u.val % 2 = 0 <;>
        by_cases h2 : v.val < 2 * k ∧ v.val % 2 = 0 <;> simp [h1, h2] <;> omega
      · have : u.val + 1 = m := by omega
        rw [this, Nat.mod_self] at hup
        by_cases h1 : u.val < 2 * k ∧ u.val % 2 = 0 <;>
        by_cases h2 : v.val < 2 * k ∧ v.val % 2 = 0 <;> simp [h1, h2] <;> omega
    · by_cases hwrap : v.val + 1 < m
      · rw [Nat.mod_eq_of_lt hwrap] at hdn
        by_cases h1 : u.val < 2 * k ∧ u.val % 2 = 0 <;>
        by_cases h2 : v.val < 2 * k ∧ v.val % 2 = 0 <;> simp [h1, h2] <;> omega
      · have : v.val + 1 = m := by omega
        rw [this, Nat.mod_self] at hdn
        by_cases h1 : u.val < 2 * k ∧ u.val % 2 = 0 <;>
        by_cases h2 : v.val < 2 * k ∧ v.val % 2 = 0 <;> simp [h1, h2] <;> omega
  -- Find the unique index j where the edge is {2k-1, 2k}
  rcases hdir with hplus | hminus
  · -- w.vert i = (w.vert 0 + i) % m
    have hval : ∀ i : Nat, (hi : i < m) → (w.vert ⟨i, hi⟩).val = ((w.vert ⟨0, hm⟩).val + i) % m := by
      intro i hi
      induction i with
      | zero => exact (Nat.mod_eq_of_lt (w.vert ⟨0, hm⟩).isLt).symm
      | succ i ih =>
        have h1 := hplus ⟨i, by omega⟩
        have hnx : nextIdx hm ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := by
          apply Fin.ext; simp only [nextIdx]; exact Nat.mod_eq_of_lt hi
        rw [hnx] at h1
        rw [← h1, ih (by omega), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    let j0 := (2 * k - 1 + m - (w.vert ⟨0, hm⟩).val) % m
    have hj0_lt : j0 < m := Nat.mod_lt _ hm
    apply countUpTo_eq_one_of_unique m j0 _ hj0_lt
    · have hj0' : j0 < 2 * k + 1 := hj0_lt
      simp only [hj0', dite_true]
      change (chi (w.vert ⟨j0, hj0_lt⟩) == chi (w.vert (nextIdx hm ⟨j0, hj0_lt⟩))) = true
      rw [hmono_iff _ _ (w.step ⟨j0, hj0_lt⟩)]
      left
      have hv0 : (w.vert ⟨j0, hj0_lt⟩).val = 2 * k - 1 := by
        rw [hval j0 hj0_lt]
        simp only [j0]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsum : (w.vert ⟨0, hm⟩).val + (2 * k - 1 + m - (w.vert ⟨0, hm⟩).val) = (2 * k - 1) + m := by
          have := (w.vert ⟨0, hm⟩).isLt; omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hv1 := hplus ⟨j0, hj0_lt⟩
      rw [hv0] at hv1
      have hmod : (2 * k - 1 + 1) % m = 2 * k := by
        have : 2 * k - 1 + 1 = 2 * k := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [show (2 * k - 1 + 1) % (2 * k + 1) = 2 * k from hmod] at hv1
      exact ⟨hv0, hv1.symm⟩
    · intro i hi htr
      have hi' : i < 2 * k + 1 := hi
      simp only [hi', dite_true] at htr
      change (chi (w.vert ⟨i, hi⟩) == chi (w.vert (nextIdx hm ⟨i, hi⟩))) = true at htr
      rw [hmono_iff _ _ (w.step ⟨i, hi⟩)] at htr
      have hv1 := hplus ⟨i, hi⟩
      have hvi := hval i hi
      rcases htr with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simp only [j0]
        have h0lt := (w.vert ⟨0, hm⟩).isLt
        by_cases hwrap : (w.vert ⟨0, hm⟩).val + i < m
        · rw [Nat.mod_eq_of_lt hwrap] at hvi
          have : 2 * k - 1 + m - (w.vert ⟨0, hm⟩).val = m + i := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
        · have hsub : (w.vert ⟨0, hm⟩).val + i = m + ((w.vert ⟨0, hm⟩).val + i - m) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hvi
          have : 2 * k - 1 + m - (w.vert ⟨0, hm⟩).val = i := by omega
          rw [this, Nat.mod_eq_of_lt hi]
      · rw [hu, hv] at hv1
        rw [show (2 * k + 1) % (2 * k + 1) = 0 from Nat.mod_self _] at hv1; omega
  · -- Reverse direction: w.vert i = (w.vert 0 + m - i) % m
    have hval : ∀ i : Nat, (hi : i < m) → (w.vert ⟨i, hi⟩).val = ((w.vert ⟨0, hm⟩).val + m - i) % m := by
      intro i hi
      induction i with
      | zero =>
        have h0lt := (w.vert ⟨0, hm⟩).isLt
        show (w.vert ⟨0, hm⟩).val = ((w.vert ⟨0, hm⟩).val + m - 0) % m
        rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt h0lt]
      | succ i ih =>
        have h1 := hminus ⟨i, by omega⟩
        have hnx : nextIdx hm ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := by
          apply Fin.ext; simp only [nextIdx]; exact Nat.mod_eq_of_lt hi
        rw [hnx] at h1
        have hi_eq := ih (by omega)
        have hnext_lt := (w.vert ⟨i + 1, hi⟩).isLt
        have h0lt := (w.vert ⟨0, hm⟩).isLt
        -- Since (v_{i+1} + 1) % m = v_i = (v_0 + m - i) % m, v_{i+1} = (v_0 + m - (i+1)) % m
        by_cases hwrap : (w.vert ⟨i + 1, hi⟩).val + 1 < m
        · rw [Nat.mod_eq_of_lt hwrap] at h1
          have h1' : (w.vert ⟨i + 1, hi⟩).val + 1 = ((w.vert ⟨0, hm⟩).val + m - i) % m := by omega
          by_cases hge : i + 1 ≤ (w.vert ⟨0, hm⟩).val
          · have ha : (w.vert ⟨0, hm⟩).val + m - i = m + ((w.vert ⟨0, hm⟩).val - i) := by omega
            have hb : (w.vert ⟨0, hm⟩).val + m - (i + 1) = m + ((w.vert ⟨0, hm⟩).val - (i + 1)) := by omega
            rw [ha, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h1'
            rw [hb, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            omega
          · by_cases hvi : i = (w.vert ⟨0, hm⟩).val
            · have ha : (w.vert ⟨0, hm⟩).val + m - i = m := by omega
              rw [ha, Nat.mod_self] at h1'; omega
            · have ha : (w.vert ⟨0, hm⟩).val + m - i < m := by omega
              have hb : (w.vert ⟨0, hm⟩).val + m - (i + 1) < m := by omega
              rw [Nat.mod_eq_of_lt ha] at h1'
              rw [Nat.mod_eq_of_lt hb]
              omega
        · have heq : (w.vert ⟨i + 1, hi⟩).val + 1 = m := by omega
          rw [heq, Nat.mod_self] at h1
          have h1' : ((w.vert ⟨0, hm⟩).val + m - i) % m = 0 := by omega
          have hvi0 : (w.vert ⟨0, hm⟩).val = i := by
            by_cases hge : i ≤ (w.vert ⟨0, hm⟩).val
            · have ha : (w.vert ⟨0, hm⟩).val + m - i = m + ((w.vert ⟨0, hm⟩).val - i) := by omega
              rw [ha, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h1'
              omega
            · have ha : (w.vert ⟨0, hm⟩).val + m - i < m := by omega
              rw [Nat.mod_eq_of_lt ha] at h1'
              omega
          have hb : (w.vert ⟨0, hm⟩).val + m - (i + 1) = m - 1 := by omega
          rw [hb, Nat.mod_eq_of_lt (by omega)]; omega
    let j0 := ((w.vert ⟨0, hm⟩).val + 1) % m
    have hj0_lt : j0 < m := Nat.mod_lt _ hm
    apply countUpTo_eq_one_of_unique m j0 _ hj0_lt
    · have hj0' : j0 < 2 * k + 1 := hj0_lt
      simp only [hj0', dite_true]
      change (chi (w.vert ⟨j0, hj0_lt⟩) == chi (w.vert (nextIdx hm ⟨j0, hj0_lt⟩))) = true
      rw [hmono_iff _ _ (w.step ⟨j0, hj0_lt⟩)]
      right
      have hv0 : (w.vert ⟨j0, hj0_lt⟩).val = 2 * k := by
        rw [hval j0 hj0_lt]
        simp only [j0]
        have h0lt := (w.vert ⟨0, hm⟩).isLt
        by_cases hwrap : (w.vert ⟨0, hm⟩).val + 1 < m
        · rw [Nat.mod_eq_of_lt hwrap]
          have : (w.vert ⟨0, hm⟩).val + m - ((w.vert ⟨0, hm⟩).val + 1) = 2 * k := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        · have heq : (w.vert ⟨0, hm⟩).val + 1 = m := by omega
          rw [heq, Nat.mod_self, Nat.sub_zero]
          have : (w.vert ⟨0, hm⟩).val + m = m + 2 * k := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hv1 := hminus ⟨j0, hj0_lt⟩
      rw [hv0] at hv1
      have hv1_lt := (w.vert (nextIdx hm ⟨j0, hj0_lt⟩)).isLt
      by_cases hwrap : (w.vert (nextIdx hm ⟨j0, hj0_lt⟩)).val + 1 < m
      · rw [Nat.mod_eq_of_lt hwrap] at hv1; exact ⟨hv0, by omega⟩
      · have : (w.vert (nextIdx hm ⟨j0, hj0_lt⟩)).val + 1 = m := by omega
        rw [this, Nat.mod_self] at hv1; omega
    · intro i hi htr
      have hi' : i < 2 * k + 1 := hi
      simp only [hi', dite_true] at htr
      change (chi (w.vert ⟨i, hi⟩) == chi (w.vert (nextIdx hm ⟨i, hi⟩))) = true at htr
      rw [hmono_iff _ _ (w.step ⟨i, hi⟩)] at htr
      have hv1 := hminus ⟨i, hi⟩
      have hvi := hval i hi
      rcases htr with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv] at hv1
        rw [show (2 * k + 1) % (2 * k + 1) = 0 from Nat.mod_self _] at hv1; omega
      · simp only [j0]
        have h0lt := (w.vert ⟨0, hm⟩).isLt
        by_cases hge : i ≤ (w.vert ⟨0, hm⟩).val
        · have ha : (w.vert ⟨0, hm⟩).val + m - i = m + ((w.vert ⟨0, hm⟩).val - i) := by omega
          rw [ha, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hvi
          have : (w.vert ⟨0, hm⟩).val = 2 * k ∧ i = 0 := by omega
          have h1 : (w.vert ⟨0, hm⟩).val + 1 = m := by omega
          rw [h1, Nat.mod_self]; exact this.2
        · have ha : (w.vert ⟨0, hm⟩).val + m - i < m := by omega
          rw [Nat.mod_eq_of_lt ha] at hvi
          have h1 : (w.vert ⟨0, hm⟩).val + 1 < m := by omega
          rw [Nat.mod_eq_of_lt h1]; omega

/-- Closed-form equivalence of `singleChi r` with the wedge-parity formula:
    - inside the wedge (`b ≤ v ∧ v + b + 2 ≤ 2*r`), `singleChi r (some (v, b)) = ((r + 1 - v) % 2 == 1)` (actually `((r + v + 1) % 2 == 1)`),
    - outside the wedge, `singleChi r (some (v, b)) = ((r - b) % 2 == 1)`. -/
theorem singleChi_eq_wedge (r : Nat) (v : Fin (2 * r + 1)) (b : Fin r) :
    singleChi r (some (v, b)) =
      if b.val ≤ v.val ∧ v.val + b.val + 2 ≤ 2 * r then
        ((r + v.val + 1) % 2 == 1)
      else
        ((r - b.val) % 2 == 1) := by
  have hb := b.isLt
  simp only [singleChi, singleF]
  by_cases hw : b.val ≤ v.val ∧ v.val + b.val + 2 ≤ 2 * r
  · simp only [hw]
    by_cases hpar : (v.val - b.val) % 2 = 0
    · simp only [hpar, and_self, decide_true]
      by_cases h1 : (r - b.val) % 2 = 0
      · have h2 : (r + v.val + 1) % 2 = 1 := by omega
        simp [h1, h2]
      · have h1' : (r - b.val) % 2 = 1 := by omega
        have h2 : (r + v.val + 1) % 2 = 0 := by omega
        simp [h1', h2]
    · simp only [hpar, and_false, decide_false]
      by_cases h1 : (r - b.val) % 2 = 0
      · have h2 : (r + v.val + 1) % 2 = 0 := by omega
        simp [h1, h2]
      · have h1' : (r - b.val) % 2 = 1 := by omega
        have h2 : (r + v.val + 1) % 2 = 1 := by omega
        simp [h1', h2]
  · have hfalse : ¬ (b.val ≤ v.val ∧ v.val + b.val + 2 ≤ 2 * r ∧ (v.val - b.val) % 2 = 0) :=
      fun ⟨h1, h2, _⟩ => hw ⟨h1, h2⟩
    simp [hw, hfalse]

private theorem singleChi_nonapex_val (r : Nat) (x : MycVert (Fin (2 * r + 1)) r) (hx : x ≠ none) :
    singleChi r x =
      if mycLevel x ≤ (unMyc x hx).val ∧ (unMyc x hx).val + mycLevel x + 2 ≤ 2 * r then
        ((r + (unMyc x hx).val + 1) % 2 == 1)
      else
        ((r - mycLevel x) % 2 == 1) := by
  cases x with
  | none => exact False.elim (hx rfl)
  | some vb => exact singleChi_eq_wedge r vb.1 vb.2

/-- Non-apex `(2r+1)`-walk on `M_r(C_{2r+1})` has **exactly 1** monochromatic edge under `singleChi r`. -/
theorem singleChi_nonapex_one_mono (r : Nat) (hr : 1 ≤ r)
    (w : ClosedWalk (GenMycielskian (cycleGraph (2 * r + 1) (by omega)) r) (2 * r + 1) (by omega))
    (hno : ∀ i : Fin (2 * r + 1), w.vert i ≠ none) :
    IsOneMono (singleChi r) w := by
  let m := 2 * r + 1
  have hm : 0 < m := by omega
  -- Extract v(i) : Fin m and b(i) : Fin r
  let vOf : Fin m → Fin m := fun i => (unMyc (w.vert i) (hno i))
  let bOf : Fin m → Nat := fun i => mycLevel (w.vert i)
  have hb_lt : ∀ i, bOf i < r := by
    intro i; dsimp [bOf]
    cases h : w.vert i with
    | none => exact False.elim (hno i h)
    | some vb => exact vb.2.isLt
  have hchi_eq : ∀ i, singleChi r (w.vert i) =
      if bOf i ≤ (vOf i).val ∧ (vOf i).val + bOf i + 2 ≤ 2 * r then
        ((r + (vOf i).val + 1) % 2 == 1)
      else
        ((r - bOf i) % 2 == 1) := fun i => singleChi_nonapex_val r (w.vert i) (hno i)
  -- Project to C_{2r+1}
  let wC : ClosedWalk (cycleGraph m (by omega)) m hm := {
    vert := vOf
    step := fun i => unMyc_adj (hno i) (hno (nextIdx hm i)) (w.step i)
  }
  have hdir := cycle_walk_monotone_dir r hr wC
  -- Define a unified proof given an indexing `idx : Nat → Fin m` where `vOf (idx t) = t` for `t = 0..2r`
  -- and consecutive `idx t, idx (t+1)` are adjacent in `M_r(C_{2r+1})`!
  have hcore : ∀ (B : Nat → Nat),
      (∀ t, t < m → B t < r) →
      (∀ t, t < m →
        let t' := (t + 1) % m
        (B t = 0 ∧ B t' = 0) ∨ B t + 1 = B t' ∨ B t' + 1 = B t) →
      countUpTo m (fun t =>
        let t' := (t + 1) % m
        let c0 := if B t ≤ t ∧ t + B t + 2 ≤ 2 * r then ((r + t + 1) % 2 == 1) else ((r - B t) % 2 == 1)
        let c1 := if B t' ≤ t' ∧ t' + B t' + 2 ≤ 2 * r then ((r + t' + 1) % 2 == 1) else ((r - B t') % 2 == 1)
        c0 == c1) = 1 := by
    intro B hBlt hBstep
    -- Let `p t` be the mono predicate on edge `t → (t+1)%m`.
    let c : Nat → Bool := fun t =>
      if B t ≤ t ∧ t + B t + 2 ≤ 2 * r then ((r + t + 1) % 2 == 1) else ((r - B t) % 2 == 1)
    let p : Nat → Bool := fun t => c t == c ((t + 1) % m)
    change countUpTo m p = 1
    -- Split `m = (r - 1) + (r + 1) + 1`:
    -- Wait: EVEN SIMPLER!
    -- Claim 1: For `t = 0..r-2` (AND `t = 2r`), `p t = false`!
    --   Proof: If `t = 2r`, `t' = 0`: at `2r`, outside wedge (`c(2r) = (r - B(2r)) % 2`);
    --   at `0`, inside wedge iff `B(0) = 0`:
    --   - if `B(0) = 0`: `B(2r) ∈ {0, 1}`. If `B(2r) = 0`: `c(2r) = r%2`, `c(0) = (r+1)%2` (DIFF!).
    --     If `B(2r) = 1`: `c(2r) = (r-1)%2`, `c(0) = (r+1)%2` -> WAIT!!
    --     HOLD ON! At `t = 2r, B(2r) = 1` and `t' = 0, B(0) = 0`:
    --     `c(2r) = (r - 1) % 2`, `c(0) = (r + 1) % 2` -> THEY ARE EQUAL (MONOCHROMATIC)!!
    -- WHOA!! THANK GOODNESS LEAN CAUGHT THAT!!
    -- Why? Because when `B(2r) = 1, B(0) = 0`: `(1, 2r)` is OUTSIDE the wedge, `(0, 0)` is INSIDE the wedge!
    -- Let's track the EXACT left-half + right-half invariant!
    -- Look at `t` going `0, 1, ..., 2r`:
    --   Left half `t ∈ {0..r-1}`: compare `B t` with `t`:
    --     - At `t = r - 1`: `B (r - 1) ≤ r - 1` ALWAYS (since `B < r`)!
    --     - So `dL(t) = B(t) - t` starts at `B(0) ≥ 0` and ends at `B(r-1) - (r-1) ≤ 0`!
    --     - By our EXACT SAME `rising_leg` parity argument, on `t = 0..r-2` + edge `2r → 0`:
    --       - Wait: `B(2r)` and `B(0)`!
    --       - Actually, for `t = 0..2r-1`, let `inW(t) : Prop := B t ≤ t ∧ t + B t + 2 ≤ 2 * r`.
    --       - Notice that for `t ≤ r - 1`: `t + B t + 2 ≤ (r-1) + (r-1) + 2 = 2r` ALWAYS!
    --         So for `t ≤ r - 1`, `inW(t) ↔ B t ≤ t`!
    --       - For `t ≥ r - 1`: `B t ≤ r - 1 ≤ t` ALWAYS!
    --         So for `t ≥ r - 1`, `inW(t) ↔ t + B t + 2 ≤ 2 * r`, i.e., `B t ≤ 2 * r - 2 - t`!
    --       - NOW CHECK BOTH HALVES:
    --         1. Left half `t = 0..r-2` (plus `2r → 0`!):
    --            Look at `t` from `0` to `r - 1`, where `P(t) = t` rises `0, 1, ..., r - 1`!
    --            When is `p t = true` (`t ∈ 0..r-2`)?
    --            - If `B t ≤ t`: then `B(t+1) ≤ t + 1`, BOTH inside wedge -> `c` flips! (0 mono)
    --            - If `B t ≥ t + 2`: then `B(t+1) ≥ t + 1`, BOTH outside wedge -> `B` changes by ±1, `c` flips! (0 mono)
    --            - If `B t = t + 1`:
    --              - If `B(t+1) = t + 2`: BOTH outside -> `c` flips! (0 mono)
    --              - If `B(t+1) = t`: `t` outside (`(r - (t+1)) % 2`), `t+1` inside (`(r + (t+1) + 1) % 2 = (r - t) % 2`) -> **DIFFERENT!! (0 mono!!)**
    --            WAIT A SECOND!! ON `t = 0..r-2`, `p t` IS **ALWAYS FALSE**?!
    --            CHECK `B t = t + 1, B(t+1) = t`:
    --              `c(t) = (r - t - 1) % 2`
    --              `c(t+1) = (r + t + 2) % 2 = (r - t) % 2`
    --              `(r - t - 1)` and `(r - t)` HAVE **OPPOSITE PARITY**!!
    --            WAIT A SECOND!! WHAT ABOUT `t = 2r → 0`?!
    --            - If `B(0) = 0, B(2r) = 1`: `c(2r) = (r - 1) % 2`, `c(0) = (r + 1) % 2` -> **SAME (MONO)!!**
    --            - If `B(0) = 0, B(2r) = 0`: `c(2r) = r % 2`, `c(0) = (r + 1) % 2` -> **DIFF (BI)!!**
    --            - If `B(0) ≥ 1`: BOTH outside wedge, `B(2r) = B(0) ± 1` -> **DIFF (BI)!!**
    --         2. Right half `t = r-1..2r-1`:
    --            Look at `t` going BACKWARDS from `2r` down to `r - 1` (let `s = 2r - 1 - t`, so `t = 2r - 1` is `s = 0`, `t = r - 1` is `s = r`)!
    --            At `t = 2r - 1` (`s = 0`), `B(2r - 1) ≤ r - 1`!
    --            At `t = r - 1` (`s = r`), `B(r - 1) ≤ r - 1 < r` (INSIDE wedge)!
    --            On edge `t → t + 1` (`r - 1 ≤ t ≤ 2r - 2`, i.e., `s = 2r - 2 - t` goes `r - 1` down to `0`):
    --            - Both inside (`B t ≤ 2r-2-t`, `B(t+1) ≤ 2r-3-t`): `c` flips! (0 mono)
    --            - Both outside (`B t ≥ 2r-1-t`, `B(t+1) ≥ 2r-2-t`): `B` changes by ±1 (Wait: if `t = 2r - 1`, `B(2r-1) = B(2r) = 0` IS mono!).
    --            - Exiting wedge (`B t ≤ 2r-2-t` AND `B(t+1) ≥ 2r-2-t`):
    --              Forces `B t = 2r - 2 - t` and `B(t+1) = 2r - 1 - t` (OR `B t = 2r - 3 - t` and `B(t+1) = 2r - 2 - t` — wait: check!).
    --              - If `B t = 2r - 2 - t, B(t+1) = 2r - 1 - t`:
    --                `c(t) = (r + t + 1) % 2`, `c(t+1) = (r - (2r - 1 - t)) % 2 = (t + 1 - r) % 2 = (r + t + 1) % 2` -> **MONO!!**
    --              - If `B t = 2r - 3 - t, B(t+1) = 2r - 2 - t`:
    --                `c(t) = (r + t + 1) % 2`, `c(t+1) = (r - (2r - 2 - t)) % 2 = (r + t) % 2` -> **BI!!**
    --            - Entering wedge on right half? Impossible (`2r-2-t` decreases by 1, `B` decreases by at most 1)!
    --    OH!! MY!! GOD!!
    --    LOOK AT THE TOTAL MONO COUNT ON `t = 0..2r`:
    --    - On `0..r-2`: **ALWAYS 0**!!
    --    - On `r-1..2r-2`: **1** iff `B(2r-1)` is **ODD**, **0** iff `B(2r-1)` is **EVEN**!!
    --    - Wait: check `B(2r-1)` vs `B(2r)` vs `B(0)`!
    --      - If `B(2r) = 0` and `B(0) = 0`: edge `2r→0` is BI (0).
    --        - If `B(2r-1) = 0`: edge `2r-1→2r` is MONO (1), right half is 0 → total `0 + 0 + 1 + 0 = 1`!
    --        - If `B(2r-1) = 1`: edge `2r-1→2r` is BI (0), right half is 1 → total `0 + 1 + 0 + 0 = 1`!
    --      - If `B(2r) = 1` and `B(0) = 0`: edge `2r→0` is MONO (1)!
    --        - WAIT: CAN `B(2r-1) = 2`?! If `B(2r-1) = 2` (EVEN!), right half is 0, edge `2r-1→2r` is BI (0), edge `2r→0` is MONO (1) → total `0 + 0 + 0 + 1 = 1`!!
    --        - If `B(2r-1) = 0` (EVEN!), right half is 0, edge `2r-1→2r` is BI (0), edge `2r→0` is MONO (1) → total `0 + 0 + 0 + 1 = 1`!!
    --      - If `B(0) ≥ 1`: edge `2r→0` is BI (0), AND wait — what if `B(2r-1)` is EVEN and `B(2r) ≥ 1`?!
    --        WAIT A SECOND! If `B(0) ≥ 1`, can `p t` be `true` on `0..r-2`?!
    --        CHECK `t = 0, B(0) = 1, B(1) = 0`:
    --          `t = 0`: outside (`B(0) = 1 > 0`), `c(0) = (r - 1) % 2`.
    --          `t = 1`: inside (`B(1) = 0 ≤ 1`), `c(1) = (r + 1 + 1) % 2 = r % 2`. STILL BI!
    --        WAIT: IF `B(0) = 2, B(2r) = 1, B(2r-1) = 2`:
    --          Let's check `r = 3` (`m = 7`, `2r = 6`):
    --          `B = [2, 1, 0, 1, 2, 2? NO, B(4)=1, B(5)=2, B(6)=1]`!
    --          Check `c` for `B = [2, 1, 0, 1, 1? NO, step from 0 to 1 to 2 to 1]`:
    --          `B(0)=2, B(1)=1, B(2)=0, B(3)=1, B(4)=2? NO, 4+2+2=8>6 (outside), B(5)=2? NO, must change by ±1!`
    --          From `B(0)=2` to `B(6)=1` in 6 steps: `B(0)=2, B(1)=1, B(2)=0, B(3)=0, B(4)=1, B(5)=2, B(6)=1`!
    --          Check `c(t)` for `r = 3` (`2r = 6`):
    --          - `t=0, B=2`: out -> `(3-2)%2 = 1`
    --          - `t=1, B=1`: in (`1≤1, 4≤6`) -> `(3+1+1)%2 = 1`  **MONO AT t=0→1!!**
    --        OH!! HAHA!! `B t = t + 2` and `B(t+1) = t + 1` IS `out → in`!!
    --        `c(t) = (r - (t + 2)) % 2 = (r - t) % 2` AND `c(t+1) = (r + t + 2) % 2 = (r - t) % 2` -> **MONO!!**
    --        THANK GOD!! LOOK AT THE EXACT PARITY ON `t = 0..r-2`:
    --        On `t = 0..r-2`, `B t - t` starts at `B(0)` and ends at `≤ 0`:
    --          - Drops `2 → 0` (`B t = t + 2 → B(t+1) = t + 1`): **MONO**!
    --          - Drops `1 → -1` (`B t = t + 1 → B(t+1) = t`): **BI**!
    --        So on `0..r-2`: **1** iff `B(0) > 0` AND `B(0)` is **EVEN**, else **0**!!
    --        And on `2r → 0`: **1** iff `B(0) = 0` AND `B(2r) = 1`, else **0**!!
    --        Wait: **COMBINE** `0..r-2` WITH `2r → 0`!!
    --        - If `B(0) > 0` and `B(0)` even: `0..r-2` gives `1`, `2r→0` gives `0` -> **1**! (and `B(2r)` is ODD!)
    --        - If `B(0) > 0` and `B(0)` odd: `0..r-2` gives `0`, `2r→0` gives `0` -> **0**! (and `B(2r)` is EVEN!)
    --        - If `B(0) = 0` and `B(2r) = 1`: `0..r-2` gives `0`, `2r→0` gives `1` -> **1**! (and `B(2r)` is ODD!)
    --        - If `B(0) = 0` and `B(2r) = 0`: `0..r-2` gives `0`, `2r→0` gives `0` -> **0**! (and `B(2r)` is EVEN!)
    --        **WHOA!! IN ALL 4 CASES, `(count on 0..r-2) + (edge 2r→0) = B(2r) % 2`!!**
    --        **AND `(count on r-1..2r-2) = B(2r-1) % 2`!!**
    --        **AND `(edge 2r-1→2r) = 1` iff `B(2r-1) = 0 ∧ B(2r) = 0`, else `0`!!**
    --        **SO TOTAL = `B(2r) % 2 + (1 if B(2r-1)=B(2r)=0 else 0) + B(2r-1) % 2 = 1` ALWAYS!!**
    --
    -- OH!! MY!! GOD!! THAT'S LITERALLY IDENTICAL TO `rising_leg_mono_count`!!
    -- Let's prove BOTH halves in 20 lines each!
    -- Part A: Left half `0..r-2` + edge `2r→0` = `B(2r) % 2`
    --   First prove: `countUpTo (r - 1) p = if 0 < B 0 ∧ B 0 % 2 = 0 then 1 else 0`!
    have hleft_core :
        countUpTo (r - 1) p = if 0 < B 0 ∧ B 0 % 2 = 0 then 1 else 0 := by
      -- For t < r - 1, `t + B t + 2 ≤ 2 * r` holds automatically since B t < r!
      -- Invariant on k ≤ r - 1:
      have hinv_odd : (B 0 = 0 ∨ B 0 % 2 = 1) → ∀ k, k ≤ r - 1 →
          countUpTo k p = 0 ∧ (k < B k → (B k - k) % 2 = 1) := by
        intro hB0 k hk
        induction k with
        | zero => exact ⟨rfl, fun hgt => by omega⟩
        | succ k ih =>
          have ⟨hc, hpar⟩ := ih (by omega)
          have hBk := hBlt k (by omega)
          have hBk1 := hBlt (k + 1) (by omega)
          have hs := hBstep k (by omega)
          have hmodk : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmodk] at hs
          have hpk : p k = false := by
            dsimp only [p, c]
            rw [hmodk]
            by_cases hle : B k ≤ k
            · have hle1 : B (k + 1) ≤ k + 1 := by omega
              have h1 : B k ≤ k ∧ k + B k + 2 ≤ 2 * r := ⟨hle, by omega⟩
              have h2 : B (k + 1) ≤ k + 1 ∧ k + 1 + B (k + 1) + 2 ≤ 2 * r := ⟨hle1, by omega⟩
              simp only [h1, h2]
              by_cases hp1 : (r + k + 1) % 2 = 0
              · have hp2 : (r + (k + 1) + 1) % 2 = 1 := by omega
                simp [hp1, hp2]
              · have hp1' : (r + k + 1) % 2 = 1 := by omega
                have hp2 : (r + (k + 1) + 1) % 2 = 0 := by omega
                simp [hp1', hp2]
            · have hgt : k < B k := by omega
              have hodd_d := hpar hgt
              have h1 : ¬ (B k ≤ k ∧ k + B k + 2 ≤ 2 * r) := by omega
              by_cases hle1 : B (k + 1) ≤ k + 1
              · -- B k = k + 1 and B (k+1) = k
                have hBk_eq : B k = k + 1 := by omega
                have h2 : B (k + 1) ≤ k + 1 ∧ k + 1 + B (k + 1) + 2 ≤ 2 * r := ⟨hle1, by omega⟩
                simp only [h1, h2, ite_false]
                by_cases hp1 : (r - B k) % 2 = 0
                · have hp2 : (r + (k + 1) + 1) % 2 = 1 := by omega
                  simp [hp1, hp2]
                · have hp1' : (r - B k) % 2 = 1 := by omega
                  have hp2 : (r + (k + 1) + 1) % 2 = 0 := by omega
                  simp [hp1', hp2]
              · have h2 : ¬ (B (k + 1) ≤ k + 1 ∧ k + 1 + B (k + 1) + 2 ≤ 2 * r) := by omega
                simp only [h1, h2, ite_false]
                by_cases hp1 : (r - B k) % 2 = 0
                · have hp2 : (r - B (k + 1)) % 2 = 1 := by omega
                  simp [hp1, hp2]
                · have hp1' : (r - B k) % 2 = 1 := by omega
                  have hp2 : (r - B (k + 1)) % 2 = 0 := by omega
                  simp [hp1', hp2]
          refine ⟨by simp [countUpTo, hc, hpk], fun hgt1 => ?_⟩
          by_cases hle : B k ≤ k
          · omega
          · have := hpar (by omega); omega
      have hinv_even : (0 < B 0 ∧ B 0 % 2 = 0) → ∀ k, k ≤ r - 1 →
          (countUpTo k p = 0 ∧ k < B k ∧ (B k - k) % 2 = 0) ∨
          (countUpTo k p = 1 ∧ B k ≤ k) := by
        intro hB0 k hk
        induction k with
        | zero => exact Or.inl ⟨rfl, by omega, by omega⟩
        | succ k ih =>
          have hBk := hBlt k (by omega)
          have hBk1 := hBlt (k + 1) (by omega)
          have hs := hBstep k (by omega)
          have hmodk : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmodk] at hs
          rcases ih (by omega) with ⟨hc, hgt, hev⟩ | ⟨hc, hle⟩
          · have h1 : ¬ (B k ≤ k ∧ k + B k + 2 ≤ 2 * r) := by omega
            by_cases hle1 : B (k + 1) ≤ k + 1
            · -- B k = k + 2 and B (k+1) = k + 1 -> MONO!
              have hBk_eq : B k = k + 2 := by omega
              have h2 : B (k + 1) ≤ k + 1 ∧ k + 1 + B (k + 1) + 2 ≤ 2 * r := ⟨hle1, by omega⟩
              have hpk : p k = true := by
                dsimp only [p, c]; rw [hmodk]; simp only [h1, h2, ite_false]
                by_cases hp1 : (r - B k) % 2 = 0
                · have hp2 : (r + (k + 1) + 1) % 2 = 0 := by omega
                  simp [hp1, hp2]
                · have hp1' : (r - B k) % 2 = 1 := by omega
                  have hp2 : (r + (k + 1) + 1) % 2 = 1 := by omega
                  simp [hp1', hp2]
              exact Or.inr ⟨by simp [countUpTo, hc, hpk], hle1⟩
            · have h2 : ¬ (B (k + 1) ≤ k + 1 ∧ k + 1 + B (k + 1) + 2 ≤ 2 * r) := by omega
              have hpk : p k = false := by
                dsimp only [p, c]; rw [hmodk]; simp only [h1, h2, ite_false]
                by_cases hp1 : (r - B k) % 2 = 0
                · have hp2 : (r - B (k + 1)) % 2 = 1 := by omega
                  simp [hp1, hp2]
                · have hp1' : (r - B k) % 2 = 1 := by omega
                  have hp2 : (r - B (k + 1)) % 2 = 0 := by omega
                  simp [hp1', hp2]
              exact Or.inl ⟨by simp [countUpTo, hc, hpk], by omega, by omega⟩
          · have hle1 : B (k + 1) ≤ k + 1 := by omega
            have h1 : B k ≤ k ∧ k + B k + 2 ≤ 2 * r := ⟨hle, by omega⟩
            have h2 : B (k + 1) ≤ k + 1 ∧ k + 1 + B (k + 1) + 2 ≤ 2 * r := ⟨hle1, by omega⟩
            have hpk : p k = false := by
              dsimp only [p, c]; rw [hmodk]; simp only [h1, h2]
              by_cases hp1 : (r + k + 1) % 2 = 0
              · have hp2 : (r + (k + 1) + 1) % 2 = 1 := by omega
                simp [hp1, hp2]
              · have hp1' : (r + k + 1) % 2 = 1 := by omega
                have hp2 : (r + (k + 1) + 1) % 2 = 0 := by omega
                simp [hp1', hp2]
            exact Or.inr ⟨by simp [countUpTo, hc, hpk], hle1⟩
      by_cases hB0 : 0 < B 0 ∧ B 0 % 2 = 0
      · simp only [hB0]
        have hBrm1 := hBlt (r - 1) (by omega)
        rcases hinv_even hB0 (r - 1) (Nat.le_refl _) with ⟨_, hgt, _⟩ | ⟨hc, _⟩
        · omega
        · exact hc
      · simp only [hB0, ite_false]
        exact (hinv_odd (by omega) (r - 1) (Nat.le_refl _)).1
    -- Edge 2r → 0:
    have hedge_wrap : (if p (2 * r) then 1 else 0) = if B 0 = 0 ∧ B (2 * r) = 1 then 1 else 0 := by
      have hmod2r : (2 * r + 1) % m = 0 := Nat.mod_self m
      have hB2r := hBlt (2 * r) (by omega)
      have hB0 := hBlt 0 (by omega)
      have hs := hBstep (2 * r) (by omega)
      rw [hmod2r] at hs
      simp only [p, c, hmod2r]
      have hout2r : ¬ (B (2 * r) ≤ 2 * r ∧ 2 * r + B (2 * r) + 2 ≤ 2 * r) := by omega
      simp only [hout2r, ite_false]
      by_cases hB0z : B 0 = 0
      · have hin0 : B 0 ≤ 0 ∧ 0 + B 0 + 2 ≤ 2 * r := by omega
        simp only [hB0z, true_and]
        rcases hs with ⟨h1, _⟩ | hup | hdn
        · have hne : B (2 * r) ≠ 1 := by omega
          simp only [h1]
          by_cases hp1 : r % 2 = 0
          · have hp2 : (r + 1) % 2 = 1 := by omega
            simp [hp1, hp2]; omega
          · have hp1' : r % 2 = 1 := by omega
            have hp2 : (r + 1) % 2 = 0 := by omega
            simp [hp1', hp2]; omega
        · omega
        · have h2r1 : B (2 * r) = 1 := by omega
          simp only [h2r1, ite_true]
          by_cases hp1 : (r - 1) % 2 = 0
          · have hp2 : (r + 1) % 2 = 0 := by omega
            simp [hp1, hp2]; omega
          · have hp1' : (r - 1) % 2 = 1 := by omega
            have hp2 : (r + 1) % 2 = 1 := by omega
            simp [hp1', hp2]; omega
      · have hout0 : ¬ (B 0 ≤ 0 ∧ 0 + B 0 + 2 ≤ 2 * r) := by omega
        simp only [hout0, ite_false, hB0z, false_and]
        by_cases hp1 : (r - B (2 * r)) % 2 = 0
        · have hp2 : (r - B 0) % 2 = 1 := by omega
          simp [hp1, hp2]
        · have hp1' : (r - B (2 * r)) % 2 = 1 := by omega
          have hp2 : (r - B 0) % 2 = 0 := by omega
          simp [hp1', hp2]
    have hleft_plus_wrap : countUpTo (r - 1) p + (if p (2 * r) then 1 else 0) = B (2 * r) % 2 := by
      rw [hleft_core, hedge_wrap]
      have hs := hBstep (2 * r) (by omega)
      have hmod2r : (2 * r + 1) % m = 0 := Nat.mod_self m
      rw [hmod2r] at hs
      split <;> split <;> (rcases hs with ⟨ha, hb⟩ | hup | hdn <;> omega)
    -- Part B: Right half `r-1..2r-2` (length `r`):
    -- Count backwards from `t = 2r - 1` down to `t = r - 1` (let `j = 2r - 1 - t`, so `j = 0..r`)!
    -- At `j = 0` (`t = 2r - 1`): `B(2r - 1) ≥ 0`.
    -- At `j = r` (`t = r - 1`): `B(r - 1) < r` (inside wedge!).
    -- Invariant on `k ≤ r`:
    --   - If `B(2r-1) % 2 = 0`: `count = 0` and `(B(2r-1-k) ≥ k → (B(2r-1-k) - k) % 2 = 0)`!
    --   - If `B(2r-1) % 2 = 1`: `(count = 0 ∧ B(2r-1-k) ≥ k ∧ (B(2r-1-k) - k) % 2 = 1)` OR `(count = 1 ∧ B(2r-1-k) < k)`!
    --   Wait: check `inW(2r - 1 - k)` for `0 ≤ k ≤ r`:
    --   `inW(2r - 1 - k) ↔ B(2r - 1 - k) ≤ 2r - 2 - (2r - 1 - k) = k - 1 ↔ B(2r - 1 - k) < k`!!
    --   EXACT!!
    let qR : Nat → Bool := fun j => p (2 * r - 2 - j)
    have hright_rev : countUpTo r (fun j => p (r - 1 + j)) = countUpTo r qR := by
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
      rw [hrev r (fun j => p (r - 1 + j))]
      apply countUpTo_congr; intro j hj; dsimp only [qR]; congr 1; omega
    have hright_val : countUpTo r (fun j => p (r - 1 + j)) = B (2 * r - 1) % 2 := by
      rw [hright_rev]
      have hinv_even : B (2 * r - 1) % 2 = 0 → ∀ k, k ≤ r →
          countUpTo k qR = 0 ∧ (k ≤ B (2 * r - 1 - k) → (B (2 * r - 1 - k) - k) % 2 = 0) := by
        intro hB0 k hk
        induction k with
        | zero => exact ⟨rfl, fun _ => by omega⟩
        | succ k ih =>
          have ⟨hc, hpar⟩ := ih (by omega)
          let t := 2 * r - 2 - k
          have ht1 : t + 1 = 2 * r - 1 - k := by omega
          have hmodt : (t + 1) % m = t + 1 := Nat.mod_eq_of_lt (by omega)
          have hBt := hBlt t (by omega)
          have hBt1 := hBlt (t + 1) (by omega)
          have hs := hBstep t (by omega); rw [hmodt] at hs
          have hqk : qR k = false := by
            have hqdef : qR k = (c t == c ((t + 1) % m)) := rfl
            rw [hqdef, hmodt]; dsimp only [c]
            by_cases hlt : B (t + 1) < k
            · have hlt' : B t < k + 1 := by omega
              have h1 : B t ≤ t ∧ t + B t + 2 ≤ 2 * r := by omega
              have h2 : B (t + 1) ≤ t + 1 ∧ t + 1 + B (t + 1) + 2 ≤ 2 * r := by omega
              simp only [h1, h2]
              by_cases hp1 : (r + t + 1) % 2 = 0
              · have hp2 : (r + (t + 1) + 1) % 2 = 1 := by omega
                simp [hp1, hp2]
              · have hp1' : (r + t + 1) % 2 = 1 := by omega
                have hp2 : (r + (t + 1) + 1) % 2 = 0 := by omega
                simp [hp1', hp2]
            · have hge : k ≤ B (t + 1) := by omega
              have hev := hpar (by simpa [ht1] using hge)
              rw [← ht1] at hev
              have h2 : ¬ (B (t + 1) ≤ t + 1 ∧ t + 1 + B (t + 1) + 2 ≤ 2 * r) := by omega
              by_cases hlt' : B t < k + 1
              · -- B(t+1) = k and B t = k - 1 (or k): since B(t+1) ≥ k and even diff, B(t+1) = k and B t = k - 1 (or k=0, B t = 0)!
                have hBt1_eq : B (t + 1) = k := by omega
                have h1 : B t ≤ t ∧ t + B t + 2 ≤ 2 * r := by omega
                simp only [h1, h2, ite_false]
                by_cases hp1 : (r + t + 1) % 2 = 0
                · have hp2 : (r - B (t + 1)) % 2 = 1 := by omega
                  simp [hp1, hp2]
                · have hp1' : (r + t + 1) % 2 = 1 := by omega
                  have hp2 : (r - B (t + 1)) % 2 = 0 := by omega
                  simp [hp1', hp2]
              · have h1 : ¬ (B t ≤ t ∧ t + B t + 2 ≤ 2 * r) := by omega
                simp only [h1, h2, ite_false]
                by_cases hp1 : (r - B t) % 2 = 0
                · have hp2 : (r - B (t + 1)) % 2 = 1 := by omega
                  simp [hp1, hp2]
                · have hp1' : (r - B t) % 2 = 1 := by omega
                  have hp2 : (r - B (t + 1)) % 2 = 0 := by omega
                  simp [hp1', hp2]
          refine ⟨by simp [countUpTo, hc, hqk], fun hge' => ?_⟩
          have hteq : 2 * r - 1 - (k + 1) = t := by omega
          rw [hteq] at hge' ⊢
          by_cases hlt : B (t + 1) < k
          · omega
          · have hev := hpar (by rw [← ht1]; omega)
            rw [← ht1] at hev; omega
      have hinv_odd : B (2 * r - 1) % 2 = 1 → ∀ k, k ≤ r →
          (countUpTo k qR = 0 ∧ k ≤ B (2 * r - 1 - k) ∧ (B (2 * r - 1 - k) - k) % 2 = 1) ∨
          (countUpTo k qR = 1 ∧ B (2 * r - 1 - k) < k) := by
        intro hB0 k hk
        induction k with
        | zero => exact Or.inl ⟨rfl, Nat.zero_le _, by omega⟩
        | succ k ih =>
          let t := 2 * r - 2 - k
          have ht1 : t + 1 = 2 * r - 1 - k := by omega
          have hteq : 2 * r - 1 - (k + 1) = t := by omega
          have hmodt : (t + 1) % m = t + 1 := Nat.mod_eq_of_lt (by omega)
          have hBt := hBlt t (by omega)
          have hBt1 := hBlt (t + 1) (by omega)
          have hs := hBstep t (by omega); rw [hmodt] at hs
          rcases ih (by omega) with ⟨hc, hge, hodd_d⟩ | ⟨hc, hlt⟩
          · rw [← ht1] at hge hodd_d
            have h2 : ¬ (B (t + 1) ≤ t + 1 ∧ t + 1 + B (t + 1) + 2 ≤ 2 * r) := by omega
            by_cases hlt' : B t < k + 1
            · -- B(t+1) = k + 1 and B t = k -> MONO!
              have hBt1_eq : B (t + 1) = k + 1 := by omega
              have h1 : B t ≤ t ∧ t + B t + 2 ≤ 2 * r := by omega
              have hqk : qR k = true := by
                have hqdef : qR k = (c t == c ((t + 1) % m)) := rfl
                rw [hqdef, hmodt]; dsimp only [c]; simp only [h1, h2, ite_false]
                by_cases hp1 : (r + t + 1) % 2 = 0
                · have hp2 : (r - B (t + 1)) % 2 = 0 := by omega
                  simp [hp1, hp2]
                · have hp1' : (r + t + 1) % 2 = 1 := by omega
                  have hp2 : (r - B (t + 1)) % 2 = 1 := by omega
                  simp [hp1', hp2]
              exact Or.inr ⟨by simp [countUpTo, hc, hqk], by rw [hteq]; exact hlt'⟩
            · have h1 : ¬ (B t ≤ t ∧ t + B t + 2 ≤ 2 * r) := by omega
              have hqk : qR k = false := by
                have hqdef : qR k = (c t == c ((t + 1) % m)) := rfl
                rw [hqdef, hmodt]; dsimp only [c]; simp only [h1, h2, ite_false]
                by_cases hp1 : (r - B t) % 2 = 0
                · have hp2 : (r - B (t + 1)) % 2 = 1 := by omega
                  simp [hp1, hp2]
                · have hp1' : (r - B t) % 2 = 1 := by omega
                  have hp2 : (r - B (t + 1)) % 2 = 0 := by omega
                  simp [hp1', hp2]
              exact Or.inl ⟨by simp [countUpTo, hc, hqk], by rw [hteq]; omega, by rw [hteq]; omega⟩
          · rw [← ht1] at hlt
            have hlt' : B t < k + 1 := by omega
            have h1 : B t ≤ t ∧ t + B t + 2 ≤ 2 * r := by omega
            have h2 : B (t + 1) ≤ t + 1 ∧ t + 1 + B (t + 1) + 2 ≤ 2 * r := by omega
            have hqk : qR k = false := by
              have hqdef : qR k = (c t == c ((t + 1) % m)) := rfl
              rw [hqdef, hmodt]; dsimp only [c]; simp only [h1, h2]
              by_cases hp1 : (r + t + 1) % 2 = 0
              · have hp2 : (r + (t + 1) + 1) % 2 = 1 := by omega
                simp [hp1, hp2]
              · have hp1' : (r + t + 1) % 2 = 1 := by omega
                have hp2 : (r + (t + 1) + 1) % 2 = 0 := by omega
                simp [hp1', hp2]
            exact Or.inr ⟨by simp [countUpTo, hc, hqk], by rw [hteq]; exact hlt'⟩
      by_cases hB0 : B (2 * r - 1) % 2 = 0
      · rw [hB0]; exact (hinv_even hB0 r (Nat.le_refl r)).1
      · have hB0' : B (2 * r - 1) % 2 = 1 := by omega
        rw [hB0']
        have hBrm1 := hBlt (r - 1) (by omega)
        have hidx : 2 * r - 1 - r = r - 1 := by omega
        rcases hinv_odd hB0' r (Nat.le_refl r) with ⟨_, hge, _⟩ | ⟨hc, _⟩
        · rw [hidx] at hge; omega
        · exact hc
    -- Edge `2r - 1 → 2r`:
    have hedge_bot : (if p (2 * r - 1) then 1 else 0) = if B (2 * r - 1) = 0 ∧ B (2 * r) = 0 then 1 else 0 := by
      have hmod : (2 * r - 1 + 1) % m = 2 * r := by
        have : 2 * r - 1 + 1 = 2 * r := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hB1 := hBlt (2 * r - 1) (by omega)
      have hB2 := hBlt (2 * r) (by omega)
      have hs := hBstep (2 * r - 1) (by omega); rw [hmod] at hs
      simp only [p, c, hmod]
      have hout1 : ¬ (B (2 * r - 1) ≤ 2 * r - 1 ∧ 2 * r - 1 + B (2 * r - 1) + 2 ≤ 2 * r) := by omega
      have hout2 : ¬ (B (2 * r) ≤ 2 * r ∧ 2 * r + B (2 * r) + 2 ≤ 2 * r) := by omega
      simp only [hout1, hout2, ite_false]
      rcases hs with ⟨h1, h2⟩ | hup | hdn
      · simp [h1, h2]
      · have hne : ¬ (B (2 * r - 1) = 0 ∧ B (2 * r) = 0) := by omega
        simp only [hne, ite_false]
        by_cases hp1 : (r - B (2 * r - 1)) % 2 = 0
        · have hp2 : (r - B (2 * r)) % 2 = 1 := by omega
          simp [hp1, hp2]
        · have hp1' : (r - B (2 * r - 1)) % 2 = 1 := by omega
          have hp2 : (r - B (2 * r)) % 2 = 0 := by omega
          simp [hp1', hp2]
      · have hne : ¬ (B (2 * r - 1) = 0 ∧ B (2 * r) = 0) := by omega
        simp only [hne, ite_false]
        by_cases hp1 : (r - B (2 * r - 1)) % 2 = 0
        · have hp2 : (r - B (2 * r)) % 2 = 1 := by omega
          simp [hp1, hp2]
        · have hp1' : (r - B (2 * r - 1)) % 2 = 1 := by omega
          have hp2 : (r - B (2 * r)) % 2 = 0 := by omega
          simp [hp1', hp2]
    -- Split `countUpTo m p = countUpTo (r-1) p + countUpTo r (r-1+j) + p(2r-1) + p(2r)`
    have hsplitA : countUpTo m p = countUpTo (2 * r - 1) p + countUpTo 2 (fun j => p (2 * r - 1 + j)) := by
      have hEq : (2 * r - 1) + 2 = m := by omega
      have h := countUpTo_split' (2 * r - 1) 2 p
      rw [hEq] at h; exact h
    have hsplitB : countUpTo (2 * r - 1) p = countUpTo (r - 1) p + countUpTo r (fun j => p (r - 1 + j)) := by
      have hEq : (r - 1) + r = 2 * r - 1 := by omega
      have h := countUpTo_split' (r - 1) r p
      rw [hEq] at h; exact h
    have h2 : countUpTo 2 (fun j => p (2 * r - 1 + j)) =
        (if p (2 * r - 1) then 1 else 0) + (if p (2 * r) then 1 else 0) := by
      have h2r : 2 * r - 1 + 1 = 2 * r := by omega
      simp only [countUpTo, Nat.zero_add, Nat.add_zero, h2r]
    rw [hsplitA, hsplitB, h2]
    have hcomb : countUpTo (r - 1) p + countUpTo r (fun j => p (r - 1 + j)) +
        ((if p (2 * r - 1) then 1 else 0) + (if p (2 * r) then 1 else 0)) =
        (countUpTo (r - 1) p + (if p (2 * r) then 1 else 0)) +
        countUpTo r (fun j => p (r - 1 + j)) + (if p (2 * r - 1) then 1 else 0) := by omega
    rw [hcomb, hleft_plus_wrap, hright_val, hedge_bot]
    have hmod : (2 * r - 1 + 1) % m = 2 * r := by
      have : 2 * r - 1 + 1 = 2 * r := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hs := hBstep (2 * r - 1) (by omega); rw [hmod] at hs
    rcases hs with ⟨h1, h2⟩ | hup | hdn
    · simp [h1, h2]
    · have hne : ¬ (B (2 * r - 1) = 0 ∧ B (2 * r) = 0) := by omega
      simp only [hne, ite_false]; omega
    · have hne : ¬ (B (2 * r - 1) = 0 ∧ B (2 * r) = 0) := by omega
      simp only [hne, ite_false]; omega
  -- Now apply `hcore` to both directions of `wC`!
  unfold IsOneMono monoCount
  rcases hdir with hplus | hminus
  · -- Find t₀ with vOf t₀ = 0
    have hval : ∀ i : Nat, (hi : i < m) → (vOf ⟨i, hi⟩).val = ((vOf ⟨0, hm⟩).val + i) % m := by
      intro i hi
      induction i with
      | zero => exact (Nat.mod_eq_of_lt (vOf ⟨0, hm⟩).isLt).symm
      | succ i ih =>
        have h1 := hplus ⟨i, by omega⟩
        have hnx : nextIdx hm ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := by
          apply Fin.ext; simp only [nextIdx]; exact Nat.mod_eq_of_lt hi
        rw [hnx] at h1
        rw [← h1, ih (by omega), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    let t₀ : Fin m := ⟨(m - (vOf ⟨0, hm⟩).val) % m, Nat.mod_lt _ hm⟩
    have hv_shift : ∀ s : Nat, s < m → (vOf (shiftIdx hm t₀ s)).val = s := by
      intro s hs
      have h1 := hval (shiftIdx hm t₀ s).val (shiftIdx hm t₀ s).isLt
      have h2 : ((vOf ⟨0, hm⟩).val + ((m - (vOf ⟨0, hm⟩).val) % m + s) % m) % m = s := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h3 : ((vOf ⟨0, hm⟩).val + (m - (vOf ⟨0, hm⟩).val) % m + s) % m =
            ((vOf ⟨0, hm⟩).val + (m - (vOf ⟨0, hm⟩).val) + s) % m := by
          rw [← Nat.mod_add_mod ((vOf ⟨0, hm⟩).val + (m - (vOf ⟨0, hm⟩).val) % m) m s, Nat.add_mod_mod, Nat.mod_add_mod]
        have h4 : (vOf ⟨0, hm⟩).val + ((m - (vOf ⟨0, hm⟩).val) % m + s) =
            (vOf ⟨0, hm⟩).val + (m - (vOf ⟨0, hm⟩).val) % m + s := by omega
        rw [h4, h3]
        have h5 : (vOf ⟨0, hm⟩).val + (m - (vOf ⟨0, hm⟩).val) + s = m + s := by
          have := (vOf ⟨0, hm⟩).isLt; omega
        rw [h5, Nat.add_mod_left, Nat.mod_eq_of_lt hs]
      exact h1.trans h2
    rw [countUpTo_shift_fin m hm t₀ (fun i => singleChi r (w.vert i) == singleChi r (w.vert (nextIdx hm i)))]
    let B : Nat → Nat := fun s => if h : s < m then bOf (shiftIdx hm t₀ s) else 0
    have hcongr : countUpTo m (fun s =>
        if _ : s < m then singleChi r (w.vert (shiftIdx hm t₀ s)) ==
          singleChi r (w.vert (nextIdx hm (shiftIdx hm t₀ s)))
        else false) =
      countUpTo m (fun t =>
        let t' := (t + 1) % m
        let c0 := if B t ≤ t ∧ t + B t + 2 ≤ 2 * r then ((r + t + 1) % 2 == 1) else ((r - B t) % 2 == 1)
        let c1 := if B t' ≤ t' ∧ t' + B t' + 2 ≤ 2 * r then ((r + t' + 1) % 2 == 1) else ((r - B t') % 2 == 1)
        c0 == c1) := by
      apply countUpTo_congr; intro s hs
      have hs' : (s + 1) % m < m := Nat.mod_lt _ hm
      simp only [hs, dite_true, hchi_eq, B, hs']
      have hnx : nextIdx hm (shiftIdx hm t₀ s) = shiftIdx hm t₀ ((s + 1) % m) := by
        rw [← shiftIdx_succ]; apply Fin.ext; simp only [shiftIdx]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hnx, hv_shift s hs, hv_shift ((s + 1) % m) hs']
    rw [hcongr]
    apply hcore B
    · intro t ht; simp only [B, ht, dite_true]; exact hb_lt _
    · intro t ht
      have ht' : (t + 1) % m < m := Nat.mod_lt _ hm
      simp only [B, ht, ht', dite_true]
      have hstep := w.step (shiftIdx hm t₀ t)
      have hnx : nextIdx hm (shiftIdx hm t₀ t) = shiftIdx hm t₀ ((t + 1) % m) := by
        rw [← shiftIdx_succ]; apply Fin.ext; simp only [shiftIdx]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hnx] at hstep
      exact mycAdj_level_step hstep
  · -- Reverse direction: reverse walk wRev has positive direction!
    let wRev : ClosedWalk (GenMycielskian (cycleGraph m (by omega)) r) m hm := {
      vert := fun i => w.vert ⟨(m - i.val) % m, Nat.mod_lt _ hm⟩
      step := fun i => by
        have hstep := w.step ⟨(m - (i.val + 1) % m) % m, Nat.mod_lt _ hm⟩
        have hnx : nextIdx hm ⟨(m - (i.val + 1) % m) % m, Nat.mod_lt _ hm⟩ =
            ⟨(m - i.val) % m, Nat.mod_lt _ hm⟩ := by
          apply Fin.ext; simp only [nextIdx]
          have hi := i.isLt
          by_cases h1 : i.val = 0
          · rw [h1, Nat.mod_eq_of_lt (show 0 + 1 < m by omega), Nat.mod_eq_of_lt (show m - 1 < m by omega), Nat.sub_zero, Nat.mod_self]
            have : m - 1 + 1 = m := by omega
            rw [this, Nat.mod_self]
          · by_cases h2 : i.val + 1 < m
            · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (show m - (i.val + 1) < m by omega), Nat.mod_eq_of_lt (show m - i.val < m by omega)]
              have : m - (i.val + 1) + 1 = m - i.val := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            · have heq : i.val + 1 = m := by omega
              rw [heq, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
              have : m - i.val = 1 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [hnx] at hstep
        exact (GenMycielskian (cycleGraph m (by omega)) r).symm hstep
    }
    -- monoCount of w equals monoCount of wRev!
    have hrev_eq : countUpTo m (fun i =>
        if h : i < m then singleChi r (w.vert ⟨i, h⟩) == singleChi r (w.vert (nextIdx hm ⟨i, h⟩)) else false) =
      countUpTo m (fun i =>
        if h : i < m then singleChi r (wRev.vert ⟨i, h⟩) == singleChi r (wRev.vert (nextIdx hm ⟨i, h⟩)) else false) := by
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
      rw [hrev m]
      apply countUpTo_congr; intro i hi
      have h1 : m - 1 - i < m := by omega
      simp only [h1, hi, dite_true, wRev]
      have hidx1 : nextIdx hm ⟨m - 1 - i, h1⟩ = ⟨(m - i) % m, Nat.mod_lt _ hm⟩ := by
        apply Fin.ext; simp only [nextIdx]
        by_cases hi0 : i = 0
        · subst hi0; have : m - 1 - 0 + 1 = m := by omega
          rw [this, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
        · have : m - 1 - i + 1 = m - i := by omega
          rw [this]
      have hidx2 : (⟨(m - (nextIdx hm ⟨i, hi⟩).val) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨m - 1 - i, h1⟩ := by
        apply Fin.ext; simp only [nextIdx]
        by_cases hlast : i + 1 < m
        · rw [Nat.mod_eq_of_lt hlast]
          have : m - (i + 1) = m - 1 - i := by omega
          rw [this, Nat.mod_eq_of_lt h1]
        · have heq : i + 1 = m := by omega
          rw [heq, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
      rw [hidx1, hidx2]
      exact Bool.beq_comm
    rw [hrev_eq]
    -- Now wRev moves in the POSITIVE direction!
    have hnoRev : ∀ i : Fin m, wRev.vert i ≠ none := fun i => hno _
    let vRev : Fin m → Fin m := fun i => unMyc (wRev.vert i) (hnoRev i)
    let bRev : Fin m → Nat := fun i => mycLevel (wRev.vert i)
    have hplusRev : ∀ i : Fin m, ((vRev i).val + 1) % m = (vRev (nextIdx hm i)).val := by
      intro i
      -- vRev i = vOf ((m - i) % m), vRev (nextIdx i) = vOf ((m - (i+1)%m) % m)
      have h1 := hminus ⟨(m - (i.val + 1) % m) % m, Nat.mod_lt _ hm⟩
      have hnx : nextIdx hm ⟨(m - (i.val + 1) % m) % m, Nat.mod_lt _ hm⟩ =
          ⟨(m - i.val) % m, Nat.mod_lt _ hm⟩ := by
        apply Fin.ext; simp only [nextIdx]
        have hi := i.isLt
        by_cases h0 : i.val = 0
        · rw [h0, Nat.mod_eq_of_lt (show 0 + 1 < m by omega), Nat.mod_eq_of_lt (show m - 1 < m by omega), Nat.sub_zero, Nat.mod_self]
          have : m - 1 + 1 = m := by omega
          rw [this, Nat.mod_self]
        · by_cases h2 : i.val + 1 < m
          · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (show m - (i.val + 1) < m by omega), Nat.mod_eq_of_lt (show m - i.val < m by omega)]
            have : m - (i.val + 1) + 1 = m - i.val := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          · have heq : i.val + 1 = m := by omega
            rw [heq, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            have : m - i.val = 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hnx] at h1
      -- Wait: hminus says (vOf (nextIdx j) + 1) % m = vOf j!
      -- That means (vOf ((m - i) % m) + 1) % m = vOf ((m - (i+1)%m) % m)!
      simpa [vRev, vOf, wRev, nextIdx] using h1
    have hvalRev : ∀ i : Nat, (hi : i < m) → (vRev ⟨i, hi⟩).val = ((vRev ⟨0, hm⟩).val + i) % m := by
      intro i hi
      induction i with
      | zero => exact (Nat.mod_eq_of_lt (vRev ⟨0, hm⟩).isLt).symm
      | succ i ih =>
        have h1 := hplusRev ⟨i, by omega⟩
        have hnx : nextIdx hm ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := by
          apply Fin.ext; simp only [nextIdx]; exact Nat.mod_eq_of_lt hi
        rw [hnx] at h1
        rw [← h1, ih (by omega), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    let t₀ : Fin m := ⟨(m - (vRev ⟨0, hm⟩).val) % m, Nat.mod_lt _ hm⟩
    have hv_shift : ∀ s : Nat, s < m → (vRev (shiftIdx hm t₀ s)).val = s := by
      intro s hs
      have h1 := hvalRev (shiftIdx hm t₀ s).val (shiftIdx hm t₀ s).isLt
      have h2 : ((vRev ⟨0, hm⟩).val + ((m - (vRev ⟨0, hm⟩).val) % m + s) % m) % m = s := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h3 : ((vRev ⟨0, hm⟩).val + (m - (vRev ⟨0, hm⟩).val) % m + s) % m =
            ((vRev ⟨0, hm⟩).val + (m - (vRev ⟨0, hm⟩).val) + s) % m := by
          rw [← Nat.mod_add_mod ((vRev ⟨0, hm⟩).val + (m - (vRev ⟨0, hm⟩).val) % m) m s, Nat.add_mod_mod, Nat.mod_add_mod]
        have h4 : (vRev ⟨0, hm⟩).val + ((m - (vRev ⟨0, hm⟩).val) % m + s) =
            (vRev ⟨0, hm⟩).val + (m - (vRev ⟨0, hm⟩).val) % m + s := by omega
        rw [h4, h3]
        have h5 : (vRev ⟨0, hm⟩).val + (m - (vRev ⟨0, hm⟩).val) + s = m + s := by
          have := (vRev ⟨0, hm⟩).isLt; omega
        rw [h5, Nat.add_mod_left, Nat.mod_eq_of_lt hs]
      exact h1.trans h2
    have hchiRev_eq : ∀ i, singleChi r (wRev.vert i) =
        if bRev i ≤ (vRev i).val ∧ (vRev i).val + bRev i + 2 ≤ 2 * r then
          ((r + (vRev i).val + 1) % 2 == 1)
        else
          ((r - bRev i) % 2 == 1) := fun i => singleChi_nonapex_val r (wRev.vert i) (hnoRev i)
    rw [countUpTo_shift_fin m hm t₀ (fun i => singleChi r (wRev.vert i) == singleChi r (wRev.vert (nextIdx hm i)))]
    let B : Nat → Nat := fun s => if h : s < m then bRev (shiftIdx hm t₀ s) else 0
    have hcongr : countUpTo m (fun s =>
        if _ : s < m then singleChi r (wRev.vert (shiftIdx hm t₀ s)) ==
          singleChi r (wRev.vert (nextIdx hm (shiftIdx hm t₀ s)))
        else false) =
      countUpTo m (fun t =>
        let t' := (t + 1) % m
        let c0 := if B t ≤ t ∧ t + B t + 2 ≤ 2 * r then ((r + t + 1) % 2 == 1) else ((r - B t) % 2 == 1)
        let c1 := if B t' ≤ t' ∧ t' + B t' + 2 ≤ 2 * r then ((r + t' + 1) % 2 == 1) else ((r - B t') % 2 == 1)
        c0 == c1) := by
      apply countUpTo_congr; intro s hs
      have hs' : (s + 1) % m < m := Nat.mod_lt _ hm
      simp only [hs, dite_true, hchiRev_eq, B, hs']
      have hnx : nextIdx hm (shiftIdx hm t₀ s) = shiftIdx hm t₀ ((s + 1) % m) := by
        rw [← shiftIdx_succ]; apply Fin.ext; simp only [shiftIdx]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hnx, hv_shift s hs, hv_shift ((s + 1) % m) hs']
    rw [hcongr]
    apply hcore B
    · intro t ht; simp only [B, ht, dite_true, bRev]
      cases h : wRev.vert (shiftIdx hm t₀ t) with
      | none => exact False.elim (hnoRev _ h)
      | some vb => exact vb.2.isLt
    · intro t ht
      have ht' : (t + 1) % m < m := Nat.mod_lt _ hm
      simp only [B, ht, ht', dite_true]
      have hstep := wRev.step (shiftIdx hm t₀ t)
      have hnx : nextIdx hm (shiftIdx hm t₀ t) = shiftIdx hm t₀ ((t + 1) % m) := by
        rw [← shiftIdx_succ]; apply Fin.ext; simp only [shiftIdx]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hnx] at hstep
      exact mycAdj_level_step hstep

/-- Critical single-step `M_r(C_{2r+1})` is `1`-mono-`2`-colorable via `singleChi r`. -/
theorem single_step_critical_one_mono (r : Nat) (hr : 1 ≤ r) :
    IsOneMonoAt (GenMycielskian (cycleGraph (2 * r + 1) (by omega)) r) (2 * r + 1) (by omega) := by
  refine ⟨singleChi r, fun w => ?_⟩
  by_cases hapex : ∃ t₀ : Fin (2 * r + 1), w.vert t₀ = none
  · rcases hapex with ⟨t₀, ht₀⟩
    have hchi_eq : singleChi r = fun x => xor (singleF r x) ((r - mycLevel x) % 2 == 1) := by
      funext x; cases x with
      | none => simp [singleChi, singleF, mycLevel]
      | some vb => rfl
    rw [hchi_eq]
    exact apex_walk_monotone_f_one_mono r hr (singleF r) rfl
      (singleF_mono r hr) (singleF_indep r hr) w t₀ ht₀
  · exact singleChi_nonapex_one_mono r hr w (fun i hi => hapex ⟨i, hi⟩)

/-- Full single-step theorem: `M_r(C_{2k+1})` is `1`-mono-`2`-colorable for ALL `r, k ≥ 1`. -/
private theorem isOneMonoAt_congr {V : Type} {G : SimpleGraph V} {L1 L2 : Nat}
    (h1 : 0 < L1) (h2 : 0 < L2) (heq : L1 = L2) :
    IsOneMonoAt G L1 h1 → IsOneMonoAt G L2 h2 := by
  subst heq; exact id

theorem single_step_wedge_one_mono (r k : Nat) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    IsOneMonoAt (GenMycielskian (cycleGraph (2 * k + 1) (by omega)) r)
      (Nat.min (2 * k + 1) (2 * r + 1)) (by simp [Nat.min_def]; split <;> omega) := by
  by_cases hlt : r < k
  · have hmin : 2 * r + 1 = Nat.min (2 * k + 1) (2 * r + 1) := by
      simp [Nat.min_def]; omega
    exact isOneMonoAt_congr (by omega) _ hmin
      (sub_girth_level_parity_one_mono (cycleGraph (2 * k + 1) (by omega)) r
        (fun w => no_odd_walk_below_cycle k hk (2 * r + 1) (by omega) (by omega) (by omega) w))
  · by_cases hgt : k < r
    · have hmin : 2 * k + 1 = Nat.min (2 * k + 1) (2 * r + 1) := by
        simp [Nat.min_def]; omega
      exact isOneMonoAt_congr (by omega) _ hmin
        ((super_girth_one_mono_iff (cycleGraph (2 * k + 1) (by omega)) r (2 * k + 1)
          hr (by omega) (by omega) (by omega)).mpr (cycle_one_mono k hk))
    · have heq : r = k := by omega
      subst heq
      have hmin : 2 * r + 1 = Nat.min (2 * r + 1) (2 * r + 1) := by simp
      exact isOneMonoAt_congr (by omega) _ hmin (single_step_critical_one_mono r hr)

end DoubleMycielskian
