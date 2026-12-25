import Statement
import Dichotomy

/-!
# Theorem 1: Universal Sub-Girth Double-Mycielskian Theorem

For every `r ≥ 1` and every finite simple graph `H` with `NoOddWalkBelow H (2*r + 2)`,
the doubly iterated generalized Mycielskian `M_r(M_r(H))` is `1`-mono-`2`-colorable
at length `2*r + 1` via the height-parity coloring `max(a, b) mod 2`.
Also includes `no_odd_walk_below_genMyc` and `no_odd_walk_below_cycle`.
-/

namespace DoubleMycielskian

open IteratedMycielskian

private theorem nmax_left {a b : Nat} (h : b ≤ a) : Nat.max a b = a := by
  show (if a ≤ b then b else a) = a
  split <;> omega

private theorem nmax_right {a b : Nat} (h : a ≤ b) : Nat.max a b = b := by
  show (if a ≤ b then b else a) = b
  split <;> omega

private theorem nmax_comm (a b : Nat) : Nat.max a b = Nat.max b a := by
  show (if a ≤ b then b else a) = (if b ≤ a then a else b)
  split <;> split <;> omega

/-- Helper: extract underlying vertex when a `MycVert` is not `none`. -/
def unMyc {V : Type} {r : Nat} (x : MycVert V r) (hx : x ≠ none) : V :=
  match x with
  | none => False.elim (hx rfl)
  | some (v, _) => v

theorem unMyc_adj {V : Type} {H : SimpleGraph V} {r : Nat} {x y : MycVert V r}
    (hx : x ≠ none) (hy : y ≠ none) (hadj : (GenMycielskian H r).adj x y) :
    H.adj (unMyc x hx) (unMyc y hy) := by
  cases x with
  | none => exact False.elim (hx rfl)
  | some ui =>
    cases y with
    | none => exact False.elim (hy rfl)
    | some vj => exact hadj.1

/-- `M_r(H)` has no odd closed walk shorter than `min(g, 2*r + 1)` when `H` has
    no odd closed walk shorter than `g`. -/
theorem no_odd_walk_below_genMyc {V : Type} (H : SimpleGraph V) (r g : Nat)
    (_hr : 0 < r) (hH : NoOddWalkBelow H g) :
    NoOddWalkBelow (GenMycielskian H r) (Nat.min g (2 * r + 1)) := by
  intro L hL hodd hlt w
  have hlt_g : L < g := Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
  have hlt_r : L < 2 * r + 1 := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
  by_cases hapex : ∃ i : Fin L, w.vert i = none
  · rcases hapex with ⟨ia, hia⟩
    obtain ⟨i0, hi0_0, hi0_1⟩ := odd_walk_has_level0 hodd w
    have hlen := walk_apex_level0_len w ia i0 hia hi0_0 hi0_1
    omega
  · have hno : ∀ i : Fin L, w.vert i ≠ none := fun i hi => hapex ⟨i, hi⟩
    let wH : ClosedWalk H L hL := {
      vert := fun i => unMyc (w.vert i) (hno i)
      step := fun i => unMyc_adj (hno i) (hno (nextIdx hL i)) (w.step i)
    }
    exact hH L hL hodd hlt_g wH

/-- Helper recursive lift for walks on `C_{2k+1}`. -/
def cycleWalkLift {L m : Nat} (hL : 0 < L) (hm : 3 ≤ m)
    (w : ClosedWalk (cycleGraph m hm) L hL) : Nat → Int
  | 0 => ((w.vert ⟨0, hL⟩).val : Int)
  | t + 1 =>
    let i : Fin L := ⟨t % L, Nat.mod_lt _ hL⟩
    let u := (w.vert i).val
    let v := (w.vert (nextIdx hL i)).val
    cycleWalkLift hL hm w t + (if (u + 1) % m = v then 1 else -1)

/-- `C_{2k+1}` has no odd closed walk shorter than `2k + 1`. -/
theorem no_odd_walk_below_cycle (k : Nat) (hk : 1 ≤ k) :
    NoOddWalkBelow (cycleGraph (2 * k + 1) (by omega)) (2 * k + 1) := by
  intro L hL hodd hlt w
  let m : Nat := 2 * k + 1
  have hm3 : 3 ≤ m := by omega
  have hlift_div : ∀ t : Nat, ∃ q : Int,
      cycleWalkLift hL hm3 w t = q * (m : Int) + ((w.vert ⟨t % L, Nat.mod_lt _ hL⟩).val : Int) := by
    intro t
    induction t with
    | zero =>
      refine ⟨0, ?_⟩
      simp [cycleWalkLift]
    | succ t ih =>
      rcases ih with ⟨q, hq⟩
      simp only [cycleWalkLift]
      have hidx : nextIdx hL ⟨t % L, Nat.mod_lt _ hL⟩ = ⟨(t + 1) % L, Nat.mod_lt _ hL⟩ := by
        apply Fin.ext; simp only [nextIdx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hstep := w.step ⟨t % L, Nat.mod_lt _ hL⟩
      rw [hidx] at hstep
      rw [hidx]
      have hu := (w.vert ⟨t % L, Nat.mod_lt _ hL⟩).isLt
      have hv := (w.vert ⟨(t + 1) % L, Nat.mod_lt _ hL⟩).isLt
      split
      · rename_i hplus
        by_cases hwrap : (w.vert ⟨t % L, Nat.mod_lt _ hL⟩).val + 1 < m
        · rw [Nat.mod_eq_of_lt hwrap] at hplus
          refine ⟨q, ?_⟩; omega
        · have heq : (w.vert ⟨t % L, Nat.mod_lt _ hL⟩).val + 1 = m := by omega
          rw [heq, Nat.mod_self] at hplus
          refine ⟨q + 1, ?_⟩
          have : (q + 1) * (m : Int) = q * (m : Int) + (m : Int) := Int.add_mul q 1 (m : Int) |>.trans (by omega)
          omega
      · rename_i hnotplus
        have hminus : ((w.vert ⟨(t + 1) % L, Nat.mod_lt _ hL⟩).val + 1) % m =
            (w.vert ⟨t % L, Nat.mod_lt _ hL⟩).val := by
          rcases hstep with h1 | h2
          · exact False.elim (hnotplus h1)
          · exact h2
        by_cases hwrap : (w.vert ⟨(t + 1) % L, Nat.mod_lt _ hL⟩).val + 1 < m
        · rw [Nat.mod_eq_of_lt hwrap] at hminus
          refine ⟨q, ?_⟩; omega
        · have heq : (w.vert ⟨(t + 1) % L, Nat.mod_lt _ hL⟩).val + 1 = m := by omega
          rw [heq, Nat.mod_self] at hminus
          refine ⟨q - 1, ?_⟩
          have : (q - 1) * (m : Int) = q * (m : Int) - (m : Int) := Int.sub_mul q 1 (m : Int) |>.trans (by omega)
          omega
  have hlift_parity : ∀ t : Nat,
      (cycleWalkLift hL hm3 w t - cycleWalkLift hL hm3 w 0) % 2 = (t % 2 : Nat) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      simp only [cycleWalkLift] at ih ⊢
      split <;> omega
  have hlift_bound : ∀ t : Nat,
      -(t : Int) ≤ cycleWalkLift hL hm3 w t - cycleWalkLift hL hm3 w 0 ∧
      cycleWalkLift hL hm3 w t - cycleWalkLift hL hm3 w 0 ≤ (t : Int) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      simp only [cycleWalkLift] at ih ⊢
      split <;> omega
  rcases hlift_div L with ⟨q, hqL⟩
  have hveq : (w.vert ⟨L % L, Nat.mod_lt _ hL⟩).val = (w.vert ⟨0, hL⟩).val := by
    congr 1; apply Fin.ext; simp [Nat.mod_self]
  have hdiff : cycleWalkLift hL hm3 w L - cycleWalkLift hL hm3 w 0 = q * (m : Int) := by
    simp only [cycleWalkLift] at hqL ⊢
    rw [hveq] at hqL
    omega
  have hpar := hlift_parity L
  rw [hodd, hdiff] at hpar
  have hbd := hlift_bound L
  rw [hdiff] at hbd
  -- Since |q * m| ≤ L < m, q must be 0, contradicting (q * m) % 2 = 1!
  have hq0 : q = 0 := by
    by_cases hpos : 1 ≤ q
    · have : (m : Int) ≤ q * (m : Int) := by
        have := Int.mul_le_mul_of_nonneg_right hpos (show (0 : Int) ≤ (m : Int) by omega)
        simpa using this
      omega
    · by_cases hneg : q ≤ -1
      · have : q * (m : Int) ≤ -(m : Int) := by
          have := Int.mul_le_mul_of_nonneg_right hneg (show (0 : Int) ≤ (m : Int) by omega)
          simpa using this
        omega
      · omega
  rw [hq0] at hpar
  simp at hpar

/-- Auxiliary: `countUpTo` split. -/
private theorem countUpTo_split (n m : Nat) (p : Nat → Bool) :
    countUpTo (n + m) p = countUpTo n p + countUpTo m (fun i => p (n + i)) := by
  induction m with
  | zero => simp [countUpTo]
  | succ m ih =>
    have h1 : n + (m + 1) = (n + m) + 1 := by omega
    rw [h1, countUpTo, countUpTo, ih]
    omega

/-- Pure arithmetic leg-counting lemma. -/
private theorem rising_leg_mono_count (r : Nat) (hr : 1 ≤ r) (Q : Nat → Nat)
    (hQle : ∀ j, j ≤ r → Q j ≤ r)
    (hstep : ∀ j, j + 1 < r →
      (Q j = 0 ∧ Q (j + 1) = 0) ∨ Q j + 1 = Q (j + 1) ∨ Q (j + 1) + 1 = Q j) :
    countUpTo r (fun j => (Nat.max j (Q j) % 2 == 1) == (Nat.max (j + 1) (Q (j + 1)) % 2 == 1)) =
      Q 0 % 2 := by
  let p : Nat → Bool := fun j =>
    (Nat.max j (Q j) % 2 == 1) == (Nat.max (j + 1) (Q (j + 1)) % 2 == 1)
  have hinv_even : Q 0 % 2 = 0 → ∀ k, k ≤ r - 1 →
      countUpTo k p = 0 ∧ (k < Q k → (Q k - k) % 2 = 0) := by
    intro hQ0 k hk
    induction k with
    | zero => exact ⟨rfl, fun _ => by omega⟩
    | succ k ih =>
      have ⟨hc, hpar⟩ := ih (by omega)
      have hs := hstep k (by omega)
      have hp : p k = false := by
        dsimp only [p]
        by_cases hle : Q k ≤ k
        · have hle' : Q (k + 1) ≤ k + 1 := by omega
          rw [nmax_left hle, nmax_left hle']
          cases h : (k % 2 == 1) <;> simp_all <;> omega
        · have hgt : k < Q k := by omega
          have hev := hpar hgt
          have hge2 : k + 2 ≤ Q k := by omega
          have hge1' : k + 1 ≤ Q (k + 1) := by omega
          rw [nmax_right (Nat.le_of_lt hgt), nmax_right hge1']
          cases h : (Q k % 2 == 1) <;> simp_all <;> omega
      refine ⟨by simp [countUpTo, hc, hp], fun hgt' => ?_⟩
      by_cases hle : Q k ≤ k
      · omega
      · have hev := hpar (by omega)
        omega
  have hinv_odd : Q 0 % 2 = 1 → ∀ k, k ≤ r - 1 →
      (countUpTo k p = 0 ∧ k < Q k ∧ (Q k - k) % 2 = 1) ∨
      (countUpTo k p = 1 ∧ Q k ≤ k) := by
    intro hQ0 k hk
    induction k with
    | zero => exact Or.inl ⟨rfl, by omega, by omega⟩
    | succ k ih =>
      have hs := hstep k (by omega)
      rcases ih (by omega) with ⟨hc, hgt, hpar⟩ | ⟨hc, hle⟩
      · by_cases hdiff : Q k = k + 1
        · rcases hs with ⟨h1, _⟩ | hup | hdn
          · omega
          · have hp : p k = false := by
              dsimp only [p]
              rw [nmax_right (show k ≤ Q k by omega), nmax_right (show k + 1 ≤ Q (k + 1) by omega)]
              cases h : (Q k % 2 == 1) <;> simp_all <;> omega
            exact Or.inl ⟨by simp [countUpTo, hc, hp], by omega, by omega⟩
          · have hp : p k = true := by
              dsimp only [p]
              rw [nmax_right (show k ≤ Q k by omega), nmax_left (show Q (k + 1) ≤ k + 1 by omega), hdiff]
              simp
            exact Or.inr ⟨by simp [countUpTo, hc, hp], by omega⟩
        · have hge3 : k + 3 ≤ Q k := by omega
          have hp : p k = false := by
            dsimp only [p]
            rw [nmax_right (show k ≤ Q k by omega), nmax_right (show k + 1 ≤ Q (k + 1) by omega)]
            cases h : (Q k % 2 == 1) <;> simp_all <;> omega
          exact Or.inl ⟨by simp [countUpTo, hc, hp], by omega, by omega⟩
      · have hp : p k = false := by
          dsimp only [p]
          have hle' : Q (k + 1) ≤ k + 1 := by omega
          rw [nmax_left hle, nmax_left hle']
          cases h : (k % 2 == 1) <;> simp_all <;> omega
        exact Or.inr ⟨by simp [countUpTo, hc, hp], by omega⟩
  have hr_eq : r = (r - 1) + 1 := by omega
  change countUpTo r p = Q 0 % 2
  rw [hr_eq, countUpTo]
  have hr_id : (r - 1) + 1 = r := by omega
  have hQr : Q ((r - 1) + 1) ≤ (r - 1) + 1 := by
    rw [hr_id]; exact hQle r (Nat.le_refl r)
  have hQrm1 : Q (r - 1) ≤ r := hQle (r - 1) (by omega)
  have hmaxr : Nat.max ((r - 1) + 1) (Q ((r - 1) + 1)) = r := by
    rw [nmax_left hQr]; omega
  by_cases hQ0 : Q 0 % 2 = 0
  · have ⟨hc, hpar⟩ := hinv_even hQ0 (r - 1) (Nat.le_refl _)
    have hlt : Q (r - 1) ≤ r - 1 := by
      apply Nat.le_of_not_lt
      intro hgt
      have h1 := hpar hgt
      omega
    have hp : p (r - 1) = false := by
      dsimp only [p]
      rw [hmaxr, nmax_left hlt]
      by_cases hpar1 : (r - 1) % 2 = 0
      · have hpar2 : r % 2 = 1 := by omega
        simp [hpar1, hpar2]
      · have hpar1' : (r - 1) % 2 = 1 := by omega
        have hpar2 : r % 2 = 0 := by omega
        simp [hpar1', hpar2]
    rw [hc, hp, hQ0]; rfl
  · have hQ0' : Q 0 % 2 = 1 := by omega
    rcases hinv_odd hQ0' (r - 1) (Nat.le_refl _) with ⟨hc, hgt, _⟩ | ⟨hc, hle⟩
    · have hEq : Q (r - 1) = r := by omega
      have hp : p (r - 1) = true := by
        dsimp only [p]
        rw [hmaxr, nmax_right (Nat.le_of_lt hgt), hEq]
        simp
      rw [hc, hp, hQ0']; rfl
    · have hp : p (r - 1) = false := by
        dsimp only [p]
        rw [hmaxr, nmax_left hle]
        by_cases hpar1 : (r - 1) % 2 = 0
        · have hpar2 : r % 2 = 1 := by omega
          simp [hpar1, hpar2]
        · have hpar1' : (r - 1) % 2 = 1 := by omega
          have hpar2 : r % 2 = 0 := by omega
          simp [hpar1', hpar2]
      rw [hc, hp, hQ0']; rfl

/-- Inner level of a vertex in `M_r(M_r(H))` (`r` for `ω₂` or `(ω₁, b)`, `a.val` for `((v, a), b)`). -/
def innerLvl {V : Type} {r : Nat} : DoubleMyc V r r → Nat
  | none => r
  | some (none, _) => r
  | some (some (_, a), _) => a.val

theorem maxParityChi_eq_max {V : Type} (r : Nat) (x : DoubleMyc V r r) :
    maxParityChi r x = (Nat.max (innerLvl x) (mycLevel x) % 2 == 1) := by
  cases x with
  | none => simp [maxParityChi, innerLvl, mycLevel]
  | some xb =>
    rcases xb with ⟨x1, b⟩
    cases x1 with
    | none =>
      have hb : b.val ≤ r := Nat.le_of_lt b.isLt
      simp only [maxParityChi, innerLvl, mycLevel]
      rw [nmax_left hb]
    | some va =>
      rcases va with ⟨v, a⟩
      simp [maxParityChi, innerLvl, mycLevel]

/-- Re-indexing `countUpTo L` by a cyclic shift `t₀`. -/
private theorem countUpTo_shift (L : Nat) (hL : 0 < L) (t₀ : Fin L) (p : Fin L → Bool) :
    countUpTo L (fun i => if h : i < L then p ⟨i, h⟩ else false) =
    countUpTo L (fun s => if _ : s < L then p (shiftIdx hL t₀ s) else false) := by
  let k := L - t₀.val
  have hk : k + t₀.val = L := by omega
  have hk2 : t₀.val + k = L := by omega
  have h1 := countUpTo_split k t₀.val (fun s => if _ : s < L then p (shiftIdx hL t₀ s) else false)
  rw [hk] at h1
  have h2 := countUpTo_split t₀.val k (fun i => if h : i < L then p ⟨i, h⟩ else false)
  rw [hk2] at h2
  rw [h1, h2, Nat.add_comm]
  congr 1
  · apply countUpTo_congr
    intro i hi
    have hlt1 : t₀.val + i < L := by omega
    have hlt2 : i < L := by omega
    simp only [hlt1, hlt2, dite_true]
    congr 1
    apply Fin.ext
    simp only [shiftIdx]
    exact (Nat.mod_eq_of_lt hlt1).symm
  · apply countUpTo_congr
    intro s hs
    have hlt1 : s < L := by omega
    have hlt2 : k + s < L := by omega
    simp only [hlt1, hlt2, dite_true]
    congr 1
    apply Fin.ext
    simp only [shiftIdx]
    have hsum : t₀.val + (k + s) = L + s := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hlt1]

/-- Core double-leg theorem. -/
private theorem triangle_max_mono_eq_one (r : Nat) (hr : 1 ≤ r)
    (P Q : Fin (2 * r + 1) → Nat)
    (hP_left : ∀ s (hs : s ≤ r), P ⟨s, by omega⟩ = r - s)
    (hP_right : ∀ s (hs : s < r), P ⟨r + 1 + s, by omega⟩ = s)
    (hQle : ∀ t, Q t ≤ r)
    (hQstep : ∀ s (_hs : 1 ≤ s) (hs2 : s + 1 < 2 * r + 1),
      (Q ⟨s, by omega⟩ = 0 ∧ Q ⟨s + 1, by omega⟩ = 0) ∨
      Q ⟨s, by omega⟩ + 1 = Q ⟨s + 1, by omega⟩ ∨
      Q ⟨s + 1, by omega⟩ + 1 = Q ⟨s, by omega⟩) :
    countUpTo (2 * r + 1) (fun i =>
      if h : i < 2 * r + 1 then
        let i0 : Fin (2 * r + 1) := ⟨i, h⟩
        let i1 := nextIdx (by omega) i0
        (Nat.max (P i0) (Q i0) % 2 == 1) == (Nat.max (P i1) (Q i1) % 2 == 1)
      else false) = 1 := by
  let L := 2 * r + 1
  have hL : 0 < L := by omega
  let pred : Nat → Bool := fun i =>
    if h : i < L then
      let i0 : Fin L := ⟨i, h⟩
      let i1 := nextIdx hL i0
      (Nat.max (P i0) (Q i0) % 2 == 1) == (Nat.max (P i1) (Q i1) % 2 == 1)
    else false
  have hsplit1 : countUpTo L pred =
      countUpTo r pred + countUpTo (1 + r) (fun j => pred (r + j)) := by
    have hEq : r + (1 + r) = L := by omega
    have h := countUpTo_split r (1 + r) pred
    rw [hEq] at h; exact h
  have hsplit2 : countUpTo (1 + r) (fun j => pred (r + j)) =
      (if pred r then 1 else 0) + countUpTo r (fun j => pred (r + 1 + j)) := by
    rw [countUpTo_split 1 r (fun j => pred (r + j))]
    simp only [countUpTo, Nat.zero_add, Nat.add_zero]
    congr 1
    apply countUpTo_congr; intro i _; congr 1; omega
  rw [hsplit1, hsplit2]
  let Qleft : Nat → Nat := fun j => if h : j ≤ r then Q ⟨r - j, by omega⟩ else 0
  have hleft_eq : countUpTo r pred =
      countUpTo r (fun j =>
        (Nat.max j (Qleft j) % 2 == 1) == (Nat.max (j + 1) (Qleft (j + 1)) % 2 == 1)) := by
    have hrev : ∀ (n : Nat) (f : Nat → Bool),
        countUpTo n f = countUpTo n (fun j => f (n - 1 - j)) := by
      intro n f
      induction n with
      | zero => rfl
      | succ n ih =>
        have hs := countUpTo_split 1 n (fun j => f (n - j))
        have h1n : 1 + n = n + 1 := by omega
        rw [h1n] at hs
        have hcongr1 : countUpTo (n + 1) (fun j => f (n + 1 - 1 - j)) =
            countUpTo (n + 1) (fun j => f (n - j)) := by
          apply countUpTo_congr; intro i _; congr 1
        have hcongr2 : countUpTo n (fun i => f (n - (1 + i))) =
            countUpTo n (fun j => f (n - 1 - j)) := by
          apply countUpTo_congr; intro i _; congr 1; omega
        rw [hcongr1, hs, hcongr2, countUpTo, ← ih]
        simp only [countUpTo, Nat.zero_add, Nat.sub_zero]
        exact Nat.add_comm _ _
    rw [hrev r pred]
    apply countUpTo_congr
    intro j hj
    have h1 : r - 1 - j < L := by omega
    simp only [pred, h1, dite_true]
    have hnext : nextIdx hL ⟨r - 1 - j, h1⟩ = ⟨r - j, by omega⟩ := by
      apply Fin.ext; simp only [nextIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hnext]
    have hP0 := hP_left (r - 1 - j) (by omega)
    have hP1 := hP_left (r - j) (by omega)
    have hj1 : r - (r - 1 - j) = j + 1 := by omega
    have hj0 : r - (r - j) = j := by omega
    rw [hP0, hP1, hj1, hj0]
    have hQl0 : Qleft j = Q ⟨r - j, by omega⟩ := by simp [Qleft, show j ≤ r by omega]
    have hQl1 : Qleft (j + 1) = Q ⟨r - 1 - j, h1⟩ := by
      have : r - (j + 1) = r - 1 - j := by omega
      simp [Qleft, show j + 1 ≤ r by omega, this]
    rw [hQl0, hQl1]
    exact Bool.beq_comm
  have hleft_val : countUpTo r pred = Q ⟨r, by omega⟩ % 2 := by
    rw [hleft_eq]
    have hres := rising_leg_mono_count r hr Qleft
      (fun j hj => by simp only [Qleft, hj, dite_true]; exact hQle _)
      (fun j hj => by
        have hj1 : j ≤ r := by omega
        have hj2 : j + 1 ≤ r := by omega
        simp only [Qleft, hj1, hj2, dite_true]
        have hs := hQstep (r - (j + 1)) (by omega) (by omega)
        have heq1 : r - (j + 1) + 1 = r - j := by omega
        rcases hs with ⟨ha, hb⟩ | hup | hdn
        · exact Or.inl ⟨by simpa [heq1] using hb, ha⟩
        · exact Or.inr (Or.inr (by simpa [heq1] using hup))
        · exact Or.inr (Or.inl (by simpa [heq1] using hdn)))
    simpa [Qleft] using hres
  let Qright : Nat → Nat := fun j =>
    if h : j < r then Q ⟨r + 1 + j, by omega⟩ else Q ⟨0, hL⟩
  have hright_eq : countUpTo r (fun j => pred (r + 1 + j)) =
      countUpTo r (fun j =>
        (Nat.max j (Qright j) % 2 == 1) == (Nat.max (j + 1) (Qright (j + 1)) % 2 == 1)) := by
    apply countUpTo_congr
    intro j hj
    have h1 : r + 1 + j < L := by omega
    simp only [pred, h1, dite_true]
    have hP0 := hP_right j hj
    have hQr0 : Qright j = Q ⟨r + 1 + j, h1⟩ := by simp [Qright, hj]
    rw [hP0, hQr0]
    by_cases hlast : j + 1 < r
    · have hnext : nextIdx hL ⟨r + 1 + j, h1⟩ = ⟨r + 1 + (j + 1), by omega⟩ := by
        apply Fin.ext; simp only [nextIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hnext, hP_right (j + 1) hlast]
      have hQr1 : Qright (j + 1) = Q ⟨r + 1 + (j + 1), by omega⟩ := by simp [Qright, hlast]
      rw [hQr1]
    · have hj_eq : j + 1 = r := by omega
      have hnext : nextIdx hL ⟨r + 1 + j, h1⟩ = ⟨0, hL⟩ := by
        apply Fin.ext; simp only [nextIdx]
        have : r + 1 + j + 1 = L := by omega
        rw [this, Nat.mod_self]
      rw [hnext]
      have hP_zero := hP_left 0 (Nat.zero_le r)
      have hQr1 : Qright (j + 1) = Q ⟨0, hL⟩ := by simp [Qright, hlast]
      rw [hP_zero, hQr1, hj_eq]
      simp
  have hright_val : countUpTo r (fun j => pred (r + 1 + j)) = Q ⟨r + 1, by omega⟩ % 2 := by
    rw [hright_eq]
    have hres := rising_leg_mono_count r hr Qright
      (fun j hj => by
        by_cases hlt : j < r
        · simp only [Qright, hlt, dite_true]; exact hQle _
        · simp only [Qright, hlt, dite_false]; exact hQle _)
      (fun j hj => by
        have hlt1 : j < r := by omega
        have hlt2 : j + 1 < r := by omega
        simp only [Qright, hlt1, hlt2, dite_true]
        have hs := hQstep (r + 1 + j) (by omega) (by omega)
        have heq1 : r + 1 + j + 1 = r + 1 + (j + 1) := by omega
        simpa [heq1] using hs)
    simpa [Qright, show 0 < r by omega] using hres
  have hbot : pred r = ((Q ⟨r, by omega⟩ % 2 == 1) == (Q ⟨r + 1, by omega⟩ % 2 == 1)) := by
    have hrL : r < L := by omega
    simp only [pred, hrL, dite_true]
    have hnext : nextIdx hL ⟨r, hrL⟩ = ⟨r + 1, by omega⟩ := by
      apply Fin.ext; simp only [nextIdx]; rw [Nat.mod_eq_of_lt (by omega)]
    rw [hnext]
    have hPr := hP_left r (Nat.le_refl r)
    have hPr1 := hP_right 0 (by omega)
    simp only [Nat.sub_self, Nat.add_zero] at hPr hPr1
    rw [hPr, hPr1]
    simp
  rw [hleft_val, hright_val, hbot]
  have hbot_step := hQstep r (by omega) (by omega)
  have hb_even : ∀ a b : Nat, a + 1 = b →
      a % 2 + ((if ((a % 2 == 1) == (b % 2 == 1)) = true then 1 else 0) + b % 2) = 1 := by
    intro a b hab
    by_cases ha : a % 2 = 0
    · have hb : b % 2 = 1 := by omega
      simp [ha, hb]
    · have ha1 : a % 2 = 1 := by omega
      have hb : b % 2 = 0 := by omega
      simp [ha1, hb]
  rcases hbot_step with ⟨h1, h2⟩ | hup | hdn
  · simp [h1, h2]
  · exact hb_even _ _ hup
  · have := hb_even _ _ hdn
    have hcomm : ((Q ⟨r, by omega⟩ % 2 == 1) == (Q ⟨r + 1, by omega⟩ % 2 == 1)) =
        ((Q ⟨r + 1, by omega⟩ % 2 == 1) == (Q ⟨r, by omega⟩ % 2 == 1)) := Bool.beq_comm
    rw [hcomm]; omega

/-- Helper: exact triangle-wave values from `mycLevel_strict_drop` / `mycLevel_strict_rise`. -/
private theorem mycLevel_drop_val {V : Type} {G : SimpleGraph V} {r L : Nat} {hL : 0 < L}
    (w : ClosedWalk (GenMycielskian G r) L hL) (t₀ : Fin L)
    (ht₀ : mycLevel (w.vert t₀) = r)
    (hdrop : mycLevel (w.vert t₀) = mycLevel (w.vert (shiftIdx hL t₀ r)) + r) :
    ∀ s, s ≤ r → mycLevel (w.vert (shiftIdx hL t₀ s)) = r - s := by
  intro s hs
  induction s with
  | zero => rw [shiftIdx_zero, ht₀]; omega
  | succ s ih =>
    have hprev := ih (by omega)
    have hstep := mycLevel_strict_drop w t₀ r hdrop s (by omega)
    omega

private theorem mycLevel_rise_val {V : Type} {G : SimpleGraph V} {r L : Nat} {hL : 0 < L}
    (w : ClosedWalk (GenMycielskian G r) L hL) (i1 : Fin L)
    (hi1 : mycLevel (w.vert i1) = 0)
    (hrise : mycLevel (w.vert (shiftIdx hL i1 r)) = mycLevel (w.vert i1) + r) :
    ∀ s, s ≤ r → mycLevel (w.vert (shiftIdx hL i1 s)) = s := by
  intro s hs
  induction s with
  | zero => rw [shiftIdx_zero, hi1]
  | succ s ih =>
    have hprev := ih (by omega)
    have hstep := mycLevel_strict_rise w i1 r hrise s (by omega)
    omega

/-- Helper: `innerLvl (some (x, b)) = mycLevel x`. -/
private theorem innerLvl_some {V : Type} {r : Nat} (x : MycVert V r) (b : Fin r) :
    innerLvl (some (x, b)) = mycLevel x := by
  cases x <;> rfl

/-- Helper: `innerLvl x = mycLevel (unMyc x hx)` when `x ≠ none`. -/
private theorem innerLvl_unMyc {V : Type} {r : Nat} (x : DoubleMyc V r r) (hx : x ≠ none) :
    innerLvl x = mycLevel (unMyc x hx) := by
  cases x with
  | none => exact False.elim (hx rfl)
  | some xb => rcases xb with ⟨x1, b⟩; cases x1 <;> rfl

/-- **Theorem 1 (Universal Sub-Girth Double-Mycielskian Theorem)**:
    For every `r ≥ 1` and every finite simple graph `H` with `NoOddWalkBelow H (2*r + 2)`,
    the doubly iterated generalized Mycielskian `M_r(M_r(H))` is `1`-mono-`2`-colorable
    at length `2*r + 1` via `maxParityChi r`. -/
theorem universal_sub_girth_double_mycielskian {V : Type} (H : SimpleGraph V) (r : Nat)
    (hr : 1 ≤ r) (hH : NoOddWalkBelow H (2 * r + 2)) :
    IsOneMonoAt (DoubleMycGraph H r r) (2 * r + 1) (by omega) := by
  refine ⟨maxParityChi r, fun w => ?_⟩
  let L := 2 * r + 1
  have hL : 0 < L := by omega
  have hodd : L % 2 = 1 := by omega
  unfold IsOneMono monoCount
  by_cases houter : ∃ t₀ : Fin L, w.vert t₀ = none
  · rcases houter with ⟨t₀, ht₀⟩
    obtain ⟨i0, hi0_0, hi0_1⟩ := odd_walk_has_level0 hodd w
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
      have hml_none : mycLevel (none : DoubleMyc V r r) = r := rfl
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
    rw [countUpTo_shift L hL t₀ (fun i =>
      maxParityChi r (w.vert i) == maxParityChi r (w.vert (nextIdx hL i)))]
    let P : Fin L → Nat := fun s => mycLevel (w.vert (shiftIdx hL t₀ s))
    let Q : Fin L → Nat := fun s => innerLvl (w.vert (shiftIdx hL t₀ s))
    have hcongr : countUpTo L (fun s =>
        if h : s < L then
          maxParityChi r (w.vert (shiftIdx hL t₀ s)) ==
            maxParityChi r (w.vert (nextIdx hL (shiftIdx hL t₀ s)))
        else false) =
      countUpTo L (fun i =>
        if h : i < L then
          let i0 : Fin L := ⟨i, h⟩
          let i1 := nextIdx hL i0
          (Nat.max (P i0) (Q i0) % 2 == 1) == (Nat.max (P i1) (Q i1) % 2 == 1)
        else false) := by
      apply countUpTo_congr
      intro i hi
      simp only [hi, dite_true, maxParityChi_eq_max, P, Q]
      have hns : nextIdx hL (shiftIdx hL t₀ i) = shiftIdx hL t₀ (nextIdx hL ⟨i, hi⟩).val := by
        rw [← shiftIdx_succ]
        apply Fin.ext
        simp only [shiftIdx, nextIdx]
        by_cases hlast : i + 1 < L
        · rw [Nat.mod_eq_of_lt hlast]
        · have heq : i + 1 = L := by omega
          rw [heq, Nat.mod_self, Nat.add_zero, Nat.add_mod_right, Nat.mod_eq_of_lt t₀.isLt]
      rw [hns, nmax_comm (innerLvl _), nmax_comm (innerLvl _)]
    rw [hcongr]
    have hshift_i0 : shiftIdx hL t₀ r = i0 := by
      apply Fin.ext; simp only [shiftIdx]
      have : t₀.val + r = t₀.val + ((i0.val + L - t₀.val) % L) := by rw [hdist_eq]
      rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : t₀.val + (i0.val + L - t₀.val) = i0.val + L := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
    have hP_left : ∀ s (hs : s ≤ r), P ⟨s, by omega⟩ = r - s := by
      intro s hs
      exact mycLevel_drop_val w t₀ (by rw [ht₀]; rfl)
        (by rw [ht₀, hshift_i0, hi0_0]; simp [mycLevel]) s hs
    have hP_right : ∀ s (hs : s < r), P ⟨r + 1 + s, by omega⟩ = s := by
      intro s hs
      have hsh2 : shiftIdx hL (nextIdx hL i0) r = t₀ := by
        apply Fin.ext; simp only [shiftIdx, nextIdx]
        have hmod : ((i0.val + 1) % L + r) % L = (i0.val + (r + 1)) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        rw [hmod]
        have hi0_eq : i0.val = (t₀.val + r) % L := by
          have := congrArg Fin.val hshift_i0; simpa [shiftIdx] using this.symm
        rw [hi0_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsum : t₀.val + r + (r + 1) = t₀.val + L := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt t₀.isLt]
      have hrise := mycLevel_rise_val w (nextIdx hL i0) hi0_1
        (by rw [hsh2, ht₀, hi0_1]; simp [mycLevel]) s (by omega)
      have hshs : shiftIdx hL (nextIdx hL i0) s = shiftIdx hL t₀ (r + 1 + s) := by
        apply Fin.ext; simp only [shiftIdx, nextIdx]
        have h1 : ((i0.val + 1) % L + s) % L = (i0.val + 1 + s) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1]
        have h2 : i0.val = (t₀.val + r) % L := by
          have := congrArg Fin.val hshift_i0; simpa [shiftIdx] using this.symm
        rw [h2, Nat.add_assoc ((t₀.val + r) % L), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [hshs] at hrise
      exact hrise
    have hQle : ∀ t, Q t ≤ r := by
      intro t
      dsimp only [Q]
      cases h : w.vert (shiftIdx hL t₀ t.val) with
      | none => exact Nat.le_refl r
      | some xb =>
        rcases xb with ⟨x1, b⟩
        cases x1 with
        | none => exact Nat.le_refl r
        | some va => exact Nat.le_of_lt va.2.isLt
    have hQstep : ∀ s (_hs : 1 ≤ s) (hs2 : s + 1 < L),
        (Q ⟨s, by omega⟩ = 0 ∧ Q ⟨s + 1, by omega⟩ = 0) ∨
        Q ⟨s, by omega⟩ + 1 = Q ⟨s + 1, by omega⟩ ∨
        Q ⟨s + 1, by omega⟩ + 1 = Q ⟨s, by omega⟩ := by
      intro s hs hs2
      have hPs : P ⟨s, by omega⟩ < r := by
        by_cases hle : s ≤ r
        · rw [hP_left s hle]; omega
        · have hlt : s - (r + 1) < r := by omega
          have heq : r + 1 + (s - (r + 1)) = s := by omega
          have hpr := hP_right (s - (r + 1)) hlt
          have : P ⟨s, by omega⟩ = s - (r + 1) := by
            have hfin : (⟨s, by omega⟩ : Fin L) = ⟨r + 1 + (s - (r + 1)), by omega⟩ := by
              apply Fin.ext; exact heq.symm
            rw [hfin]; exact hpr
          omega
      have hPs1 : P ⟨s + 1, by omega⟩ < r := by
        by_cases hle : s + 1 ≤ r
        · rw [hP_left (s + 1) hle]; omega
        · have hlt : s + 1 - (r + 1) < r := by omega
          have heq : r + 1 + (s + 1 - (r + 1)) = s + 1 := by omega
          have hpr := hP_right (s + 1 - (r + 1)) hlt
          have : P ⟨s + 1, by omega⟩ = s + 1 - (r + 1) := by
            have hfin : (⟨s + 1, by omega⟩ : Fin L) = ⟨r + 1 + (s + 1 - (r + 1)), by omega⟩ := by
              apply Fin.ext; exact heq.symm
            rw [hfin]; exact hpr
          omega
      have hstep := w.step (shiftIdx hL t₀ s)
      have hnx : nextIdx hL (shiftIdx hL t₀ s) = shiftIdx hL t₀ (s + 1) := (shiftIdx_succ hL t₀ s).symm
      rw [hnx] at hstep
      dsimp only [Q]
      dsimp only [P] at hPs hPs1
      generalize hx : w.vert (shiftIdx hL t₀ s) = x at hstep hPs
      generalize hy : w.vert (shiftIdx hL t₀ (s + 1)) = y at hstep hPs1
      cases x with
      | none => simp [mycLevel] at hPs
      | some xb =>
        rcases xb with ⟨x1, b1⟩
        cases y with
        | none => simp [mycLevel] at hPs1
        | some yc =>
          rcases yc with ⟨y1, c1⟩
          have hadj1 : (GenMycielskian H r).adj x1 y1 := hstep.1
          have hst := mycAdj_level_step hadj1
          rw [innerLvl_some, innerLvl_some]
          exact hst
    exact triangle_max_mono_eq_one r hr P Q hP_left hP_right hQle hQstep
  -- Case 2: w avoids outer apex `none` (ω₂) — project to M_r(H), which MUST visit ω₁!
  · have hno_outer : ∀ i : Fin L, w.vert i ≠ none := fun i hi => houter ⟨i, hi⟩
    let w1 : ClosedWalk (GenMycielskian H r) L hL := {
      vert := fun i => unMyc (w.vert i) (hno_outer i)
      step := fun i => unMyc_adj (hno_outer i) (hno_outer (nextIdx hL i)) (w.step i)
    }
    have hinner : ∃ t₀ : Fin L, w1.vert t₀ = none := by
      apply Classical.byContradiction
      intro hno1
      have hno1' : ∀ i : Fin L, w1.vert i ≠ none := fun i hi => hno1 ⟨i, hi⟩
      let wH : ClosedWalk H L hL := {
        vert := fun i => unMyc (w1.vert i) (hno1' i)
        step := fun i => unMyc_adj (hno1' i) (hno1' (nextIdx hL i)) (w1.step i)
      }
      exact hH L hL hodd (by omega) wH
    rcases hinner with ⟨t₀, ht₀⟩
    obtain ⟨i0, hi0_0, hi0_1⟩ := odd_walk_has_level0 hodd w1
    have hdist_eq : (i0.val + L - t₀.val) % L = r := by
      let d := (i0.val + L - t₀.val) % L
      have hd_lt : d < L := Nat.mod_lt _ hL
      have hsh1 : shiftIdx hL t₀ d = i0 := by
        apply Fin.ext; simp only [shiftIdx, d]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsum : t₀.val + (i0.val + L - t₀.val) = i0.val + L := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
      have hdrop_le := mycLevel_diff_le w1 t₀ d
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
      have hrise_le := mycLevel_diff_le w1 (nextIdx hL i0) (L - 1 - d)
      rw [hsh2, ht₀, hml_none, hi0_1] at hrise_le
      omega
    rw [countUpTo_shift L hL t₀ (fun i =>
      maxParityChi r (w.vert i) == maxParityChi r (w.vert (nextIdx hL i)))]
    let P : Fin L → Nat := fun s => innerLvl (w.vert (shiftIdx hL t₀ s))
    let Q : Fin L → Nat := fun s => mycLevel (w.vert (shiftIdx hL t₀ s))
    have hcongr : countUpTo L (fun s =>
        if h : s < L then
          maxParityChi r (w.vert (shiftIdx hL t₀ s)) ==
            maxParityChi r (w.vert (nextIdx hL (shiftIdx hL t₀ s)))
        else false) =
      countUpTo L (fun i =>
        if h : i < L then
          let i0 : Fin L := ⟨i, h⟩
          let i1 := nextIdx hL i0
          (Nat.max (P i0) (Q i0) % 2 == 1) == (Nat.max (P i1) (Q i1) % 2 == 1)
        else false) := by
      apply countUpTo_congr
      intro i hi
      simp only [hi, dite_true, maxParityChi_eq_max, P, Q]
      have hns : nextIdx hL (shiftIdx hL t₀ i) = shiftIdx hL t₀ (nextIdx hL ⟨i, hi⟩).val := by
        rw [← shiftIdx_succ]
        apply Fin.ext
        simp only [shiftIdx, nextIdx]
        by_cases hlast : i + 1 < L
        · rw [Nat.mod_eq_of_lt hlast]
        · have heq : i + 1 = L := by omega
          rw [heq, Nat.mod_self, Nat.add_zero, Nat.add_mod_right, Nat.mod_eq_of_lt t₀.isLt]
      rw [hns]
    rw [hcongr]
    have hinner_eq : ∀ i : Fin L, innerLvl (w.vert i) = mycLevel (w1.vert i) := fun i =>
      innerLvl_unMyc (w.vert i) (hno_outer i)
    have hshift_i0 : shiftIdx hL t₀ r = i0 := by
      apply Fin.ext; simp only [shiftIdx]
      have : t₀.val + r = t₀.val + ((i0.val + L - t₀.val) % L) := by rw [hdist_eq]
      rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : t₀.val + (i0.val + L - t₀.val) = i0.val + L := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
    have hP_left : ∀ s (hs : s ≤ r), P ⟨s, by omega⟩ = r - s := by
      intro s hs
      dsimp only [P]; rw [hinner_eq]
      exact mycLevel_drop_val w1 t₀ (by rw [ht₀]; rfl)
        (by rw [ht₀, hshift_i0, hi0_0]; simp [mycLevel]) s hs
    have hP_right : ∀ s (hs : s < r), P ⟨r + 1 + s, by omega⟩ = s := by
      intro s hs
      have hsh2 : shiftIdx hL (nextIdx hL i0) r = t₀ := by
        apply Fin.ext; simp only [shiftIdx, nextIdx]
        have hmod : ((i0.val + 1) % L + r) % L = (i0.val + (r + 1)) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        rw [hmod]
        have hi0_eq : i0.val = (t₀.val + r) % L := by
          have := congrArg Fin.val hshift_i0; simpa [shiftIdx] using this.symm
        rw [hi0_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsum : t₀.val + r + (r + 1) = t₀.val + L := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt t₀.isLt]
      have hrise := mycLevel_rise_val w1 (nextIdx hL i0) hi0_1
        (by rw [hsh2, ht₀, hi0_1]; simp [mycLevel]) s (by omega)
      have hshs : shiftIdx hL (nextIdx hL i0) s = shiftIdx hL t₀ (r + 1 + s) := by
        apply Fin.ext; simp only [shiftIdx, nextIdx]
        have h1 : ((i0.val + 1) % L + s) % L = (i0.val + 1 + s) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1]
        have h2 : i0.val = (t₀.val + r) % L := by
          have := congrArg Fin.val hshift_i0; simpa [shiftIdx] using this.symm
        rw [h2, Nat.add_assoc ((t₀.val + r) % L), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [hshs] at hrise
      dsimp only [P]; rw [hinner_eq]; exact hrise
    have hQle : ∀ t, Q t ≤ r := by
      intro t
      dsimp only [Q]
      cases w.vert (shiftIdx hL t₀ t.val) with
      | none => exact Nat.le_refl r
      | some xb => exact Nat.le_of_lt xb.2.isLt
    have hQstep : ∀ s (_hs : 1 ≤ s) (hs2 : s + 1 < L),
        (Q ⟨s, by omega⟩ = 0 ∧ Q ⟨s + 1, by omega⟩ = 0) ∨
        Q ⟨s, by omega⟩ + 1 = Q ⟨s + 1, by omega⟩ ∨
        Q ⟨s + 1, by omega⟩ + 1 = Q ⟨s, by omega⟩ := by
      intro s hs hs2
      have hstep := w.step (shiftIdx hL t₀ s)
      have hnx : nextIdx hL (shiftIdx hL t₀ s) = shiftIdx hL t₀ (s + 1) := (shiftIdx_succ hL t₀ s).symm
      rw [hnx] at hstep
      exact mycAdj_level_step hstep
    exact triangle_max_mono_eq_one r hr P Q hP_left hP_right hQle hQstep

end DoubleMycielskian
