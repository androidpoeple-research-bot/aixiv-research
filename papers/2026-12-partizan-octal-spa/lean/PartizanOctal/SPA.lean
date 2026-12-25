import PartizanOctal.Core

namespace PartizanOctal

/-- Abstract specification for a one-counter Semilinear Automaton (SPA) invariant. -/
structure SPASpec where
  isBig  : Nat → Bool
  isPar  : Nat → Bool
  isQ    : Nat → Bool
  weight : Nat → Nat
  weight_zero_of_not_big : ∀ h, isBig h = false → weight h = 0

/-- Count elements of a list satisfying a boolean predicate. -/
def countBool (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | h :: hs => (if p h then 1 else 0) + countBool p hs

theorem countBool_nil (p : Nat → Bool) : countBool p [] = 0 := rfl

theorem countBool_cons (p : Nat → Bool) (h : Nat) (hs : List Nat) :
    countBool p (h :: hs) = (if p h then 1 else 0) + countBool p hs := rfl

theorem countBool_append (p : Nat → Bool) (xs ys : List Nat) :
    countBool p (xs ++ ys) = countBool p xs + countBool p ys := by
  induction xs with
  | nil => simp [countBool]
  | cons x xs ih => simp [countBool, ih, Nat.add_assoc]

/-- Sum of `f` over a list of heap sizes. -/
def sumNat (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | h :: hs => f h + sumNat f hs

theorem sumNat_nil (f : Nat → Nat) : sumNat f [] = 0 := rfl

theorem sumNat_cons (f : Nat → Nat) (h : Nat) (hs : List Nat) :
    sumNat f (h :: hs) = f h + sumNat f hs := rfl

theorem sumNat_append (f : Nat → Nat) (xs ys : List Nat) :
    sumNat f (xs ++ ys) = sumNat f xs + sumNat f ys := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.add_assoc]

/-- Does the position contain any "big" heap? -/
def hasBig (spec : SPASpec) (M : List Nat) : Prop :=
  ∃ h ∈ M, spec.isBig h = true

/-- Number of parity heaps modulo 2. -/
def par (spec : SPASpec) (M : List Nat) : Nat :=
  countBool spec.isPar M % 2

/-- Number of `q`-heaps in the position. -/
def qCount (spec : SPASpec) (M : List Nat) : Nat :=
  countBool spec.isQ M

/-- Sum of weights over the position. -/
def sSum (spec : SPASpec) (M : List Nat) : Nat :=
  sumNat spec.weight M

/-- The one-counter value `W(M) := s(M) - q(M) - p(M)`. -/
def W (spec : SPASpec) (M : List Nat) : Int :=
  (sSum spec M : Int) - (qCount spec M : Int) - (par spec M : Int)

theorem par_lt_two (spec : SPASpec) (M : List Nat) : par spec M < 2 := by
  unfold par
  exact Nat.mod_lt _ (by omega)

theorem par_eq_zero_or_one (spec : SPASpec) (M : List Nat) :
    par spec M = 0 ∨ par spec M = 1 := by
  have := par_lt_two spec M
  omega

theorem sSum_eq_zero_of_not_hasBig (spec : SPASpec) (M : List Nat)
    (hnb : ¬ hasBig spec M) : sSum spec M = 0 := by
  induction M with
  | nil => rfl
  | cons h hs ih =>
    have hh : spec.isBig h = false := by
      cases hb : spec.isBig h with
      | false => rfl
      | true => exact False.elim (hnb ⟨h, List.Mem.head hs, hb⟩)
    have hhs : ¬ hasBig spec hs := by
      intro ⟨x, hx, hxb⟩
      exact hnb ⟨x, List.Mem.tail h hx, hxb⟩
    simp only [sSum, sumNat, spec.weight_zero_of_not_big h hh, Nat.zero_add]
    exact ih hhs

theorem hasBig_of_sSum_pos (spec : SPASpec) (M : List Nat)
    (hs : sSum spec M ≥ 1) : hasBig spec M := by
  cases h : Classical.em (hasBig spec M) with
  | inl hb => exact hb
  | inr hnb =>
    have hz := sSum_eq_zero_of_not_hasBig spec M hnb
    omega

theorem hasBig_of_W_pos (spec : SPASpec) (M : List Nat)
    (hw : W spec M ≥ 1) : hasBig spec M := by
  apply hasBig_of_sSum_pos
  unfold W at hw
  omega

theorem hasBig_replace_iff (spec : SPASpec) (pre post : List Nat) (_h : Nat) (nh : List Nat) :
    hasBig spec (pre ++ nh ++ post) ↔
      hasBig spec pre ∨ hasBig spec nh ∨ hasBig spec post := by
  unfold hasBig
  constructor
  · intro ⟨x, hx, hxb⟩
    cases List.mem_append.mp hx with
    | inl h1 =>
      cases List.mem_append.mp h1 with
      | inl hp => exact Or.inl ⟨x, hp, hxb⟩
      | inr hn => exact Or.inr (Or.inl ⟨x, hn, hxb⟩)
    | inr h2 => exact Or.inr (Or.inr ⟨x, h2, hxb⟩)
  · intro hd
    rcases hd with ⟨x, hx, hxb⟩ | ⟨x, hx, hxb⟩ | ⟨x, hx, hxb⟩
    · exact ⟨x, List.mem_append_left _ (List.mem_append_left _ hx), hxb⟩
    · exact ⟨x, List.mem_append_left _ (List.mem_append_right _ hx), hxb⟩
    · exact ⟨x, List.mem_append_right _ hx, hxb⟩

theorem sSum_replace (spec : SPASpec) (pre post : List Nat) (h : Nat) (nh : List Nat) :
    (sSum spec (pre ++ nh ++ post) : Int) =
      (sSum spec (pre ++ h :: post) : Int) + (sSum spec nh : Int) - (spec.weight h : Int) := by
  simp [sSum, sumNat_append, sumNat_cons]
  omega

theorem qCount_replace (spec : SPASpec) (pre post : List Nat) (h : Nat) (nh : List Nat) :
    (qCount spec (pre ++ nh ++ post) : Int) =
      (qCount spec (pre ++ h :: post) : Int) + (qCount spec nh : Int) -
        (if spec.isQ h then (1 : Int) else 0) := by
  simp [qCount, countBool_append, countBool_cons]
  cases spec.isQ h <;> simp <;> omega

theorem par_replace (spec : SPASpec) (pre post : List Nat) (h : Nat) (nh : List Nat) :
    par spec (pre ++ nh ++ post) =
      (par spec (pre ++ h :: post) + countBool spec.isPar nh +
        (if spec.isPar h then 1 else 0)) % 2 := by
  unfold par
  simp [countBool_append, countBool_cons]
  omega

/-- Auxiliary: if `M` contains a heap satisfying `p`, it decomposes as `pre ++ h :: post`. -/
theorem exists_split_of_mem {α : Type} {M : List α} {h : α} (hm : h ∈ M) :
    ∃ pre post, M = pre ++ h :: post := by
  induction M with
  | nil => cases hm
  | cons x xs ih =>
    cases hm with
    | head => exact ⟨[], xs, rfl⟩
    | tail _ ht =>
      rcases ih ht with ⟨pre, post, heq⟩
      exact ⟨x :: pre, post, by simp [heq]⟩

/-- Auxiliary: if `countBool p M > 0`, there is some `h ∈ M` with `p h = true`. -/
theorem exists_mem_of_countBool_pos {p : Nat → Bool} {M : List Nat}
    (hc : countBool p M > 0) : ∃ h ∈ M, p h = true := by
  induction M with
  | nil => simp [countBool] at hc
  | cons x xs ih =>
    cases hpx : p x with
    | true => exact ⟨x, List.Mem.head xs, hpx⟩
    | false =>
      have hc' : countBool p xs > 0 := by
        simp [countBool, hpx] at hc
        exact hc
      rcases ih hc' with ⟨h, hh, hph⟩
      exact ⟨h, List.Mem.tail x hh, hph⟩

/-- Auxiliary: if `countBool p M = 0`, every `h ∈ M` has `p h = false`. -/
theorem all_false_of_countBool_eq_zero {p : Nat → Bool} {M : List Nat}
    (hc : countBool p M = 0) : ∀ h ∈ M, p h = false := by
  induction M with
  | nil => intro h hh; cases hh
  | cons x xs ih =>
    simp [countBool] at hc
    cases hpx : p x with
    | true => simp [hpx] at hc
    | false =>
      simp [hpx] at hc
      intro h hh
      cases hh with
      | head => exact hpx
      | tail _ ht => exact ih hc h ht

/-- SPA predicate for Left winning moving first. -/
def spaLWin (spec : SPASpec) (M : List Nat) : Prop :=
  (hasBig spec M ∨ par spec M = 1 ∨ qCount spec M > 0) ∧ W spec M ≥ -1

/-- SPA predicate for Right winning moving first. -/
def spaRWin (spec : SPASpec) (M : List Nat) : Prop :=
  W spec M ≤ -1

/-- SPA outcome function. -/
noncomputable def spaOutcome (spec : SPASpec) (M : List Nat) : Outcome :=
  by
    classical
    exact
      if ¬ hasBig spec M ∧ par spec M = 0 ∧ qCount spec M = 0 then
        Outcome.P
      else if W spec M ≥ 0 then
        Outcome.L
      else if W spec M = -1 then
        Outcome.N
      else
        Outcome.R

/-- Theorem 1 (Abstract One-Counter SPA Certification Criterion).
    Given the four local move obligations, the SPA rule agrees with the exact
    normal-play winning predicates and outcome class on every finite multiset
    of positive heap sizes. -/
theorem spa_soundness_and_completeness
    (G : PartizanGame) (spec : SPASpec)
    (lWin_step : ∀ M, AllPos M → spaLWin spec M → ∃ M', Move G.left M M' ∧ W spec M' ≥ 0)
    (lLoss_step : ∀ M, AllPos M → ¬ spaLWin spec M → ∀ M', Move G.left M M' → W spec M' ≤ -1)
    (rWin_step : ∀ M, AllPos M → W spec M ≤ -1 → ∃ M', Move G.right M M' ∧ ¬ spaLWin spec M')
    (rLoss_step : ∀ M, AllPos M → W spec M ≥ 0 → ∀ M', Move G.right M M' → spaLWin spec M') :
    ∀ M, AllPos M →
      (WinsL G M ↔ spaLWin spec M) ∧
      (WinsR G M ↔ spaRWin spec M) ∧
      HasOutcome G M (spaOutcome spec M) := by
  have hmain : ∀ n M, totalTokens M ≤ n → AllPos M →
      (WinsL G M ↔ spaLWin spec M) ∧ (WinsR G M ↔ spaRWin spec M) := by
    intro n
    induction n with
    | zero =>
      intro M hle hpos
      have hWL : WinsL G M ↔ spaLWin spec M := by
        rw [winsL_iff]
        constructor
        · intro ⟨M', hm, hnr⟩
          have hd := move_decreases hm
          omega
        · intro hlw
          rcases lWin_step M hpos hlw with ⟨M', hm, _⟩
          have hd := move_decreases hm
          omega
      have hWR : WinsR G M ↔ spaRWin spec M := by
        rw [winsR_iff]
        constructor
        · intro ⟨M', hm, _⟩
          have hd := move_decreases hm
          omega
        · intro hrw
          rcases rWin_step M hpos hrw with ⟨M', hm, _⟩
          have hd := move_decreases hm
          omega
      exact ⟨hWL, hWR⟩
    | succ k ih =>
      intro M hle hpos
      have hWL : WinsL G M ↔ spaLWin spec M := by
        rw [winsL_iff]
        constructor
        · intro ⟨M', hm, hnr⟩
          have hd := move_decreases hm
          have hpos' := move_allPos hpos hm
          have hih := (ih M' (by omega) hpos').2
          have hnw : ¬ spaRWin spec M' := fun hs => hnr (hih.mpr hs)
          unfold spaRWin at hnw
          cases h : Classical.em (spaLWin spec M) with
          | inl hl => exact hl
          | inr hnl =>
            have hbad := lLoss_step M hpos hnl M' hm
            omega
        · intro hl
          rcases lWin_step M hpos hl with ⟨M', hm, hw⟩
          have hd := move_decreases hm
          have hpos' := move_allPos hpos hm
          have hih := (ih M' (by omega) hpos').2
          exact ⟨M', hm, fun hr => by
            have := hih.mp hr
            unfold spaRWin at this
            omega⟩
      have hWR : WinsR G M ↔ spaRWin spec M := by
        rw [winsR_iff]
        constructor
        · intro ⟨M', hm, hnl⟩
          have hd := move_decreases hm
          have hpos' := move_allPos hpos hm
          have hih := (ih M' (by omega) hpos').1
          have hnsl : ¬ spaLWin spec M' := fun hs => hnl (hih.mpr hs)
          unfold spaRWin
          by_cases hw : W spec M ≤ -1
          · exact hw
          · have hge : W spec M ≥ 0 := by omega
            exact False.elim (hnsl (rLoss_step M hpos hge M' hm))
        · intro hrw
          rcases rWin_step M hpos hrw with ⟨M', hm, hnsl⟩
          have hd := move_decreases hm
          have hpos' := move_allPos hpos hm
          have hih := (ih M' (by omega) hpos').1
          exact ⟨M', hm, fun hl => hnsl (hih.mp hl)⟩
      exact ⟨hWL, hWR⟩
  intro M hpos
  have ⟨hWL, hWR⟩ := hmain (totalTokens M) M (Nat.le_refl _) hpos
  refine ⟨hWL, hWR, ?_⟩
  unfold spaOutcome
  by_cases hp : ¬ hasBig spec M ∧ par spec M = 0 ∧ qCount spec M = 0
  · simp only [hp, HasOutcome]
    refine ⟨?_, ?_⟩
    · intro hl
      have := hWL.mp hl
      unfold spaLWin at this
      rcases this.1 with hb | hp1 | hq
      · exact hp.1 hb
      · rw [hp.2.1] at hp1; omega
      · rw [hp.2.2] at hq; omega
    · intro hr
      have := hWR.mp hr
      unfold spaRWin W at this
      rw [sSum_eq_zero_of_not_hasBig spec M hp.1, hp.2.1, hp.2.2] at this
      omega
  · simp only [hp, ite_false]
    have hnonempty : hasBig spec M ∨ par spec M = 1 ∨ qCount spec M > 0 := by
      have hp01 := par_eq_zero_or_one spec M
      by_cases hb : hasBig spec M
      · exact Or.inl hb
      · by_cases hpar : par spec M = 1
        · exact Or.inr (Or.inl hpar)
        · have hpar0 : par spec M = 0 := by omega
          by_cases hq : qCount spec M > 0
          · exact Or.inr (Or.inr hq)
          · have hq0 : qCount spec M = 0 := by omega
            exact False.elim (hp ⟨hb, hpar0, hq0⟩)
    by_cases hge0 : W spec M ≥ 0
    · simp only [hge0, ite_true, HasOutcome]
      exact ⟨hWL.mpr ⟨hnonempty, by omega⟩, fun hr => by
        have := hWR.mp hr; unfold spaRWin at this; omega⟩
    · simp only [hge0, ite_false]
      by_cases heq : W spec M = -1
      · simp only [heq, ite_true, HasOutcome]
        exact ⟨hWL.mpr ⟨hnonempty, by omega⟩, hWR.mpr (by unfold spaRWin; omega)⟩
      · simp only [heq, ite_false, HasOutcome]
        exact ⟨fun hl => by
          have := (hWL.mp hl).2; omega,
          hWR.mpr (by unfold spaRWin; omega)⟩

end PartizanOctal
