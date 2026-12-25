import UpStarOctal.Core

namespace UpStarOctal

/-- Abstract specification for an Up-Star three-state one-counter SPA invariant. -/
structure UpStarSpec where
  w     : Nat → Int
  isOne : Nat → Bool
  cwt   : Nat → Nat

/-- Additive weight `W(M) = ∑_{h ∈ M} w(h) ∈ ℤ`. -/
def W (spec : UpStarSpec) : List Nat → Int
  | [] => 0
  | h :: hs => spec.w h + W spec hs

theorem W_nil (spec : UpStarSpec) : W spec [] = 0 := rfl

theorem W_cons (spec : UpStarSpec) (h : Nat) (hs : List Nat) :
    W spec (h :: hs) = spec.w h + W spec hs := rfl

theorem W_append (spec : UpStarSpec) (xs ys : List Nat) :
    W spec (xs ++ ys) = W spec xs + W spec ys := by
  induction xs with
  | nil => simp [W]
  | cons x xs ih => simp [W, ih, Int.add_assoc]

theorem W_replace (spec : UpStarSpec) (pre post : List Nat) (h : Nat) (nh : List Nat) :
    W spec (pre ++ nh ++ post) = W spec (pre ++ h :: post) + W spec nh - spec.w h := by
  simp [W_append, W_cons]
  omega

theorem W_replicate (spec : UpStarSpec) (n h : Nat) :
    W spec (List.replicate n h) = (n : Int) * spec.w h := by
  induction n with
  | zero => simp [W]
  | succ k ih =>
    simp [List.replicate_succ, W, ih, Int.add_mul, Int.add_comm]

/-- Count of `isOne` heaps in a position. -/
def ones (spec : UpStarSpec) (M : List Nat) : Nat :=
  (M.filter spec.isOne).length

theorem ones_nil (spec : UpStarSpec) : ones spec [] = 0 := rfl

theorem ones_cons (spec : UpStarSpec) (h : Nat) (hs : List Nat) :
    ones spec (h :: hs) = (if spec.isOne h then 1 else 0) + ones spec hs := by
  unfold ones
  cases h1 : spec.isOne h <;> simp [List.filter, h1] <;> omega

theorem ones_append (spec : UpStarSpec) (xs ys : List Nat) :
    ones spec (xs ++ ys) = ones spec xs + ones spec ys := by
  unfold ones
  simp [List.filter_append, List.length_append]

theorem ones_replace (spec : UpStarSpec) (pre post : List Nat) (h : Nat) (nh : List Nat) :
    (ones spec (pre ++ nh ++ post) : Int) =
      (ones spec (pre ++ h :: post) : Int) + (ones spec nh : Int) -
        (if spec.isOne h then (1 : Int) else 0) := by
  simp [ones_append, ones_cons]
  cases spec.isOne h <;> simp <;> omega

theorem ones_replicate (spec : UpStarSpec) (n h : Nat) :
    ones spec (List.replicate n h) = if spec.isOne h then n else 0 := by
  induction n with
  | zero => simp [ones]
  | succ k ih =>
    rw [List.replicate_succ, ones_cons, ih]
    cases spec.isOne h <;> simp <;> omega

/-- Parity bit `p(M) = (W(M) + ones(M)) mod 2 == 1`. -/
def par (spec : UpStarSpec) (M : List Nat) : Bool :=
  (W spec M + (ones spec M : Int)) % 2 != 0

theorem par_eq_true_iff (spec : UpStarSpec) (M : List Nat) :
    par spec M = true ↔ (W spec M + (ones spec M : Int)) % 2 = 1 := by
  unfold par
  simp only [bne_iff_ne, ne_eq]
  omega

theorem par_eq_false_iff (spec : UpStarSpec) (M : List Nat) :
    par spec M = false ↔ (W spec M + (ones spec M : Int)) % 2 = 0 := by
  unfold par
  cases h : ((W spec M + (ones spec M : Int)) % 2 != 0) <;> simp_all <;> omega

theorem par_replace_delta (spec : UpStarSpec) (pre post : List Nat) (h : Nat) (nh : List Nat) :
    par spec (pre ++ nh ++ post) =
      let s := (W spec nh - spec.w h) +
        ((ones spec nh : Int) - (if spec.isOne h then (1 : Int) else 0))
      if s % 2 = 0 then par spec (pre ++ h :: post) else !(par spec (pre ++ h :: post)) := by
  have hw := W_replace spec pre post h nh
  have ho := ones_replace spec pre post h nh
  dsimp only
  by_cases hs : ((W spec nh - spec.w h) +
      ((ones spec nh : Int) - (if spec.isOne h then (1 : Int) else 0))) % 2 = 0
  · simp only [hs, ite_true]
    cases hp : par spec (pre ++ h :: post)
    · rw [par_eq_false_iff] at hp ⊢; omega
    · rw [par_eq_true_iff] at hp ⊢; omega
  · simp only [hs, ite_false]
    cases hp : par spec (pre ++ h :: post)
    · rw [par_eq_false_iff] at hp
      simp only [Bool.not_false]
      rw [par_eq_true_iff]; omega
    · rw [par_eq_true_iff] at hp
      simp only [Bool.not_true]
      rw [par_eq_false_iff]; omega

/-- Uncapped counter sum `∑_{h ∈ M} cwt(h)`. -/
def rawC (spec : UpStarSpec) : List Nat → Nat
  | [] => 0
  | h :: hs => spec.cwt h + rawC spec hs

theorem rawC_nil (spec : UpStarSpec) : rawC spec [] = 0 := rfl

theorem rawC_cons (spec : UpStarSpec) (h : Nat) (hs : List Nat) :
    rawC spec (h :: hs) = spec.cwt h + rawC spec hs := rfl

theorem rawC_append (spec : UpStarSpec) (xs ys : List Nat) :
    rawC spec (xs ++ ys) = rawC spec xs + rawC spec ys := by
  induction xs with
  | nil => simp [rawC]
  | cons x xs ih => simp [rawC, ih, Nat.add_assoc]

theorem rawC_replace (spec : UpStarSpec) (pre post : List Nat) (h : Nat) (nh : List Nat) :
    (rawC spec (pre ++ nh ++ post) : Int) =
      (rawC spec (pre ++ h :: post) : Int) + (rawC spec nh : Int) - (spec.cwt h : Int) := by
  simp [rawC_append, rawC_cons]
  omega

theorem rawC_replicate (spec : UpStarSpec) (n h : Nat) :
    rawC spec (List.replicate n h) = n * spec.cwt h := by
  induction n with
  | zero => simp [rawC]
  | succ k ih =>
    simp [List.replicate_succ, rawC, ih, Nat.succ_mul]
    omega

/-- Three-state capped counter `c(M) = min 2 (rawC(M)) ∈ {0, 1, 2}`. -/
def cVal (spec : UpStarSpec) (M : List Nat) : Nat :=
  min 2 (rawC spec M)

theorem cVal_le_two (spec : UpStarSpec) (M : List Nat) : cVal spec M ≤ 2 := by
  unfold cVal; omega

/-- Helper: if `rawC spec M > 0`, there is some `h ∈ M` with `spec.cwt h > 0`. -/
theorem exists_mem_of_rawC_pos (spec : UpStarSpec) {M : List Nat}
    (hc : rawC spec M > 0) : ∃ h ∈ M, spec.cwt h > 0 := by
  induction M with
  | nil => simp [rawC] at hc
  | cons x xs ih =>
    by_cases hx : spec.cwt x > 0
    · exact ⟨x, List.Mem.head xs, hx⟩
    · have hc' : rawC spec xs > 0 := by simp [rawC] at hc; omega
      rcases ih hc' with ⟨h, hh, hch⟩
      exact ⟨h, List.Mem.tail x hh, hch⟩

/-- Helper: if `ones spec M > 0`, there is some `h ∈ M` with `spec.isOne h = true`. -/
theorem exists_mem_of_ones_pos (spec : UpStarSpec) {M : List Nat}
    (ho : ones spec M > 0) : ∃ h ∈ M, spec.isOne h = true := by
  induction M with
  | nil => simp [ones] at ho
  | cons x xs ih =>
    cases hpx : spec.isOne x with
    | true => exact ⟨x, List.Mem.head xs, hpx⟩
    | false =>
      have ho' : ones spec xs > 0 := by
        rw [ones_cons, hpx] at ho
        simp at ho
        exact ho
      rcases ih ho' with ⟨h, hh, hph⟩
      exact ⟨h, List.Mem.tail x hh, hph⟩

/-- Helper: if `W spec M > 0`, there is some `h ∈ M` with `spec.w h > 0`. -/
theorem exists_mem_of_W_pos (spec : UpStarSpec) {M : List Nat}
    (hw : W spec M > 0) : ∃ h ∈ M, spec.w h > 0 := by
  induction M with
  | nil => simp [W] at hw
  | cons x xs ih =>
    by_cases hx : spec.w x > 0
    · exact ⟨x, List.Mem.head xs, hx⟩
    · have hw' : W spec xs > 0 := by simp [W] at hw; omega
      rcases ih hw' with ⟨h, hh, hwh⟩
      exact ⟨h, List.Mem.tail x hh, hwh⟩

/-- Helper: if `W spec M < 0`, there is some `h ∈ M` with `spec.w h < 0`. -/
theorem exists_mem_of_W_neg (spec : UpStarSpec) {M : List Nat}
    (hw : W spec M < 0) : ∃ h ∈ M, spec.w h < 0 := by
  induction M with
  | nil => simp [W] at hw
  | cons x xs ih =>
    by_cases hx : spec.w x < 0
    · exact ⟨x, List.Mem.head xs, hx⟩
    · have hw' : W spec xs < 0 := by simp [W] at hw; omega
      rcases ih hw' with ⟨h, hh, hwh⟩
      exact ⟨h, List.Mem.tail x hh, hwh⟩

/-- Left winning predicate `LWin_Φ(M)`. -/
def LWin (spec : UpStarSpec) (M : List Nat) : Prop :=
  W spec M ≥ 1 ∨
  (W spec M = 0 ∧ (par spec M = true ∨ cVal spec M ≥ 1)) ∨
  (W spec M = -1 ∧ par spec M = true)

/-- Right winning predicate `RWin_Φ(M)`. -/
def RWin (spec : UpStarSpec) (M : List Nat) : Prop :=
  W spec M ≤ -1 ∨
  (W spec M = 0 ∧ par spec M = true) ∨
  (W spec M = 1 ∧ par spec M = true ∧ cVal spec M ≤ 1)

/-- Computable outcome class determined by `(LWin, RWin)`. -/
def upStarOutcome (spec : UpStarSpec) (M : List Nat) : Outcome :=
  let w := W spec M
  let p := par spec M
  let c := cVal spec M
  if w = 0 ∧ p = false ∧ c = 0 then Outcome.P
  else if w ≥ 2 ∨ (w = 1 ∧ (p = false ∨ c ≥ 2)) ∨ (w = 0 ∧ p = false ∧ c ≥ 1) then Outcome.L
  else if w ≤ -2 ∨ (w = -1 ∧ p = false) then Outcome.R
  else Outcome.N

/-- Theorem 1 (Abstract Up-Star Three-State One-Counter SPA Certification Criterion).
    Given the four local move-obligation invariants (`L-Win`, `L-Loss`, `R-Win`, `R-Loss`),
    strong induction on `totalTokens M` proves exact soundness and completeness for
    `WinsL`, `WinsR`, and `HasOutcome` on every finite multiset of positive heap sizes. -/
theorem upstar_soundness_and_completeness
    (G : PartizanGame) (spec : UpStarSpec)
    (lWin_step : ∀ M, AllPos M → LWin spec M → ∃ M', MoveL G M M' ∧ ¬ RWin spec M')
    (lLoss_step : ∀ M, AllPos M → ¬ LWin spec M → ∀ M', MoveL G M M' → RWin spec M')
    (rWin_step : ∀ M, AllPos M → RWin spec M → ∃ M', MoveR G M M' ∧ ¬ LWin spec M')
    (rLoss_step : ∀ M, AllPos M → ¬ RWin spec M → ∀ M', MoveR G M M' → LWin spec M') :
    ∀ M, AllPos M →
      (WinsL G M ↔ LWin spec M) ∧
      (WinsR G M ↔ RWin spec M) ∧
      HasOutcome G M (upStarOutcome spec M) := by
  have hmain : ∀ n M, totalTokens M ≤ n → AllPos M →
      (WinsL G M ↔ LWin spec M) ∧ (WinsR G M ↔ RWin spec M) := by
    intro n
    induction n with
    | zero =>
      intro M hle hpos
      have hWL : WinsL G M ↔ LWin spec M := by
        rw [winsL_iff]
        constructor
        · intro ⟨M', hm, _⟩
          have hd := move_decreases hm
          omega
        · intro hlw
          rcases lWin_step M hpos hlw with ⟨M', hm, _⟩
          have hd := move_decreases hm
          omega
      have hWR : WinsR G M ↔ RWin spec M := by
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
      have hWL : WinsL G M ↔ LWin spec M := by
        rw [winsL_iff]
        constructor
        · intro ⟨M', hm, hnr⟩
          have hd := move_decreases hm
          have hpos' := move_allPos hpos hm
          have hih := (ih M' (by omega) hpos').2
          have hnw : ¬ RWin spec M' := fun hs => hnr (hih.mpr hs)
          by_cases hlw : LWin spec M
          · exact hlw
          · exact False.elim (hnw (lLoss_step M hpos hlw M' hm))
        · intro hlw
          rcases lWin_step M hpos hlw with ⟨M', hm, hnr⟩
          have hd := move_decreases hm
          have hpos' := move_allPos hpos hm
          have hih := (ih M' (by omega) hpos').2
          exact ⟨M', hm, fun hr => hnr (hih.mp hr)⟩
      have hWR : WinsR G M ↔ RWin spec M := by
        rw [winsR_iff]
        constructor
        · intro ⟨M', hm, hnl⟩
          have hd := move_decreases hm
          have hpos' := move_allPos hpos hm
          have hih := (ih M' (by omega) hpos').1
          have hnlw : ¬ LWin spec M' := fun hs => hnl (hih.mpr hs)
          by_cases hrw : RWin spec M
          · exact hrw
          · exact False.elim (hnlw (rLoss_step M hpos hrw M' hm))
        · intro hrw
          rcases rWin_step M hpos hrw with ⟨M', hm, hnl⟩
          have hd := move_decreases hm
          have hpos' := move_allPos hpos hm
          have hih := (ih M' (by omega) hpos').1
          exact ⟨M', hm, fun hl => hnl (hih.mp hl)⟩
      exact ⟨hWL, hWR⟩
  intro M hpos
  have ⟨hWL, hWR⟩ := hmain (totalTokens M) M (Nat.le_refl _) hpos
  refine ⟨hWL, hWR, ?_⟩
  unfold upStarOutcome
  dsimp only
  cases hp : par spec M
  · -- par = false
    simp only [true_or, and_true, true_and]
    split
    · next hP =>
      refine ⟨fun hl => ?_, fun hr => ?_⟩
      · have := hWL.mp hl; unfold LWin at this; rw [hp] at this; simp at this; omega
      · have := hWR.mp hr; unfold RWin at this; rw [hp] at this; simp at this; omega
    · next hP =>
      split
      · next hL =>
        refine ⟨hWL.mpr ?_, fun hr => ?_⟩
        · unfold LWin; rw [hp]; simp; omega
        · have := hWR.mp hr; unfold RWin at this; rw [hp] at this; simp at this; omega
      · next hL =>
        split
        · next hR =>
          refine ⟨fun hl => ?_, hWR.mpr ?_⟩
          · have := hWL.mp hl; unfold LWin at this; rw [hp] at this; simp at this; omega
          · unfold RWin; rw [hp]; simp; omega
        · next hR => omega
  · -- par = true
    simp only [Bool.true_eq_false, false_or, false_and, and_false, or_false, ite_false]
    split
    · next hL =>
      refine ⟨hWL.mpr ?_, fun hr => ?_⟩
      · unfold LWin; rw [hp]; simp; omega
      · have := hWR.mp hr; unfold RWin at this; rw [hp] at this; simp at this; omega
    · next hL =>
      split
      · next hR =>
        refine ⟨fun hl => ?_, hWR.mpr ?_⟩
        · have := hWL.mp hl; unfold LWin at this; rw [hp] at this; simp at this; omega
        · unfold RWin; rw [hp]; simp; omega
      · next hR =>
        refine ⟨hWL.mpr ?_, hWR.mpr ?_⟩
        · unfold LWin; rw [hp]; simp; omega
        · unfold RWin; rw [hp]; simp; omega

end UpStarOctal
