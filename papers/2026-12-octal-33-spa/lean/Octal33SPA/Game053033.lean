import Octal33SPA.Core

namespace Octal33SPA

/-- The partizan octal game `0.53:0.33`. -/
def game053033 : PartizanGame :=
  { left := { d1 := 5, d2 := 3 }, right := { d1 := 3, d2 := 3 } }

/-- Heap weight for `0.53:0.33`. -/
def w53 (h : Nat) : Int :=
  match h with
  | 0 => 0
  | 1 => 0
  | 2 => -1
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 1
  | _ => (((h - 3) / 2 : Nat) : Int)

/-- Heap parity bit for `0.53:0.33` (`p(h) = 1` iff `h = 1`). -/
def p53 (h : Nat) : Bool := h == 1

def W53 : List Nat → Int
  | [] => 0
  | h :: hs => w53 h + W53 hs

def P53 : List Nat → Bool
  | [] => false
  | h :: hs => xor (p53 h) (P53 hs)

def N3 : List Nat → Nat
  | [] => 0
  | h :: hs => (if h = 3 then 1 else 0) + N3 hs

def H6 : List Nat → Bool
  | [] => false
  | h :: hs => (h >= 6) || H6 hs

theorem W53_append (xs ys : List Nat) : W53 (xs ++ ys) = W53 xs + W53 ys := by
  induction xs with
  | nil => simp [W53]
  | cons x xs ih => simp [W53, ih, Int.add_assoc]

theorem P53_append (xs ys : List Nat) : P53 (xs ++ ys) = xor (P53 xs) (P53 ys) := by
  induction xs with
  | nil => simp [P53]
  | cons x xs ih => simp [P53, ih]

theorem N3_append (xs ys : List Nat) : N3 (xs ++ ys) = N3 xs + N3 ys := by
  induction xs with
  | nil => simp [N3]
  | cons x xs ih => simp [N3, ih, Nat.add_assoc]

theorem H6_append (xs ys : List Nat) : H6 (xs ++ ys) = (H6 xs || H6 ys) := by
  induction xs with
  | nil => simp [H6]
  | cons x xs ih => simp [H6, ih, Bool.or_assoc]

/-- SPA outcome classifier for `0.53:0.33`. -/
def classify53 (W : Int) (p : Bool) (n3 : Nat) (h6 : Bool) : Outcome :=
  if h6 then
    if W ≥ 2 then Outcome.L
    else if W = 1 then
      if p then Outcome.L else Outcome.N
    else if W = 0 then
      if p then Outcome.N else Outcome.R
    else Outcome.R
  else
    if W ≥ 2 then Outcome.L
    else if W = 1 then
      if p || decide (n3 ≥ 2) then Outcome.L else Outcome.N
    else if W = 0 then
      if p then Outcome.N
      else if n3 ≥ 1 then Outcome.L
      else Outcome.P
    else if W = -1 then
      if p then Outcome.R else Outcome.N
    else Outcome.R

def predL53 (W : Int) (p : Bool) (n3 : Nat) (h6 : Bool) : Prop :=
  if h6 then W ≥ 1 ∨ (W = 0 ∧ p = true)
  else W ≥ 1 ∨ (W = 0 ∧ (p = true ∨ n3 ≥ 1)) ∨ (W = -1 ∧ p = false)

def predR53 (W : Int) (p : Bool) (n3 : Nat) (h6 : Bool) : Prop :=
  if h6 then W ≤ 0 ∨ (W = 1 ∧ p = false)
  else W ≤ -1 ∨ (W = 0 ∧ p = true) ∨ (W = 1 ∧ p = false ∧ n3 < 2)

theorem classify53_iff_preds (G : PartizanGame) (M : List Nat)
    (W : Int) (p : Bool) (n3 : Nat) (h6 : Bool)
    (hL : WinsL G M ↔ predL53 W p n3 h6)
    (hR : WinsR G M ↔ predR53 W p n3 h6) :
    HasOutcome G M (classify53 W p n3 h6) := by
  cases h6
  · unfold classify53; simp only [Bool.false_eq_true, ite_false]
    by_cases h2 : W ≥ 2
    · simp only [h2, ite_true, HasOutcome]
      exact ⟨hL.mpr (by unfold predL53; simp; omega),
             fun hr => by have := hR.mp hr; unfold predR53 at this; simp at this; omega⟩
    · simp only [h2, ite_false]
      by_cases h1 : W = 1
      · simp only [h1, ite_true]
        cases p
        · simp only [Bool.false_or]
          by_cases hn2 : n3 ≥ 2
          · simp only [decide_eq_true hn2, ite_true, HasOutcome]
            exact ⟨hL.mpr (by unfold predL53; simp; omega),
                   fun hr => by have := hR.mp hr; unfold predR53 at this; simp [h1] at this; omega⟩
          · simp only [decide_eq_false hn2, Bool.false_eq_true, ite_false, HasOutcome]
            exact ⟨hL.mpr (by unfold predL53; simp; omega),
                   hR.mpr (by unfold predR53; simp [h1]; omega)⟩
        · simp only [Bool.true_or, ite_true, HasOutcome]
          exact ⟨hL.mpr (by unfold predL53; simp; omega),
                 fun hr => by have := hR.mp hr; unfold predR53 at this; simp [h1] at this⟩
      · simp only [h1, ite_false]
        by_cases h0 : W = 0
        · simp only [h0, ite_true]
          cases p
          · simp only [Bool.false_eq_true, ite_false]
            by_cases hn1 : n3 ≥ 1
            · simp only [hn1, ite_true, HasOutcome]
              exact ⟨hL.mpr (by unfold predL53; simp [h0]; omega),
                     fun hr => by have := hR.mp hr; unfold predR53 at this; simp [h0] at this⟩
            · simp only [hn1, ite_false, HasOutcome]
              exact ⟨fun hl => by have := hL.mp hl; unfold predL53 at this; simp [h0] at this; omega,
                     fun hr => by have := hR.mp hr; unfold predR53 at this; simp [h0] at this⟩
          · simp only [ite_true, HasOutcome]
            exact ⟨hL.mpr (by unfold predL53; simp [h0]),
                   hR.mpr (by unfold predR53; simp [h0])⟩
        · simp only [h0, ite_false]
          by_cases hm1 : W = -1
          · simp only [hm1, ite_true]
            cases p
            · simp only [Bool.false_eq_true, ite_false, HasOutcome]
              exact ⟨hL.mpr (by unfold predL53; simp [hm1]),
                     hR.mpr (by unfold predR53; simp [hm1])⟩
            · simp only [ite_true, HasOutcome]
              exact ⟨fun hl => by have := hL.mp hl; unfold predL53 at this; simp [hm1] at this,
                     hR.mpr (by unfold predR53; simp [hm1])⟩
          · simp only [hm1, ite_false, HasOutcome]
            exact ⟨fun hl => by have := hL.mp hl; unfold predL53 at this; simp at this; omega,
                   hR.mpr (by unfold predR53; simp; omega)⟩
  · unfold classify53; simp only [ite_true]
    by_cases h2 : W ≥ 2
    · simp only [h2, ite_true, HasOutcome]
      exact ⟨hL.mpr (by unfold predL53; simp; omega),
             fun hr => by have := hR.mp hr; unfold predR53 at this; simp at this; omega⟩
    · simp only [h2, ite_false]
      by_cases h1 : W = 1
      · simp only [h1, ite_true]
        cases p
        · simp only [Bool.false_eq_true, ite_false, HasOutcome]
          exact ⟨hL.mpr (by unfold predL53; simp; omega),
                 hR.mpr (by unfold predR53; simp [h1])⟩
        · simp only [ite_true, HasOutcome]
          exact ⟨hL.mpr (by unfold predL53; simp; omega),
                 fun hr => by have := hR.mp hr; unfold predR53 at this; simp [h1] at this⟩
      · simp only [h1, ite_false]
        by_cases h0 : W = 0
        · simp only [h0, ite_true]
          cases p
          · simp only [Bool.false_eq_true, ite_false, HasOutcome]
            exact ⟨fun hl => by have := hL.mp hl; unfold predL53 at this; simp [h0] at this,
                   hR.mpr (by unfold predR53; simp [h0])⟩
          · simp only [ite_true, HasOutcome]
            exact ⟨hL.mpr (by unfold predL53; simp [h0]),
                   hR.mpr (by unfold predR53; simp [h0])⟩
        · simp only [h0, ite_false, HasOutcome]
          exact ⟨fun hl => by have := hL.mp hl; unfold predL53 at this; simp at this; omega,
                 hR.mpr (by unfold predR53; simp; omega)⟩

-- Basic heap value lemmas for w53, p53, N3, H6
theorem w53_ge_7 {h : Nat} (hh : h ≥ 7) : w53 h = (((h - 3) / 2 : Nat) : Int) := by
  match h with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
  | n + 7 => rfl

theorem w53_nonneg_of_ne_2 {h : Nat} (h2 : h ≠ 2) : w53 h ≥ 0 := by
  match h with
  | 0 | 1 | 3 | 4 | 5 | 6 => decide
  | 2 => contradiction
  | n + 7 => simp [w53]; omega

theorem w53_le_0_of_lt_5 {h : Nat} (hh : h < 5) : w53 h ≤ 0 := by
  match h with
  | 0 | 1 | 2 | 3 | 4 => decide
  | n + 5 => omega

theorem w53_ge_1_of_ge_5 {h : Nat} (hh : h ≥ 5) : w53 h ≥ 1 := by
  match h with
  | 0 | 1 | 2 | 3 | 4 => omega
  | 5 | 6 => decide
  | n + 7 => simp [w53]; omega

theorem w53_ge_2_of_ge_7 {h : Nat} (hh : h ≥ 7) : w53 h ≥ 2 := by
  rw [w53_ge_7 hh]; omega

theorem mem_2_of_W53_lt_0 {M : List Nat} (hW : W53 M < 0) : 2 ∈ M := by
  induction M with
  | nil => simp [W53] at hW
  | cons x xs ih =>
    simp [W53] at hW
    by_cases hx2 : x = 2
    · subst hx2; exact List.Mem.head xs
    · have := w53_nonneg_of_ne_2 hx2
      exact List.Mem.tail x (ih (by omega))

theorem exists_ge_5_of_W53_gt_0 {M : List Nat} (hW : W53 M ≥ 1) : ∃ h ∈ M, h ≥ 5 := by
  induction M with
  | nil => simp [W53] at hW
  | cons x xs ih =>
    simp [W53] at hW
    by_cases hx5 : x ≥ 5
    · exact ⟨x, List.Mem.head xs, hx5⟩
    · have := w53_le_0_of_lt_5 (by omega : x < 5)
      rcases ih (by omega) with ⟨y, hy, hy5⟩
      exact ⟨y, List.Mem.tail x hy, hy5⟩

theorem mem_1_of_P53_true {M : List Nat} (hP : P53 M = true) : 1 ∈ M := by
  induction M with
  | nil => simp [P53] at hP
  | cons x xs ih =>
    simp [P53] at hP
    by_cases hx1 : x = 1
    · subst hx1; exact List.Mem.head xs
    · have hpx : p53 x = false := by unfold p53; exact decide_eq_false hx1
      rw [hpx] at hP; simp at hP
      exact List.Mem.tail x (ih hP)

theorem mem_3_of_N3_pos {M : List Nat} (hn : N3 M ≥ 1) : 3 ∈ M := by
  induction M with
  | nil => simp [N3] at hn
  | cons x xs ih =>
    simp [N3] at hn
    by_cases hx3 : x = 3
    · subst hx3; exact List.Mem.head xs
    · simp [hx3] at hn
      exact List.Mem.tail x (ih hn)

theorem exists_ge_6_of_H6_true {M : List Nat} (h6 : H6 M = true) : ∃ h ∈ M, h ≥ 6 := by
  induction M with
  | nil => simp [H6] at h6
  | cons x xs ih =>
    simp [H6] at h6
    rcases h6 with hx6 | hxs
    · exact ⟨x, List.Mem.head xs, hx6⟩
    · rcases ih hxs with ⟨y, hy, hy6⟩
      exact ⟨y, List.Mem.tail x hy, hy6⟩

theorem H6_true_of_mem_ge_6 {M : List Nat} {h : Nat} (hm : h ∈ M) (hh : h ≥ 6) : H6 M = true := by
  induction M with
  | nil => cases hm
  | cons x xs ih =>
    simp [H6]
    cases hm with
    | head => exact Or.inl hh
    | tail _ ht => exact Or.inr (ih ht)

theorem lt_6_of_H6_false {M : List Nat} (h6 : H6 M = false) {h : Nat} (hm : h ∈ M) : h < 6 := by
  by_cases hge : h ≥ 6
  · have := H6_true_of_mem_ge_6 hm hge; rw [h6] at this; cases this
  · omega

theorem N3_eq_0_of_not_mem_3 {M : List Nat} (hn3 : 3 ∉ M) : N3 M = 0 := by
  induction M with
  | nil => rfl
  | cons x xs ih =>
    have hx3 : x ≠ 3 := fun h => hn3 (h ▸ List.Mem.head xs)
    have hxs : 3 ∉ xs := fun h => hn3 (List.Mem.tail x h)
    simp [N3, hx3, ih hxs]

theorem W53_ge_0_of_not_mem_2 {M : List Nat} (hn2 : 2 ∉ M) : W53 M ≥ 0 := by
  induction M with
  | nil => simp [W53]
  | cons x xs ih =>
    have hx2 : x ≠ 2 := fun h => hn2 (h ▸ List.Mem.head xs)
    have h1 := w53_nonneg_of_ne_2 hx2
    have h2 := ih (fun h => hn2 (List.Mem.tail x h))
    simp [W53]; omega

-- Single-heap move-delta bounds for 0.53:0.33
theorem left_split_le_m1_53 {h a b : Nat} (hh7 : h ≥ 7) (ha : a ≥ 1) (hb : b ≥ 1) (hab : a + b + 1 = h) :
    w53 a + w53 b ≤ w53 h - 1 := by
  rw [w53_ge_7 hh7]
  by_cases ha7 : a ≥ 7 <;> by_cases hb7 : b ≥ 7
  · rw [w53_ge_7 ha7, w53_ge_7 hb7]; omega
  · rw [w53_ge_7 ha7]
    have : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [w53]; omega)
  · rw [w53_ge_7 hb7]
    have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [w53]; omega)
  · have ha' : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
    have hb' : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [w53]; omega)

theorem left_move_bounds_53 {h : Nat} {nh : List Nat}
    (hmv : OctalMove game053033.left h nh) :
    W53 nh - w53 h ≤ 1 ∧
    (W53 nh - w53 h = 1 → h = 2 ∧ nh = []) ∧
    (h ≥ 4 → W53 nh - w53 h ≤ -1) ∧
    (h < 6 → H6 nh = false) := by
  cases hmv with
  | take1_0 _ => decide
  | take1_1 _ hb _ => simp [game053033, OctalRules.bit1] at hb
  | take2_0 _ => decide
  | take2_2 _ _ _ hb _ _ _ => simp [game053033, OctalRules.bit2] at hb
  | take2_1 h _ hh =>
    by_cases h8 : h ≤ 8
    · have : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have h1 : w53 h = (((h - 3) / 2 : Nat) : Int) := w53_ge_7 (by omega)
      have h2 : w53 (h - 2) = (((h - 2 - 3) / 2 : Nat) : Int) := w53_ge_7 (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [W53, h1, h2]; omega
      · intro heq; simp only [W53] at heq; rw [h1, h2] at heq; omega
      · intro _; simp only [W53, h1, h2]; omega
      · intro hlt; omega
  | take1_2 h a b _ ha hb hab =>
    by_cases h6 : h ≤ 6
    · have hh : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by omega
      rcases hh with rfl | rfl | rfl | rfl
      · have : a = 1 ∧ b = 1 := by omega
        rcases this with ⟨rfl, rfl⟩; decide
      · have : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · have : (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 1) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · have : (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 1) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · have hle := left_split_le_m1_53 (by omega : h ≥ 7) ha hb hab
      refine ⟨by simp [W53]; omega, fun heq => by simp [W53] at heq; omega,
              fun _ => by simp [W53]; omega, fun hlt => by omega⟩

theorem right_move_bounds_53 {h : Nat} {nh : List Nat}
    (hmv : OctalMove game053033.right h nh) :
    W53 nh - w53 h ≥ -1 ∧
    (W53 nh - w53 h = -1 → P53 nh = p53 h) ∧
    (h < 6 → H6 nh = false) ∧
    (h < 6 → W53 nh - w53 h = -1 → N3 nh + 1 ≥ N3 [h]) ∧
    (h < 6 → W53 nh - w53 h = 0 → P53 nh = p53 h → N3 nh ≥ 1) := by
  cases hmv with
  | take1_0 _ => decide
  | take2_0 _ => decide
  | take1_2 _ _ _ hb _ _ _ => simp [game053033, OctalRules.bit2] at hb
  | take2_2 _ _ _ hb _ _ _ => simp [game053033, OctalRules.bit2] at hb
  | take1_1 h _ hh =>
    by_cases h8 : h ≤ 8
    · have : h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have h1 : w53 h = (((h - 3) / 2 : Nat) : Int) := w53_ge_7 (by omega)
      have h2 : w53 (h - 1) = (((h - 1 - 3) / 2 : Nat) : Int) := w53_ge_7 (by omega)
      have hw1 : W53 [h - 1] = w53 (h - 1) := by simp [W53]
      refine ⟨(by rw [hw1, h1, h2]; omega), fun _ => by simp [P53, p53, beq_eq_false_iff_ne.mpr (by omega : h - 1 ≠ 1), beq_eq_false_iff_ne.mpr (by omega : h ≠ 1)],
              fun hlt => by omega, fun hlt _ => by omega, fun hlt _ _ => by omega⟩
  | take2_1 h _ hh =>
    by_cases h8 : h ≤ 8
    · have : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have h1 : w53 h = (((h - 3) / 2 : Nat) : Int) := w53_ge_7 (by omega)
      have h2 : w53 (h - 2) = (((h - 2 - 3) / 2 : Nat) : Int) := w53_ge_7 (by omega)
      have hw2 : W53 [h - 2] = w53 (h - 2) := by simp [W53]
      refine ⟨(by rw [hw2, h1, h2]; omega), fun _ => by simp [P53, p53, beq_eq_false_iff_ne.mpr (by omega : h - 2 ≠ 1), beq_eq_false_iff_ne.mpr (by omega : h ≠ 1)],
              fun hlt => by omega, fun hlt _ => by omega, fun hlt _ _ => by omega⟩

theorem move_WPN53 (pre post nh : List Nat) (h : Nat) :
    W53 (pre ++ nh ++ post) = W53 (pre ++ h :: post) + (W53 nh - w53 h) ∧
    P53 (pre ++ nh ++ post) = xor (P53 (pre ++ h :: post)) (xor (p53 h) (P53 nh)) ∧
    N3 (pre ++ nh ++ post) + N3 [h] = N3 (pre ++ h :: post) + N3 nh := by
  refine ⟨?_, ?_, ?_⟩
  · simp [W53_append, W53]; omega
  · simp [P53_append, P53]
    cases P53 pre <;> cases p53 h <;> cases P53 post <;> cases P53 nh <;> rfl
  · simp [N3_append, N3]; omega

-- Obligation 1: Left soundness for 0.53:0.33
theorem left_sound_53 {M M' : List Nat} (_hp : AllPos M)
    (hnotL : ¬ predL53 (W53 M) (P53 M) (N3 M) (H6 M))
    (hm : MoveL game053033 M M') :
    predR53 (W53 M') (P53 M') (N3 M') (H6 M') := by
  cases hm with
  | mk pre post h nh hmv =>
    have ⟨hdw, hdw1, hge4, hlt6⟩ := left_move_bounds_53 hmv
    have ⟨hW', hP', hN'⟩ := move_WPN53 pre post nh h
    cases hH : H6 (pre ++ h :: post)
    · -- H6 M = false -> H6 M' = false
      have hhlt6 : h < 6 := lt_6_of_H6_false hH (List.mem_append_right pre (List.Mem.head post))
      have hHpre : H6 pre = false := by simp [H6_append, H6] at hH; exact hH.1
      have hHpost : H6 post = false := by simp [H6_append, H6] at hH; exact hH.2.2
      have hH' : H6 (pre ++ nh ++ post) = false := by simp [H6_append, hHpre, hHpost, hlt6 hhlt6]
      unfold predL53 at hnotL; rw [hH] at hnotL; simp at hnotL
      unfold predR53; rw [hH']; simp only [Bool.false_eq_true, ite_false]
      by_cases hWm2 : W53 (pre ++ h :: post) ≤ -2
      · left; omega
      · by_cases hWm1 : W53 (pre ++ h :: post) = -1
        · have hPt : P53 (pre ++ h :: post) = true := hnotL.2.2 hWm1
          by_cases h1 : W53 nh - w53 h = 1
          · rcases hdw1 h1 with ⟨rfl, rfl⟩
            right; left
            rw [hW', hP', hWm1, hPt]; decide
          · left; omega
        · -- W = 0, P = false, N3 = 0
          have hW0 : W53 (pre ++ h :: post) = 0 := by omega
          have hPf : P53 (pre ++ h :: post) = false := (hnotL.2.1 hW0).1
          have hN0 : N3 (pre ++ h :: post) = 0 := by
            have := hnotL.2.1 hW0; omega
          by_cases h1 : W53 nh - w53 h = 1
          · rcases hdw1 h1 with ⟨rfl, rfl⟩
            right; right
            refine ⟨by rw [hW', hW0]; decide, by rw [hP', hPf]; decide, ?_⟩
            simp only [N3, Nat.reduceEqDiff, ite_false] at hN'; omega
          · by_cases hh4 : h ≥ 4
            · have := hge4 hh4; left; omega
            · have hh13 : h = 1 ∨ h = 2 ∨ h = 3 := by
                have := octalMove_src_pos hmv; omega
              rcases hh13 with rfl | rfl | rfl
              · cases hmv with
                | take1_0 _ => right; left; rw [hW', hP', hW0, hPf]; decide
                | take1_1 _ hb _ => simp [game053033, OctalRules.bit1] at hb
                | take1_2 _ _ _ _ _ _ hab => omega
                | take2_1 _ _ hh => omega
                | take2_2 _ _ _ hb _ _ _ => simp [game053033, OctalRules.bit2] at hb
              · cases hmv with
                | take1_1 _ hb _ => simp [game053033, OctalRules.bit1] at hb
                | take1_2 _ _ _ _ _ _ hab => omega
                | take2_0 _ => exact False.elim (h1 rfl)
                | take2_1 _ _ hh => omega
                | take2_2 _ _ _ hb _ _ _ => simp [game053033, OctalRules.bit2] at hb
              · have h3mem : 3 ∈ pre ++ 3 :: post := List.mem_append_right pre (List.Mem.head post)
                have : N3 (pre ++ 3 :: post) ≥ 1 := by simp [N3_append, N3]; omega
                omega
    · -- H6 M = true
      unfold predL53 at hnotL; rw [hH] at hnotL; simp at hnotL
      by_cases hh6 : h ≥ 6
      · have hdwm1 : W53 nh - w53 h ≤ -1 := hge4 (by omega)
        have hW'm1 : W53 (pre ++ nh ++ post) ≤ -1 := by omega
        unfold predR53; rw [hW']; cases H6 (pre ++ nh ++ post) <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
      · -- h < 6, so H6 M' = true still!
        have hH' : H6 (pre ++ nh ++ post) = true := by
          simp [H6_append, H6] at hH ⊢
          rcases hH with hpre | (hge | hpost)
          · exact Or.inl hpre
          · omega
          · exact Or.inr (Or.inr hpost)
        unfold predR53; rw [hH']; simp only [ite_true]
        by_cases hWm1 : W53 (pre ++ h :: post) ≤ -1
        · left; omega
        · have hW0 : W53 (pre ++ h :: post) = 0 := by omega
          have hPf : P53 (pre ++ h :: post) = false := hnotL.2 hW0
          by_cases h1 : W53 nh - w53 h = 1
          · rcases hdw1 h1 with ⟨rfl, rfl⟩
            right; rw [hW', hP', hW0, hPf]; decide
          · left; omega

-- Obligation 2: Right soundness for 0.53:0.33
theorem right_sound_53 {M M' : List Nat} (_hp : AllPos M)
    (hnotR : ¬ predR53 (W53 M) (P53 M) (N3 M) (H6 M))
    (hm : MoveR game053033 M M') :
    predL53 (W53 M') (P53 M') (N3 M') (H6 M') := by
  cases hm with
  | mk pre post h nh hmv =>
    have ⟨hdw, hdp, hlt6, hn3m1, hn30⟩ := right_move_bounds_53 hmv
    have ⟨hW', hP', hN'⟩ := move_WPN53 pre post nh h
    cases hH : H6 (pre ++ h :: post)
    · -- H6 M = false -> H6 M' = false
      have hhlt6 : h < 6 := lt_6_of_H6_false hH (List.mem_append_right pre (List.Mem.head post))
      have hHpre : H6 pre = false := by simp [H6_append, H6] at hH; exact hH.1
      have hHpost : H6 post = false := by simp [H6_append, H6] at hH; exact hH.2.2
      have hH' : H6 (pre ++ nh ++ post) = false := by simp [H6_append, hHpre, hHpost, hlt6 hhlt6]
      unfold predR53 at hnotR; rw [hH] at hnotR; simp at hnotR
      unfold predL53; rw [hH']; simp only [Bool.false_eq_true, ite_false]
      by_cases hW2 : W53 (pre ++ h :: post) ≥ 2
      · left; omega
      · by_cases hW1 : W53 (pre ++ h :: post) = 1
        · by_cases hdw0 : W53 nh - w53 h ≥ 0
          · left; omega
          · have hdwm1 : W53 nh - w53 h = -1 := by omega
            right; left
            refine ⟨by omega, ?_⟩
            by_cases hPt : P53 (pre ++ h :: post) = true
            · left
              have hpEq := hdp hdwm1
              rw [hP', hpEq, hPt]; cases p53 h <;> decide
            · right
              have hPf : P53 (pre ++ h :: post) = false := Bool.eq_false_iff.mpr hPt
              have hN2 : N3 (pre ++ h :: post) ≥ 2 := hnotR.2.2 hW1 hPf
              have := hn3m1 hhlt6 hdwm1
              omega
        · -- W = 0, P = false
          have hW0 : W53 (pre ++ h :: post) = 0 := by omega
          have hPf : P53 (pre ++ h :: post) = false := hnotR.2.1 hW0
          by_cases hdw1 : W53 nh - w53 h ≥ 1
          · left; omega
          · by_cases hdwm1 : W53 nh - w53 h = -1
            · right; right
              have hpEq := hdp hdwm1
              refine ⟨by omega, ?_⟩
              rw [hP', hpEq, hPf]; cases p53 h <;> decide
            · have hdw0 : W53 nh - w53 h = 0 := by omega
              right; left
              refine ⟨by omega, ?_⟩
              by_cases hP't : P53 (pre ++ nh ++ post) = true
              · exact Or.inl hP't
              · right
                have hP'f : P53 (pre ++ nh ++ post) = false := Bool.eq_false_iff.mpr hP't
                have hpEq : P53 nh = p53 h := by
                  rw [hP', hPf] at hP'f
                  cases h1 : p53 h <;> cases h2 : P53 nh <;> rw [h1, h2] at hP'f <;> simp at hP'f ⊢
                have hNnh := hn30 hhlt6 hdw0 hpEq
                have : N3 (pre ++ nh ++ post) = N3 pre + N3 nh + N3 post := by simp [N3_append, Nat.add_assoc]
                omega
    · -- H6 M = true
      unfold predR53 at hnotR; rw [hH] at hnotR; simp at hnotR
      by_cases hW2 : W53 (pre ++ h :: post) ≥ 2
      · have hW'1 : W53 (pre ++ nh ++ post) ≥ 1 := by omega
        unfold predL53; rw [hW']; cases H6 (pre ++ nh ++ post) <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
      · have hW1 : W53 (pre ++ h :: post) = 1 := by omega
        have hPt : P53 (pre ++ h :: post) = true := hnotR.2 hW1
        by_cases hdw0 : W53 nh - w53 h ≥ 0
        · have hW'1 : W53 (pre ++ nh ++ post) ≥ 1 := by omega
          unfold predL53; rw [hW']; cases H6 (pre ++ nh ++ post) <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
        · have hdwm1 : W53 nh - w53 h = -1 := by omega
          have hpEq := hdp hdwm1
          have hP't : P53 (pre ++ nh ++ post) = true := by
            rw [hP', hpEq, hPt]; cases p53 h <;> decide
          have hW'0 : W53 (pre ++ nh ++ post) = 0 := by omega
          unfold predL53; rw [hW'0, hP't]; cases H6 (pre ++ nh ++ post) <;> simp

-- Helper for Left completeness: any h >= 5 has a Left move with Delta W = -1, Delta P = true
theorem left_witness_dw_m1_dp_t_53 {h : Nat} (hh : h ≥ 5) :
    ∃ nh, OctalMove game053033.left h nh ∧ W53 nh - w53 h = -1 ∧ P53 nh = true := by
  by_cases h7 : h ≥ 7
  · refine ⟨[1, h - 2], OctalMove.take1_2 h 1 (h - 2) rfl (by omega) (by omega) (by omega), ?_, ?_⟩
    · have h1 : w53 h = (((h - 3) / 2 : Nat) : Int) := w53_ge_7 h7
      by_cases h9 : h ≥ 9
      · have h2 : w53 (h - 2) = (((h - 2 - 3) / 2 : Nat) : Int) := w53_ge_7 (by omega)
        simp only [W53]; rw [h1, h2]; simp [w53]; omega
      · have : h = 7 ∨ h = 8 := by omega
        rcases this with rfl | rfl <;> decide
    · simp [P53, p53]; omega
  · have : h = 5 ∨ h = 6 := by omega
    rcases this with rfl | rfl
    · exact ⟨[1, 3], OctalMove.take1_2 5 1 3 rfl (by omega) (by omega) (by omega), by decide, by decide⟩
    · exact ⟨[1, 4], OctalMove.take1_2 6 1 4 rfl (by omega) (by omega) (by omega), by decide, by decide⟩

-- Obligation 3: Left completeness for 0.53:0.33
theorem left_complete_53 {M : List Nat} (_hp : AllPos M)
    (hL : predL53 (W53 M) (P53 M) (N3 M) (H6 M)) :
    ∃ M', MoveL game053033 M M' ∧ ¬ predR53 (W53 M') (P53 M') (N3 M') (H6 M') := by
  by_cases hW3 : W53 M ≥ 3
  · rcases exists_ge_5_of_W53_gt_0 (M := M) (by omega) with ⟨h, hmem, hh5⟩
    rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
    refine ⟨pre ++ [h - 2] ++ post, Move.mk pre post h [h - 2] (OctalMove.take2_1 h rfl (by omega)), ?_⟩
    have ⟨hW', _, _⟩ := move_WPN53 pre post [h - 2] h
    have hdw : W53 [h - 2] - w53 h = -1 := by
      by_cases h9 : h ≥ 9
      · have h1 := w53_ge_7 (by omega : h ≥ 7)
        have h2 := w53_ge_7 (by omega : h - 2 ≥ 7)
        simp only [W53, h1, h2]; omega
      · have : h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
    unfold predR53; rw [hW']; cases H6 (pre ++ [h - 2] ++ post) <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  · by_cases hW2 : W53 M = 2
    · by_cases h1 : 1 ∈ M
      · rcases exists_split_of_mem h1 with ⟨pre, post, rfl⟩
        refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] (OctalMove.take1_0 rfl), ?_⟩
        have ⟨hW', _, _⟩ := move_WPN53 pre post [] 1
        have hdw : W53 [] - w53 1 = 0 := rfl
        unfold predR53; rw [hW']; cases H6 (pre ++ [] ++ post) <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
      · by_cases h2 : 2 ∈ M
        · rcases exists_split_of_mem h2 with ⟨pre, post, rfl⟩
          refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] (OctalMove.take2_0 rfl), ?_⟩
          have ⟨hW', _, _⟩ := move_WPN53 pre post [] 2
          have hdw : W53 [] - w53 2 = 1 := rfl
          unfold predR53; rw [hW']; cases H6 (pre ++ [] ++ post) <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
        · by_cases h3 : 3 ∈ M
          · rcases exists_split_of_mem h3 with ⟨pre, post, rfl⟩
            refine ⟨pre ++ [1, 1] ++ post, Move.mk pre post 3 [1, 1] (OctalMove.take1_2 3 1 1 rfl (by omega) (by omega) (by omega)), ?_⟩
            have ⟨hW', _, _⟩ := move_WPN53 pre post [1, 1] 3
            have hdw : W53 [1, 1] - w53 3 = 0 := rfl
            unfold predR53; rw [hW']; cases H6 (pre ++ [1, 1] ++ post) <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
          · -- No 1 in M, so P53 M = false!
            have hPf : P53 M = false := by
              cases hpp : P53 M
              · rfl
              · exact False.elim (h1 (mem_1_of_P53_true hpp))
            rcases exists_ge_5_of_W53_gt_0 (M := M) (by omega) with ⟨h, hmem, hh5⟩
            rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
            rcases left_witness_dw_m1_dp_t_53 hh5 with ⟨nh, hmv, hdw, hpnh⟩
            refine ⟨pre ++ nh ++ post, Move.mk pre post h nh hmv, ?_⟩
            have ⟨hW', hP', _⟩ := move_WPN53 pre post nh h
            have hph : p53 h = false := by unfold p53; exact decide_eq_false (by omega)
            have hP't : P53 (pre ++ nh ++ post) = true := by rw [hP', hPf, hph, hpnh]; decide
            have hW'1 : W53 (pre ++ nh ++ post) = 1 := by omega
            unfold predR53; rw [hW'1, hP't]; cases H6 (pre ++ nh ++ post) <;> simp
    · by_cases hW1 : W53 M = 1
      · by_cases h2 : 2 ∈ M
        · rcases exists_split_of_mem h2 with ⟨pre, post, rfl⟩
          refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] (OctalMove.take2_0 rfl), ?_⟩
          have ⟨hW', _, _⟩ := move_WPN53 pre post [] 2
          have hdw : W53 [] - w53 2 = 1 := rfl
          unfold predR53; rw [hW']; cases H6 (pre ++ [] ++ post) <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
        · -- No 2 in M, W = 1 -> unique heap h in {5, 6}, all other heaps in {1, 3, 4} (so H6 (pre ++ post) = false!)
          rcases exists_ge_5_of_W53_gt_0 (M := M) (by omega) with ⟨h, hmem, hh5⟩
          rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
          have hn2_pre : 2 ∉ pre := fun hm => h2 (List.mem_append_left (h :: post) hm)
          have hn2_post : 2 ∉ post := fun hm => h2 (List.mem_append_right pre (List.Mem.tail h hm))
          have hWpre : W53 pre ≥ 0 := W53_ge_0_of_not_mem_2 hn2_pre
          have hWpost : W53 post ≥ 0 := W53_ge_0_of_not_mem_2 hn2_post
          have hwh : w53 h ≥ 1 := w53_ge_1_of_ge_5 hh5
          simp [W53_append, W53] at hW1
          have hwh1 : w53 h = 1 := by omega
          have hWpre0 : W53 pre = 0 := by omega
          have hWpost0 : W53 post = 0 := by omega
          have hh56 : h = 5 ∨ h = 6 := by
            by_cases h7 : h ≥ 7
            · have := w53_ge_2_of_ge_7 h7; omega
            · omega
          have hH_zero : ∀ xs : List Nat, (2 ∉ xs) → W53 xs = 0 → H6 xs = false := by
            intro xs hn2 hW0
            cases h6 : H6 xs
            · rfl
            · rcases exists_ge_6_of_H6_true h6 with ⟨x, hxmem, hx6⟩
              rcases exists_split_of_mem hxmem with ⟨p1, p2, rfl⟩
              have hp1 := W53_ge_0_of_not_mem_2 (fun hm => hn2 (List.mem_append_left (x :: p2) hm))
              have hp2 := W53_ge_0_of_not_mem_2 (fun hm => hn2 (List.mem_append_right p1 (List.Mem.tail x hm)))
              have hwx := w53_ge_1_of_ge_5 (by omega : x ≥ 5)
              simp [W53_append, W53] at hW0; omega
          have hHpre : H6 pre = false := hH_zero pre hn2_pre hWpre0
          have hHpost : H6 post = false := hH_zero post hn2_post hWpost0
          rcases hh56 with rfl | rfl
          · by_cases hPt : P53 (pre ++ 5 :: post) = true
            · refine ⟨pre ++ [1, 3] ++ post, Move.mk pre post 5 [1, 3] (OctalMove.take1_2 5 1 3 rfl (by omega) (by omega) (by omega)), ?_⟩
              have ⟨hW', hP', _⟩ := move_WPN53 pre post [1, 3] 5
              have hH' : H6 (pre ++ [1, 3] ++ post) = false := by simp [H6_append, H6, hHpre, hHpost]
              have hW'0 : W53 (pre ++ [1, 3] ++ post) = 0 := by rw [hW']; simp [W53_append, W53, w53, hWpre0, hWpost0]
              have hP'f : P53 (pre ++ [1, 3] ++ post) = false := by rw [hP', hPt]; decide
              unfold predR53; rw [hH', hW'0, hP'f]; simp
            · have hPf : P53 (pre ++ 5 :: post) = false := Bool.eq_false_iff.mpr hPt
              refine ⟨pre ++ [3] ++ post, Move.mk pre post 5 [3] (OctalMove.take2_1 5 rfl (by omega)), ?_⟩
              have ⟨hW', hP', _⟩ := move_WPN53 pre post [3] 5
              have hH' : H6 (pre ++ [3] ++ post) = false := by simp [H6_append, H6, hHpre, hHpost]
              have hW'0 : W53 (pre ++ [3] ++ post) = 0 := by rw [hW']; simp [W53_append, W53, w53, hWpre0, hWpost0]
              have hP'f : P53 (pre ++ [3] ++ post) = false := by rw [hP', hPf]; decide
              unfold predR53; rw [hH', hW'0, hP'f]; simp
          · by_cases hPt : P53 (pre ++ 6 :: post) = true
            · refine ⟨pre ++ [1, 4] ++ post, Move.mk pre post 6 [1, 4] (OctalMove.take1_2 6 1 4 rfl (by omega) (by omega) (by omega)), ?_⟩
              have ⟨hW', hP', _⟩ := move_WPN53 pre post [1, 4] 6
              have hH' : H6 (pre ++ [1, 4] ++ post) = false := by simp [H6_append, H6, hHpre, hHpost]
              have hW'0 : W53 (pre ++ [1, 4] ++ post) = 0 := by rw [hW']; simp [W53_append, W53, w53, hWpre0, hWpost0]
              have hP'f : P53 (pre ++ [1, 4] ++ post) = false := by rw [hP', hPt]; decide
              unfold predR53; rw [hH', hW'0, hP'f]; simp
            · have hPf : P53 (pre ++ 6 :: post) = false := Bool.eq_false_iff.mpr hPt
              refine ⟨pre ++ [4] ++ post, Move.mk pre post 6 [4] (OctalMove.take2_1 6 rfl (by omega)), ?_⟩
              have ⟨hW', hP', _⟩ := move_WPN53 pre post [4] 6
              have hH' : H6 (pre ++ [4] ++ post) = false := by simp [H6_append, H6, hHpre, hHpost]
              have hW'0 : W53 (pre ++ [4] ++ post) = 0 := by rw [hW']; simp [W53_append, W53, w53, hWpre0, hWpost0]
              have hP'f : P53 (pre ++ [4] ++ post) = false := by rw [hP', hPf]; decide
              unfold predR53; rw [hH', hW'0, hP'f]; simp
      · -- W <= 0
        by_cases hW0 : W53 M = 0
        · by_cases hPt : P53 M = true
          · by_cases h2 : 2 ∈ M
            · rcases exists_split_of_mem h2 with ⟨pre, post, rfl⟩
              refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] (OctalMove.take2_0 rfl), ?_⟩
              have ⟨hW', hP', _⟩ := move_WPN53 pre post [] 2
              have hW'1 : W53 (pre ++ [] ++ post) = 1 := by rw [hW', hW0]; decide
              have hP't : P53 (pre ++ [] ++ post) = true := by rw [hP', hPt]; decide
              unfold predR53; rw [hW'1, hP't]; cases H6 (pre ++ [] ++ post) <;> simp
            · -- No 2 in M and W = 0 -> H6 M = false! Move 1 -> []
              have hH : H6 M = false := by
                cases h6 : H6 M
                · rfl
                · rcases exists_ge_6_of_H6_true h6 with ⟨x, hxmem, hx6⟩
                  rcases exists_split_of_mem hxmem with ⟨p1, p2, rfl⟩
                  have hp1 := W53_ge_0_of_not_mem_2 (fun hm => h2 (List.mem_append_left (x :: p2) hm))
                  have hp2 := W53_ge_0_of_not_mem_2 (fun hm => h2 (List.mem_append_right p1 (List.Mem.tail x hm)))
                  have hwx := w53_ge_1_of_ge_5 (by omega : x ≥ 5)
                  simp [W53_append, W53] at hW0; omega
              have h1 : 1 ∈ M := mem_1_of_P53_true hPt
              rcases exists_split_of_mem h1 with ⟨pre, post, rfl⟩
              have hHpre : H6 pre = false := by simp [H6_append, H6] at hH; exact hH.1
              have hHpost : H6 post = false := by simp [H6_append, H6] at hH; exact hH.2
              refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] (OctalMove.take1_0 rfl), ?_⟩
              have ⟨hW', hP', _⟩ := move_WPN53 pre post [] 1
              have hH' : H6 (pre ++ [] ++ post) = false := by simp [H6_append, hHpre, hHpost]
              have hW'0 : W53 (pre ++ [] ++ post) = 0 := by rw [hW', hW0]; decide
              have hP'f : P53 (pre ++ [] ++ post) = false := by rw [hP', hPt]; decide
              unfold predR53; rw [hH', hW'0, hP'f]; simp
          · -- W = 0, P = false -> must have H6 = false and N3 >= 1
            have hPf : P53 M = false := Bool.eq_false_iff.mpr hPt
            cases hH : H6 M
            · unfold predL53 at hL; rw [hH, hW0, hPf] at hL; simp at hL
              have h3 : 3 ∈ M := mem_3_of_N3_pos hL
              rcases exists_split_of_mem h3 with ⟨pre, post, rfl⟩
              have hHpre : H6 pre = false := by simp [H6_append, H6] at hH; exact hH.1
              have hHpost : H6 post = false := by simp [H6_append, H6] at hH; exact hH.2
              refine ⟨pre ++ [1, 1] ++ post, Move.mk pre post 3 [1, 1] (OctalMove.take1_2 3 1 1 rfl (by omega) (by omega) (by omega)), ?_⟩
              have ⟨hW', hP', _⟩ := move_WPN53 pre post [1, 1] 3
              have hH' : H6 (pre ++ [1, 1] ++ post) = false := by simp [H6_append, H6, hHpre, hHpost]
              have hW'0 : W53 (pre ++ [1, 1] ++ post) = 0 := by rw [hW', hW0]; decide
              have hP'f : P53 (pre ++ [1, 1] ++ post) = false := by rw [hP', hPf]; decide
              unfold predR53; rw [hH', hW'0, hP'f]; simp
            · unfold predL53 at hL; rw [hH, hW0, hPf] at hL; simp at hL
        · -- W <= -1 -> must have H6 = false, W = -1, P = false
          cases hH : H6 M
          · unfold predL53 at hL; rw [hH] at hL; simp at hL
            have hWm1 : W53 M = -1 := by rcases hL with h1 | ⟨h2, _⟩ | ⟨h3, _⟩ <;> omega
            have hPf : P53 M = false := by rcases hL with h1 | ⟨h2, _⟩ | ⟨_, h3⟩; omega; omega; exact h3
            have h2 : 2 ∈ M := mem_2_of_W53_lt_0 (by omega)
            rcases exists_split_of_mem h2 with ⟨pre, post, rfl⟩
            have hHpre : H6 pre = false := by simp [H6_append, H6] at hH; exact hH.1
            have hHpost : H6 post = false := by simp [H6_append, H6] at hH; exact hH.2
            refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] (OctalMove.take2_0 rfl), ?_⟩
            have ⟨hW', hP', _⟩ := move_WPN53 pre post [] 2
            have hH' : H6 (pre ++ [] ++ post) = false := by simp [H6_append, hHpre, hHpost]
            have hW'0 : W53 (pre ++ [] ++ post) = 0 := by rw [hW', hWm1]; decide
            have hP'f : P53 (pre ++ [] ++ post) = false := by rw [hP', hPf]; decide
            unfold predR53; rw [hH', hW'0, hP'f]; simp
          · unfold predL53 at hL; rw [hH] at hL; simp at hL; omega

-- Helper for Right completeness: any h in {3, 4, 5} has a Right move with Delta W = -1, Delta P = false, H6 = false
theorem right_witness_345_53 {h : Nat} (hh : h = 3 ∨ h = 4 ∨ h = 5) :
    ∃ nh, OctalMove game053033.right h nh ∧ W53 nh - w53 h = -1 ∧ P53 nh = p53 h ∧ H6 nh = false := by
  rcases hh with rfl | rfl | rfl
  · exact ⟨[2], OctalMove.take1_1 3 rfl (by omega), by decide, by decide, by decide⟩
  · exact ⟨[2], OctalMove.take2_1 4 rfl (by omega), by decide, by decide, by decide⟩
  · exact ⟨[4], OctalMove.take1_1 5 rfl (by omega), by decide, by decide, by decide⟩

-- Helper for Right completeness: any h >= 7 has a Right move with Delta W = -1, Delta P = false, H6 = true
theorem right_witness_ge7_53 {h : Nat} (hh : h ≥ 7) :
    ∃ nh, OctalMove game053033.right h nh ∧ W53 nh - w53 h = -1 ∧ P53 nh = false ∧ H6 nh = true := by
  by_cases h8 : h = 7
  · subst h8; exact ⟨[6], OctalMove.take1_1 7 rfl (by omega), by decide, by decide, by decide⟩
  · refine ⟨[h - 2], OctalMove.take2_1 h rfl (by omega), ?_, ?_, ?_⟩
    · by_cases h9 : h ≥ 9
      · have h1 := w53_ge_7 hh
        have h2 := w53_ge_7 (by omega : h - 2 ≥ 7)
        simp only [W53, h1, h2]; omega
      · have : h = 8 := by omega
        subst this; decide
    · simp [P53, p53]; omega
    · simp [H6]; omega

-- Obligation 4: Right completeness for 0.53:0.33
theorem right_complete_53 {M : List Nat} (_hp : AllPos M)
    (hR : predR53 (W53 M) (P53 M) (N3 M) (H6 M)) :
    ∃ M', MoveR game053033 M M' ∧ ¬ predL53 (W53 M') (P53 M') (N3 M') (H6 M') := by
  by_cases hWm3 : W53 M ≤ -3
  · have h2 : 2 ∈ M := mem_2_of_W53_lt_0 (by omega)
    rcases exists_split_of_mem h2 with ⟨pre, post, rfl⟩
    refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] (OctalMove.take2_0 rfl), ?_⟩
    have ⟨hW', _, _⟩ := move_WPN53 pre post [] 2
    have hdw : W53 [] - w53 2 = 1 := rfl
    unfold predL53; rw [hW']; cases H6 (pre ++ [] ++ post) <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  · by_cases hWm2 : W53 M = -2
    · have h2 : 2 ∈ M := mem_2_of_W53_lt_0 (by omega)
      rcases exists_split_of_mem h2 with ⟨pre, post, rfl⟩
      cases hH : H6 (pre ++ 2 :: post)
      · have hHpre : H6 pre = false := by simp [H6_append, H6] at hH; exact hH.1
        have hHpost : H6 post = false := by simp [H6_append, H6] at hH; exact hH.2
        by_cases hPt : P53 (pre ++ 2 :: post) = true
        · refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] (OctalMove.take2_0 rfl), ?_⟩
          have ⟨hW', hP', _⟩ := move_WPN53 pre post [] 2
          have hH' : H6 (pre ++ [] ++ post) = false := by simp [H6_append, hHpre, hHpost]
          have hW'm1 : W53 (pre ++ [] ++ post) = -1 := by rw [hW', hWm2]; decide
          have hP't : P53 (pre ++ [] ++ post) = true := by rw [hP', hPt]; decide
          unfold predL53; rw [hH', hW'm1, hP't]; simp
        · have hPf : P53 (pre ++ 2 :: post) = false := Bool.eq_false_iff.mpr hPt
          refine ⟨pre ++ [1] ++ post, Move.mk pre post 2 [1] (OctalMove.take1_1 2 rfl (by omega)), ?_⟩
          have ⟨hW', hP', _⟩ := move_WPN53 pre post [1] 2
          have hH' : H6 (pre ++ [1] ++ post) = false := by simp [H6_append, H6, hHpre, hHpost]
          have hW'm1 : W53 (pre ++ [1] ++ post) = -1 := by rw [hW', hWm2]; decide
          have hP't : P53 (pre ++ [1] ++ post) = true := by rw [hP', hPf]; decide
          unfold predL53; rw [hH', hW'm1, hP't]; simp
      · refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] (OctalMove.take2_0 rfl), ?_⟩
        have ⟨hW', _, _⟩ := move_WPN53 pre post [] 2
        have hH' : H6 (pre ++ [] ++ post) = true := by simp [H6_append, H6] at hH ⊢; exact hH
        have hW'm1 : W53 (pre ++ [] ++ post) = -1 := by rw [hW', hWm2]; decide
        unfold predL53; rw [hH', hW'm1]; simp
    · by_cases hWm1 : W53 M = -1
      · cases hH : H6 M
        · by_cases hex : ∃ h ∈ M, h = 3 ∨ h = 4 ∨ h = 5
          · rcases hex with ⟨h, hmem, h345⟩
            rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
            rcases right_witness_345_53 h345 with ⟨nh, hmv, hdw, _, _⟩
            refine ⟨pre ++ nh ++ post, Move.mk pre post h nh hmv, ?_⟩
            have ⟨hW', _, _⟩ := move_WPN53 pre post nh h
            have hW'm2 : W53 (pre ++ nh ++ post) = -2 := by omega
            unfold predL53; rw [hW'm2]; cases H6 (pre ++ nh ++ post) <;> simp
          · have hn3 : N3 M = 0 := N3_eq_0_of_not_mem_3 (fun h3 => hex ⟨3, h3, Or.inl rfl⟩)
            have h2 : 2 ∈ M := mem_2_of_W53_lt_0 (by omega)
            rcases exists_split_of_mem h2 with ⟨pre, post, rfl⟩
            have hHpre : H6 pre = false := by simp [H6_append, H6] at hH; exact hH.1
            have hHpost : H6 post = false := by simp [H6_append, H6] at hH; exact hH.2
            by_cases hPt : P53 (pre ++ 2 :: post) = true
            · refine ⟨pre ++ [1] ++ post, Move.mk pre post 2 [1] (OctalMove.take1_1 2 rfl (by omega)), ?_⟩
              have ⟨hW', hP', hN'⟩ := move_WPN53 pre post [1] 2
              have hH' : H6 (pre ++ [1] ++ post) = false := by simp [H6_append, H6, hHpre, hHpost]
              have hW'0 : W53 (pre ++ [1] ++ post) = 0 := by rw [hW', hWm1]; decide
              have hP'f : P53 (pre ++ [1] ++ post) = false := by rw [hP', hPt]; decide
              have hN'0 : N3 (pre ++ [1] ++ post) = 0 := by simp only [N3, Nat.reduceEqDiff, ite_false] at hN'; omega
              unfold predL53; rw [hH', hW'0, hP'f, hN'0]; simp
            · have hPf : P53 (pre ++ 2 :: post) = false := Bool.eq_false_iff.mpr hPt
              refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] (OctalMove.take2_0 rfl), ?_⟩
              have ⟨hW', hP', hN'⟩ := move_WPN53 pre post [] 2
              have hH' : H6 (pre ++ [] ++ post) = false := by simp [H6_append, hHpre, hHpost]
              have hW'0 : W53 (pre ++ [] ++ post) = 0 := by rw [hW', hWm1]; decide
              have hP'f : P53 (pre ++ [] ++ post) = false := by rw [hP', hPf]; decide
              have hN'0 : N3 (pre ++ [] ++ post) = 0 := by simp only [N3, Nat.reduceEqDiff, ite_false] at hN'; omega
              unfold predL53; rw [hH', hW'0, hP'f, hN'0]; simp
        · rcases exists_ge_6_of_H6_true hH with ⟨h, hmem, hh6⟩
          rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
          refine ⟨pre ++ [h - 2] ++ post, Move.mk pre post h [h - 2] (OctalMove.take2_1 h rfl (by omega)), ?_⟩
          have ⟨hW', _, _⟩ := move_WPN53 pre post [h - 2] h
          have hdw : W53 [h - 2] - w53 h = -1 := by
            by_cases h9 : h ≥ 9
            · have h1 := w53_ge_7 (by omega : h ≥ 7)
              have h2 := w53_ge_7 (by omega : h - 2 ≥ 7)
              simp only [W53, h1, h2]; omega
            · have : h = 6 ∨ h = 7 ∨ h = 8 := by omega
              rcases this with rfl | rfl | rfl <;> decide
          have hW'm2 : W53 (pre ++ [h - 2] ++ post) = -2 := by omega
          unfold predL53; rw [hW'm2]; cases H6 (pre ++ [h - 2] ++ post) <;> simp
      · by_cases hW0 : W53 M = 0
        · cases hH : H6 M
          · -- W = 0, H6 = false -> P = true by predR53
            unfold predR53 at hR; rw [hH, hW0] at hR; simp at hR
            by_cases hex : ∃ h ∈ M, h = 3 ∨ h = 4 ∨ h = 5
            · rcases hex with ⟨h, hmem, h345⟩
              rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
              rcases right_witness_345_53 h345 with ⟨nh, hmv, hdw, hdp, hHnh⟩
              refine ⟨pre ++ nh ++ post, Move.mk pre post h nh hmv, ?_⟩
              have ⟨hW', hP', _⟩ := move_WPN53 pre post nh h
              have hHpre : H6 pre = false := by simp [H6_append, H6] at hH; exact hH.1
              have hHpost : H6 post = false := by simp [H6_append, H6] at hH; exact hH.2.2
              have hH' : H6 (pre ++ nh ++ post) = false := by simp [H6_append, hHpre, hHpost, hHnh]
              have hW'm1 : W53 (pre ++ nh ++ post) = -1 := by omega
              have hP't : P53 (pre ++ nh ++ post) = true := by rw [hP', hdp, hR]; cases p53 h <;> decide
              unfold predL53; rw [hH', hW'm1, hP't]; simp
            · have hn3 : N3 M = 0 := N3_eq_0_of_not_mem_3 (fun h3 => hex ⟨3, h3, Or.inl rfl⟩)
              have h1 : 1 ∈ M := mem_1_of_P53_true hR
              rcases exists_split_of_mem h1 with ⟨pre, post, rfl⟩
              have hHpre : H6 pre = false := by simp [H6_append, H6] at hH; exact hH.1
              have hHpost : H6 post = false := by simp [H6_append, H6] at hH; exact hH.2
              refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] (OctalMove.take1_0 rfl), ?_⟩
              have ⟨hW', hP', hN'⟩ := move_WPN53 pre post [] 1
              have hH' : H6 (pre ++ [] ++ post) = false := by simp [H6_append, hHpre, hHpost]
              have hW'0 : W53 (pre ++ [] ++ post) = 0 := by rw [hW', hW0]; decide
              have hP'f : P53 (pre ++ [] ++ post) = false := by rw [hP', hR]; decide
              have hN'0 : N3 (pre ++ [] ++ post) = 0 := by simp only [N3, Nat.reduceEqDiff, ite_false] at hN'; omega
              unfold predL53; rw [hH', hW'0, hP'f, hN'0]; simp
          · -- W = 0, H6 = true
            by_cases hPt : P53 M = true
            · have h1 : 1 ∈ M := mem_1_of_P53_true hPt
              rcases exists_split_of_mem h1 with ⟨pre, post, rfl⟩
              refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] (OctalMove.take1_0 rfl), ?_⟩
              have ⟨hW', hP', _⟩ := move_WPN53 pre post [] 1
              have hH' : H6 (pre ++ [] ++ post) = true := by simp [H6_append, H6] at hH ⊢; exact hH
              have hW'0 : W53 (pre ++ [] ++ post) = 0 := by rw [hW', hW0]; decide
              have hP'f : P53 (pre ++ [] ++ post) = false := by rw [hP', hPt]; decide
              unfold predL53; rw [hH', hW'0, hP'f]; simp
            · have hPf : P53 M = false := Bool.eq_false_iff.mpr hPt
              by_cases hex7 : ∃ h ∈ M, h ≥ 7
              · rcases hex7 with ⟨h, hmem, hh7⟩
                rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
                rcases right_witness_ge7_53 hh7 with ⟨nh, hmv, hdw, _, hHnh⟩
                refine ⟨pre ++ nh ++ post, Move.mk pre post h nh hmv, ?_⟩
                have ⟨hW', _, _⟩ := move_WPN53 pre post nh h
                have hH' : H6 (pre ++ nh ++ post) = true := by simp [H6_append, hHnh]
                have hW'm1 : W53 (pre ++ nh ++ post) = -1 := by omega
                unfold predL53; rw [hH', hW'm1]; simp
              · rcases exists_ge_6_of_H6_true hH with ⟨h, hmem, hh6⟩
                have hh6eq : h = 6 := by
                  by_cases h7 : h ≥ 7
                  · exact False.elim (hex7 ⟨h, hmem, h7⟩)
                  · omega
                subst hh6eq
                rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
                by_cases hHrest : H6 (pre ++ post) = true
                · refine ⟨pre ++ [4] ++ post, Move.mk pre post 6 [4] (OctalMove.take2_1 6 rfl (by omega)), ?_⟩
                  have ⟨hW', _, _⟩ := move_WPN53 pre post [4] 6
                  have hH' : H6 (pre ++ [4] ++ post) = true := by
                    simp [H6_append, H6] at hHrest ⊢; rcases hHrest with a | b; exact Or.inl a; exact Or.inr b
                  have hW'm1 : W53 (pre ++ [4] ++ post) = -1 := by rw [hW', hW0]; decide
                  unfold predL53; rw [hH', hW'm1]; simp
                · have hHrestf : H6 (pre ++ post) = false := Bool.eq_false_iff.mpr hHrest
                  by_cases hex345 : ∃ x ∈ pre ++ 6 :: post, x = 3 ∨ x = 4 ∨ x = 5
                  · rcases hex345 with ⟨x, hxmem, hx345⟩
                    rcases exists_split_of_mem hxmem with ⟨pre2, post2, heq⟩
                    rw [heq] at hW0 hH ⊢
                    rcases right_witness_345_53 hx345 with ⟨nh, hmv, hdw, _, _⟩
                    refine ⟨pre2 ++ nh ++ post2, Move.mk pre2 post2 x nh hmv, ?_⟩
                    have ⟨hW', _, _⟩ := move_WPN53 pre2 post2 nh x
                    have hH' : H6 (pre2 ++ nh ++ post2) = true := by
                      have hxlt6 : x < 6 := by rcases hx345 with rfl | rfl | rfl <;> omega
                      simp [H6_append, H6] at hH ⊢
                      rcases hH with a | (b | c)
                      · exact Or.inl a
                      · omega
                      · exact Or.inr (Or.inr c)
                    have hW'm1 : W53 (pre2 ++ nh ++ post2) = -1 := by omega
                    unfold predL53; rw [hH', hW'm1]; simp
                  · -- Unique 6, no 3/4/5 -> N3 = 0! Move 6 -> [5] gives W'=0, P'=F, N3'=0, H6'=F!
                    have hn3 : N3 (pre ++ 6 :: post) = 0 := N3_eq_0_of_not_mem_3 (fun h3 => hex345 ⟨3, h3, Or.inl rfl⟩)
                    refine ⟨pre ++ [5] ++ post, Move.mk pre post 6 [5] (OctalMove.take1_1 6 rfl (by omega)), ?_⟩
                    have ⟨hW', hP', hN'⟩ := move_WPN53 pre post [5] 6
                    have hHpre : H6 pre = false := by simp [H6_append] at hHrestf; exact hHrestf.1
                    have hHpost : H6 post = false := by simp [H6_append] at hHrestf; exact hHrestf.2
                    have hH' : H6 (pre ++ [5] ++ post) = false := by simp [H6_append, H6, hHpre, hHpost]
                    have hW'0 : W53 (pre ++ [5] ++ post) = 0 := by rw [hW', hW0]; decide
                    have hP'f : P53 (pre ++ [5] ++ post) = false := by rw [hP', hPf]; decide
                    have hN'0 : N3 (pre ++ [5] ++ post) = 0 := by simp only [N3, Nat.reduceEqDiff, ite_false] at hN'; omega
                    unfold predL53; rw [hH', hW'0, hP'f, hN'0]; simp
        · -- W = 1, P = false
          cases hH : H6 M
          · unfold predR53 at hR; rw [hH] at hR; simp at hR
            have hW1 : W53 M = 1 := by rcases hR with h1 | ⟨h2, _⟩ | ⟨h3, _, _⟩ <;> omega
            have hPf : P53 M = false := by rcases hR with h1 | ⟨h2, _⟩ | ⟨_, h3, _⟩; omega; omega; exact h3
            have hNlt2 : N3 M < 2 := by rcases hR with h1 | ⟨h2, _⟩ | ⟨_, _, h3⟩; omega; omega; exact h3
            by_cases h3 : 3 ∈ M
            · rcases exists_split_of_mem h3 with ⟨pre, post, rfl⟩
              have hHpre : H6 pre = false := by simp [H6_append, H6] at hH; exact hH.1
              have hHpost : H6 post = false := by simp [H6_append, H6] at hH; exact hH.2
              refine ⟨pre ++ [2] ++ post, Move.mk pre post 3 [2] (OctalMove.take1_1 3 rfl (by omega)), ?_⟩
              have ⟨hW', hP', hN'⟩ := move_WPN53 pre post [2] 3
              have hH' : H6 (pre ++ [2] ++ post) = false := by simp [H6_append, H6, hHpre, hHpost]
              have hW'0 : W53 (pre ++ [2] ++ post) = 0 := by rw [hW', hW1]; decide
              have hP'f : P53 (pre ++ [2] ++ post) = false := by rw [hP', hPf]; decide
              have hN'0 : N3 (pre ++ [2] ++ post) = 0 := by simp only [N3, Nat.reduceEqDiff, ite_false, ite_true] at hN'; omega
              unfold predL53; rw [hH', hW'0, hP'f, hN'0]; simp
            · have hn3 : N3 M = 0 := N3_eq_0_of_not_mem_3 h3
              rcases exists_ge_5_of_W53_gt_0 (M := M) (by omega) with ⟨h, hmem, hh5⟩
              have hh5eq : h = 5 := by have := lt_6_of_H6_false hH hmem; omega
              subst hh5eq
              rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
              have hHpre : H6 pre = false := by simp [H6_append, H6] at hH; exact hH.1
              have hHpost : H6 post = false := by simp [H6_append, H6] at hH; exact hH.2
              refine ⟨pre ++ [4] ++ post, Move.mk pre post 5 [4] (OctalMove.take1_1 5 rfl (by omega)), ?_⟩
              have ⟨hW', hP', hN'⟩ := move_WPN53 pre post [4] 5
              have hH' : H6 (pre ++ [4] ++ post) = false := by simp [H6_append, H6, hHpre, hHpost]
              have hW'0 : W53 (pre ++ [4] ++ post) = 0 := by rw [hW', hW1]; decide
              have hP'f : P53 (pre ++ [4] ++ post) = false := by rw [hP', hPf]; decide
              have hN'0 : N3 (pre ++ [4] ++ post) = 0 := by simp only [N3, Nat.reduceEqDiff, ite_false] at hN'; omega
              unfold predL53; rw [hH', hW'0, hP'f, hN'0]; simp
          · -- W = 1, P = false, H6 = true
            unfold predR53 at hR; rw [hH] at hR; simp at hR
            have hW1 : W53 M = 1 := by rcases hR with h1 | ⟨h2, _⟩ <;> omega
            have hPf : P53 M = false := by rcases hR with h1 | ⟨_, h2⟩; omega; exact h2
            by_cases hex7 : ∃ h ∈ M, h ≥ 7
            · rcases hex7 with ⟨h, hmem, hh7⟩
              rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
              rcases right_witness_ge7_53 hh7 with ⟨nh, hmv, hdw, hpnh, hHnh⟩
              refine ⟨pre ++ nh ++ post, Move.mk pre post h nh hmv, ?_⟩
              have ⟨hW', hP', _⟩ := move_WPN53 pre post nh h
              have hph : p53 h = false := by unfold p53; exact decide_eq_false (by omega)
              have hH' : H6 (pre ++ nh ++ post) = true := by simp [H6_append, hHnh]
              have hW'0 : W53 (pre ++ nh ++ post) = 0 := by omega
              have hP'f : P53 (pre ++ nh ++ post) = false := by rw [hP', hPf, hph, hpnh]; decide
              unfold predL53; rw [hH', hW'0, hP'f]; simp
            · rcases exists_ge_6_of_H6_true hH with ⟨h, hmem, hh6⟩
              have hh6eq : h = 6 := by
                by_cases h7 : h ≥ 7
                · exact False.elim (hex7 ⟨h, hmem, h7⟩)
                · omega
              subst hh6eq
              rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
              by_cases hHrest : H6 (pre ++ post) = true
              · refine ⟨pre ++ [4] ++ post, Move.mk pre post 6 [4] (OctalMove.take2_1 6 rfl (by omega)), ?_⟩
                have ⟨hW', hP', _⟩ := move_WPN53 pre post [4] 6
                have hH' : H6 (pre ++ [4] ++ post) = true := by
                  simp [H6_append, H6] at hHrest ⊢; rcases hHrest with a | b; exact Or.inl a; exact Or.inr b
                have hW'0 : W53 (pre ++ [4] ++ post) = 0 := by rw [hW', hW1]; decide
                have hP'f : P53 (pre ++ [4] ++ post) = false := by rw [hP', hPf]; decide
                unfold predL53; rw [hH', hW'0, hP'f]; simp
              · have hHrestf : H6 (pre ++ post) = false := Bool.eq_false_iff.mpr hHrest
                by_cases hex345 : ∃ x ∈ pre ++ 6 :: post, x = 3 ∨ x = 4 ∨ x = 5
                · rcases hex345 with ⟨x, hxmem, hx345⟩
                  rcases exists_split_of_mem hxmem with ⟨pre2, post2, heq⟩
                  rw [heq] at hW1 hPf hH ⊢
                  rcases right_witness_345_53 hx345 with ⟨nh, hmv, hdw, hdp, _⟩
                  refine ⟨pre2 ++ nh ++ post2, Move.mk pre2 post2 x nh hmv, ?_⟩
                  have ⟨hW', hP', _⟩ := move_WPN53 pre2 post2 nh x
                  have hH' : H6 (pre2 ++ nh ++ post2) = true := by
                    have hxlt6 : x < 6 := by rcases hx345 with rfl | rfl | rfl <;> omega
                    simp [H6_append, H6] at hH ⊢
                    rcases hH with a | (b | c)
                    · exact Or.inl a
                    · omega
                    · exact Or.inr (Or.inr c)
                  have hW'0 : W53 (pre2 ++ nh ++ post2) = 0 := by omega
                  have hP'f : P53 (pre2 ++ nh ++ post2) = false := by rw [hP', hdp, hPf]; cases p53 x <;> decide
                  unfold predL53; rw [hH', hW'0, hP'f]; simp
                · -- Unique 6, no 3/4/5 -> N3 = 0! Move 6 -> [4] gives W'=0, P'=F, N3'=0, H6'=F!
                  have hn3 : N3 (pre ++ 6 :: post) = 0 := N3_eq_0_of_not_mem_3 (fun h3 => hex345 ⟨3, h3, Or.inl rfl⟩)
                  refine ⟨pre ++ [4] ++ post, Move.mk pre post 6 [4] (OctalMove.take2_1 6 rfl (by omega)), ?_⟩
                  have ⟨hW', hP', hN'⟩ := move_WPN53 pre post [4] 6
                  have hHpre : H6 pre = false := by simp [H6_append] at hHrestf; exact hHrestf.1
                  have hHpost : H6 post = false := by simp [H6_append] at hHrestf; exact hHrestf.2
                  have hH' : H6 (pre ++ [4] ++ post) = false := by simp [H6_append, H6, hHpre, hHpost]
                  have hW'0 : W53 (pre ++ [4] ++ post) = 0 := by rw [hW', hW1]; decide
                  have hP'f : P53 (pre ++ [4] ++ post) = false := by rw [hP', hPf]; decide
                  have hN'0 : N3 (pre ++ [4] ++ post) = 0 := by simp only [N3, Nat.reduceEqDiff, ite_false] at hN'; omega
                  unfold predL53; rw [hH', hW'0, hP'f, hN'0]; simp

-- Main induction for Theorem 2 (0.53:0.33)
theorem wins_iff_053_033_aux : ∀ (n : Nat) (M : List Nat),
    totalTokens M ≤ n → AllPos M →
    (WinsL game053033 M ↔ predL53 (W53 M) (P53 M) (N3 M) (H6 M)) ∧
    (WinsR game053033 M ↔ predR53 (W53 M) (P53 M) (N3 M) (H6 M)) := by
  intro n
  induction n with
  | zero =>
    intro M htot hp
    cases M with
    | nil =>
      constructor
      · constructor
        · intro hl; rw [winsL_iff] at hl; rcases hl with ⟨M', hm, _⟩; have := move_decreases hm; simp [totalTokens] at this
        · intro hpl; unfold predL53 at hpl; simp [W53, P53, N3, H6] at hpl
      · constructor
        · intro hr; rw [winsR_iff] at hr; rcases hr with ⟨M', hm, _⟩; have := move_decreases hm; simp [totalTokens] at this
        · intro hpr; unfold predR53 at hpr; simp [W53, P53, H6] at hpr
    | cons h hs =>
      rw [allPos_cons] at hp; simp [totalTokens] at htot; omega
  | succ k ih =>
    intro M htot hp
    constructor
    · constructor
      · intro hl
        exact Classical.byContradiction fun hnotL => by
          rw [winsL_iff] at hl
          rcases hl with ⟨M', hm, hnotR'⟩
          have hlt : totalTokens M' ≤ k := by have := move_decreases hm; omega
          have hp' := move_allPos hp hm
          have hR' := left_sound_53 hp hnotL hm
          exact hnotR' ((ih M' hlt hp').2.mpr hR')
      · intro hL
        rcases left_complete_53 hp hL with ⟨M', hm, hnotR'⟩
        rw [winsL_iff]
        have hlt : totalTokens M' ≤ k := by have := move_decreases hm; omega
        have hp' := move_allPos hp hm
        exact ⟨M', hm, fun hr => hnotR' ((ih M' hlt hp').2.mp hr)⟩
    · constructor
      · intro hr
        exact Classical.byContradiction fun hnotR => by
          rw [winsR_iff] at hr
          rcases hr with ⟨M', hm, hnotL'⟩
          have hlt : totalTokens M' ≤ k := by have := move_decreases hm; omega
          have hp' := move_allPos hp hm
          have hL' := right_sound_53 hp hnotR hm
          exact hnotL' ((ih M' hlt hp').1.mpr hL')
      · intro hR
        rcases right_complete_53 hp hR with ⟨M', hm, hnotL'⟩
        rw [winsR_iff]
        have hlt : totalTokens M' ≤ k := by have := move_decreases hm; omega
        have hp' := move_allPos hp hm
        exact ⟨M', hm, fun hl => hnotL' ((ih M' hlt hp').1.mp hl)⟩

/-- **Theorem 2**: Unconditional one-counter SPA classification for `0.53:0.33`. -/
theorem thm_053_033 (M : List Nat) (hp : AllPos M) :
    HasOutcome game053033 M (classify53 (W53 M) (P53 M) (N3 M) (H6 M)) := by
  have ⟨hL, hR⟩ := wins_iff_053_033_aux (totalTokens M) M (Nat.le_refl _) hp
  exact classify53_iff_preds game053033 M (W53 M) (P53 M) (N3 M) (H6 M) hL hR

/-- **Corollary 2a**: Heap `4` is an invisible `P`-heap in `0.53:0.33` (`[4] = 0`). -/
theorem p_heap_invisible_053_033 (M : List Nat) (hp : AllPos M) :
    ∀ o, HasOutcome game053033 (4 :: M) o ↔ HasOutcome game053033 M o := by
  intro o
  have hp4 : AllPos (4 :: M) := allPos_cons.mpr ⟨by omega, hp⟩
  have h1 := thm_053_033 (4 :: M) hp4
  have h2 := thm_053_033 M hp
  have heq : classify53 (W53 (4 :: M)) (P53 (4 :: M)) (N3 (4 :: M)) (H6 (4 :: M)) =
             classify53 (W53 M) (P53 M) (N3 M) (H6 M) := by
    simp [W53, P53, N3, H6, w53, p53]
  rw [heq] at h1
  constructor
  · intro ho; rw [hasOutcome_unique ho h1]; exact h2
  · intro ho; rw [hasOutcome_unique ho h2]; exact h1

/-- **Corollary 2b**: `[2, 5]` is an exact additive inverse pair in `0.53:0.33` (`[2, 5] = 0`). -/
theorem exact_inverse_pair_053_033 (M : List Nat) (hp : AllPos M) :
    ∀ o, HasOutcome game053033 (2 :: 5 :: M) o ↔ HasOutcome game053033 M o := by
  intro o
  have hp25 : AllPos (2 :: 5 :: M) := allPos_cons.mpr ⟨by omega, allPos_cons.mpr ⟨by omega, hp⟩⟩
  have h1 := thm_053_033 (2 :: 5 :: M) hp25
  have h2 := thm_053_033 M hp
  have heq : classify53 (W53 (2 :: 5 :: M)) (P53 (2 :: 5 :: M)) (N3 (2 :: 5 :: M)) (H6 (2 :: 5 :: M)) =
             classify53 (W53 M) (P53 M) (N3 M) (H6 M) := by
    have hW : W53 (2 :: 5 :: M) = W53 M := by simp [W53, w53]; omega
    simp [hW, P53, N3, H6, p53]
  rw [heq] at h1
  constructor
  · intro ho; rw [hasOutcome_unique ho h1]; exact h2
  · intro ho; rw [hasOutcome_unique ho h2]; exact h1

/-- **Corollary 2c**: `0.53:0.33` has no single-heap `R`-position (`o([h]) ≠ R` for all `h ≥ 1`). -/
theorem no_single_heap_R_053_033 :
    ∀ h : Nat, h ≥ 1 → ¬ HasOutcome game053033 [h] Outcome.R := by
  intro h hh hR
  have h1 := thm_053_033 [h] (allPos_cons.mpr ⟨hh, allPos_nil⟩)
  have hEq := hasOutcome_unique hR h1
  by_cases h7 : h ≥ 7
  · have hW : W53 [h] ≥ 2 := by simp [W53, w53_ge_7 h7]; omega
    have hne : classify53 (W53 [h]) (P53 [h]) (N3 [h]) (H6 [h]) ≠ Outcome.R := by
      unfold classify53
      cases H6 [h] <;> simp [hW]
    exact hne hEq.symm
  · have : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [W53, P53, N3, H6, w53, p53, classify53] at hEq

end Octal33SPA
