import Octal33SPA.Core

namespace Octal33SPA

/-- The partizan octal game `0.55:0.33`. -/
def game055033 : PartizanGame :=
  { left := { d1 := 5, d2 := 5 }, right := { d1 := 3, d2 := 3 } }

/-- Heap weight for `0.55:0.33`. -/
def w55 (h : Nat) : Int :=
  match h with
  | 0 => 0
  | 1 => 0
  | 2 => -1
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => -1
  | _ => (((h - 7) / 2 : Nat) : Int)

/-- Heap parity bit for `0.55:0.33`. -/
def p55 (h : Nat) : Bool :=
  match h with
  | 0 => false
  | 1 => true
  | 2 => false
  | 3 => false
  | 4 => false
  | 5 => false
  | 6 => true
  | _ => true

/-- Heap boolean flag `c` for `0.55:0.33`. -/
def c55 (h : Nat) : Bool :=
  h == 3 || h == 4 || h >= 7

def W55 : List Nat → Int
  | [] => 0
  | h :: hs => w55 h + W55 hs

def P55 : List Nat → Bool
  | [] => false
  | h :: hs => xor (p55 h) (P55 hs)

def C55 : List Nat → Bool
  | [] => false
  | h :: hs => c55 h || C55 hs

theorem W55_append (xs ys : List Nat) : W55 (xs ++ ys) = W55 xs + W55 ys := by
  induction xs with
  | nil => simp [W55]
  | cons x xs ih => simp [W55, ih, Int.add_assoc]

theorem P55_append (xs ys : List Nat) : P55 (xs ++ ys) = xor (P55 xs) (P55 ys) := by
  induction xs with
  | nil => simp [P55]
  | cons x xs ih =>
    simp [P55, ih]

theorem C55_append (xs ys : List Nat) : C55 (xs ++ ys) = (C55 xs || C55 ys) := by
  induction xs with
  | nil => simp [C55]
  | cons x xs ih => simp [C55, ih, Bool.or_assoc]

/-- SPA outcome classifier for `0.55:0.33`. -/
def classify55 (W : Int) (p c : Bool) : Outcome :=
  if W ≥ 1 then Outcome.L
  else if W = 0 then
    if p then Outcome.N
    else if c then Outcome.L
    else Outcome.P
  else if W = -1 then
    if p then Outcome.R else Outcome.N
  else Outcome.R

def predL55 (W : Int) (p c : Bool) : Prop :=
  W ≥ 1 ∨ (W = 0 ∧ (p = true ∨ c = true)) ∨ (W = -1 ∧ p = false)

def predR55 (W : Int) (p _c : Bool) : Prop :=
  W ≤ -1 ∨ (W = 0 ∧ p = true)

theorem classify55_iff_preds (G : PartizanGame) (M : List Nat) (W : Int) (p c : Bool)
    (hL : WinsL G M ↔ predL55 W p c)
    (hR : WinsR G M ↔ predR55 W p c) :
    HasOutcome G M (classify55 W p c) := by
  unfold classify55
  by_cases h1 : W ≥ 1
  · simp only [h1, ite_true, HasOutcome]
    exact ⟨hL.mpr (Or.inl h1), fun hr => by have := hR.mp hr; unfold predR55 at this; omega⟩
  · simp only [h1, ite_false]
    by_cases h0 : W = 0
    · simp only [h0, ite_true]
      cases p
      · simp only [Bool.false_eq_true, ite_false]
        cases c
        · simp only [Bool.false_eq_true, ite_false, HasOutcome]
          exact ⟨fun hl => by have := hL.mp hl; unfold predL55 at this; simp [h0] at this,
                 fun hr => by have := hR.mp hr; unfold predR55 at this; simp [h0] at this⟩
        · simp only [ite_true, HasOutcome]
          exact ⟨hL.mpr (Or.inr (Or.inl ⟨h0, Or.inr rfl⟩)),
                 fun hr => by have := hR.mp hr; unfold predR55 at this; simp [h0] at this⟩
      · simp only [ite_true, HasOutcome]
        exact ⟨hL.mpr (Or.inr (Or.inl ⟨h0, Or.inl rfl⟩)),
               hR.mpr (Or.inr ⟨h0, rfl⟩)⟩
    · simp only [h0, ite_false]
      by_cases hm1 : W = -1
      · simp only [hm1, ite_true]
        cases p
        · simp only [Bool.false_eq_true, ite_false, HasOutcome]
          exact ⟨hL.mpr (Or.inr (Or.inr ⟨hm1, rfl⟩)),
                 hR.mpr (Or.inl (by omega))⟩
        · simp only [ite_true, HasOutcome]
          exact ⟨fun hl => by have := hL.mp hl; unfold predL55 at this; simp [hm1] at this,
                 hR.mpr (Or.inl (by omega))⟩
      · simp only [hm1, ite_false, HasOutcome]
        exact ⟨fun hl => by have := hL.mp hl; unfold predL55 at this; omega,
               hR.mpr (Or.inl (by omega))⟩

-- Basic heap value lemmas for w55, p55, c55
theorem w55_ge_7 {h : Nat} (hh : h ≥ 7) : w55 h = (((h - 7) / 2 : Nat) : Int) := by
  match h with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
  | n + 7 => rfl

theorem p55_ge_7 {h : Nat} (hh : h ≥ 7) : p55 h = true := by
  match h with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
  | n + 7 => rfl

theorem c55_ge_7 {h : Nat} (hh : h ≥ 7) : c55 h = true := by
  unfold c55
  have h1 : decide (h ≥ 7) = true := decide_eq_true hh
  simp [h1]

theorem w55_nonneg_unless_2_6 {h : Nat} (hh : h ≥ 1) (h2 : h ≠ 2) (h6 : h ≠ 6) : w55 h ≥ 0 := by
  match h with
  | 0 => omega
  | 1 | 3 | 4 | 5 => decide
  | 2 | 6 => contradiction
  | n + 7 => simp [w55]; omega

theorem w55_pos_iff {h : Nat} (hh : h ≥ 1) : w55 h ≥ 1 ↔ h ≥ 9 := by
  match h with
  | 0 => omega
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
    constructor
    · intro h1; simp [w55] at h1
    · intro h1; omega
  | n + 9 =>
    constructor
    · intro _; omega
    · intro _; simp [w55]; omega

theorem w55_le_0_of_lt_9 {h : Nat} (hh : h < 9) : w55 h ≤ 0 := by
  match h with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | n + 9 => omega

theorem w55_le_0_of_c_false {h : Nat} (hc : c55 h = false) : w55 h ≤ 0 := by
  by_cases h9 : h ≥ 9
  · have := c55_ge_7 (by omega : h ≥ 7); rw [hc] at this; cases this
  · exact w55_le_0_of_lt_9 (by omega)

theorem w55_nonpos_all_of_C55_false {M : List Nat} (hc : C55 M = false) :
    ∀ h ∈ M, w55 h ≤ 0 := by
  induction M with
  | nil => intro h hm; cases hm
  | cons x xs ih =>
    simp [C55] at hc
    intro h hm
    cases hm with
    | head => exact w55_le_0_of_c_false hc.1
    | tail _ ht => exact ih hc.2 h ht

theorem W55_le_0_of_all_le_0 {M : List Nat} (hle : ∀ h ∈ M, w55 h ≤ 0) : W55 M ≤ 0 := by
  induction M with
  | nil => simp [W55]
  | cons x xs ih =>
    have hx := hle x (List.Mem.head xs)
    have hxs := ih (fun y hy => hle y (List.Mem.tail x hy))
    simp [W55]; omega

theorem W55_ge_0_of_all_ge_0 {M : List Nat} (hge : ∀ h ∈ M, w55 h ≥ 0) : W55 M ≥ 0 := by
  induction M with
  | nil => simp [W55]
  | cons x xs ih =>
    have hx := hge x (List.Mem.head xs)
    have hxs := ih (fun y hy => hge y (List.Mem.tail x hy))
    simp [W55]; omega

theorem all_w55_eq_0_of_W55_eq_0_and_le_0 {M : List Nat} (hW : W55 M = 0)
    (hle : ∀ h ∈ M, w55 h ≤ 0) : ∀ h ∈ M, w55 h = 0 := by
  induction M with
  | nil => intro h hm; cases hm
  | cons x xs ih =>
    simp [W55] at hW
    have hx := hle x (List.Mem.head xs)
    have hxs_le : W55 xs ≤ 0 := W55_le_0_of_all_le_0 (fun y hy => hle y (List.Mem.tail x hy))
    intro h hm
    cases hm with
    | head => omega
    | tail _ ht => exact ih (by omega) (fun y hy => hle y (List.Mem.tail x hy)) h ht

theorem all_w55_eq_0_of_W55_eq_0_and_ge_0 {M : List Nat} (hW : W55 M = 0)
    (hge : ∀ h ∈ M, w55 h ≥ 0) : ∀ h ∈ M, w55 h = 0 := by
  induction M with
  | nil => intro h hm; cases hm
  | cons x xs ih =>
    simp [W55] at hW
    have hx := hge x (List.Mem.head xs)
    have hxs_ge : W55 xs ≥ 0 := W55_ge_0_of_all_ge_0 (fun y hy => hge y (List.Mem.tail x hy))
    intro h hm
    cases hm with
    | head => omega
    | tail _ ht => exact ih (by omega) (fun y hy => hge y (List.Mem.tail x hy)) h ht

theorem exists_neg_of_W55_lt_0 {M : List Nat} (hp : AllPos M) (hW : W55 M < 0) :
    ∃ h ∈ M, h = 2 ∨ h = 6 := by
  induction M with
  | nil => simp [W55] at hW
  | cons x xs ih =>
    rw [allPos_cons] at hp
    simp [W55] at hW
    by_cases h26 : x = 2 ∨ x = 6
    · exact ⟨x, List.Mem.head xs, h26⟩
    · have hnn : w55 x ≥ 0 := w55_nonneg_unless_2_6 hp.1 (fun h => h26 (Or.inl h)) (fun h => h26 (Or.inr h))
      rcases ih hp.2 (by omega) with ⟨y, hy, h26y⟩
      exact ⟨y, List.Mem.tail x hy, h26y⟩

theorem exists_ge_9_of_W55_gt_0 {M : List Nat} (hp : AllPos M) (hW : W55 M ≥ 1) :
    ∃ h ∈ M, h ≥ 9 := by
  induction M with
  | nil => simp [W55] at hW
  | cons x xs ih =>
    rw [allPos_cons] at hp
    simp [W55] at hW
    by_cases h9 : x ≥ 9
    · exact ⟨x, List.Mem.head xs, h9⟩
    · have hle : w55 x ≤ 0 := w55_le_0_of_lt_9 (by omega)
      rcases ih hp.2 (by omega) with ⟨y, hy, hy9⟩
      exact ⟨y, List.Mem.tail x hy, hy9⟩

theorem exists_p55_true {M : List Nat} (hP : P55 M = true) : ∃ h ∈ M, p55 h = true := by
  induction M with
  | nil => simp [P55] at hP
  | cons x xs ih =>
    simp [P55] at hP
    cases hx : p55 x
    · rw [hx] at hP; simp at hP
      rcases ih hP with ⟨y, hy, hyp⟩
      exact ⟨y, List.Mem.tail x hy, hyp⟩
    · exact ⟨x, List.Mem.head xs, hx⟩

theorem exists_c55_true {M : List Nat} (hC : C55 M = true) : ∃ h ∈ M, c55 h = true := by
  induction M with
  | nil => simp [C55] at hC
  | cons x xs ih =>
    simp [C55] at hC
    cases hx : c55 x
    · rw [hx] at hC; simp at hC
      rcases ih hC with ⟨y, hy, hyc⟩
      exact ⟨y, List.Mem.tail x hy, hyc⟩
    · exact ⟨x, List.Mem.head xs, hx⟩

theorem C55_true_of_mem {M : List Nat} {h : Nat} (hm : h ∈ M) (hc : c55 h = true) : C55 M = true := by
  induction M with
  | nil => cases hm
  | cons x xs ih =>
    simp [C55]
    cases hm with
    | head => exact Or.inl hc
    | tail _ ht => exact Or.inr (ih ht)

-- Single-heap move-delta bounds for 0.55:0.33
theorem left_split_sum_le_55 {h a b : Nat} (hh7 : h ≥ 7) (ha : a ≥ 1) (hb : b ≥ 1) (hab : a + b ≤ h - 1) :
    w55 a + w55 b ≤ w55 h := by
  rw [w55_ge_7 hh7]
  by_cases ha7 : a ≥ 7 <;> by_cases hb7 : b ≥ 7
  · rw [w55_ge_7 ha7, w55_ge_7 hb7]; omega
  · rw [w55_ge_7 ha7]
    have := w55_le_0_of_lt_9 (by omega : b < 9); omega
  · rw [w55_ge_7 hb7]
    have := w55_le_0_of_lt_9 (by omega : a < 9); omega
  · have := w55_le_0_of_lt_9 (by omega : a < 9)
    have := w55_le_0_of_lt_9 (by omega : b < 9); omega

theorem left_move_dw_le_1_55 {h : Nat} {nh : List Nat}
    (hmv : OctalMove game055033.left h nh) :
    W55 nh - w55 h ≤ 1 ∧ (W55 nh - w55 h = 1 → P55 nh = p55 h) := by
  cases hmv with
  | take1_0 _ => decide
  | take1_1 _ hb _ => simp [game055033, OctalRules.bit1] at hb
  | take2_0 _ => decide
  | take2_1 _ hb _ => simp [game055033, OctalRules.bit1] at hb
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
    · have hle := left_split_sum_le_55 (by omega : h ≥ 7) ha hb (by omega)
      simp [W55]; omega
  | take2_2 h a b _ ha hb hab =>
    by_cases h6 : h ≤ 6
    · have hh : h = 4 ∨ h = 5 ∨ h = 6 := by omega
      rcases hh with rfl | rfl | rfl
      · have : a = 1 ∧ b = 1 := by omega
        rcases this with ⟨rfl, rfl⟩; decide
      · have : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · have : (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 1) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · have hle := left_split_sum_le_55 (by omega : h ≥ 7) ha hb (by omega)
      simp [W55]; omega

theorem right_move_bounds_55 {h : Nat} {nh : List Nat}
    (hmv : OctalMove game055033.right h nh) :
    W55 nh - w55 h ≥ -1 ∧
    (W55 nh - w55 h = -1 → P55 nh = p55 h) ∧
    (h ≥ 9 → C55 nh = true) ∧
    (c55 h = true → W55 nh - w55 h = 0 → P55 nh = p55 h → C55 nh = true) := by
  cases hmv with
  | take1_0 _ => decide
  | take2_0 _ => decide
  | take1_2 _ _ _ hb _ _ _ => simp [game055033, OctalRules.bit2] at hb
  | take2_2 _ _ _ hb _ _ _ => simp [game055033, OctalRules.bit2] at hb
  | take1_1 h _ hh =>
    by_cases h9 : h ≤ 9
    · have : h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp [W55, P55, C55, w55_ge_7 (by omega : h ≥ 7), w55_ge_7 (by omega : h - 1 ≥ 7),
            p55_ge_7 (by omega : h ≥ 7), p55_ge_7 (by omega : h - 1 ≥ 7),
            c55_ge_7 (by omega : h - 1 ≥ 7)]
      omega
  | take2_1 h _ hh =>
    by_cases h9 : h ≤ 9
    · have : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp [W55, P55, C55, w55_ge_7 (by omega : h ≥ 7), w55_ge_7 (by omega : h - 2 ≥ 7),
            p55_ge_7 (by omega : h ≥ 7), p55_ge_7 (by omega : h - 2 ≥ 7),
            c55_ge_7 (by omega : h - 2 ≥ 7)]
      omega

theorem move_WP55 (pre post nh : List Nat) (h : Nat) :
    W55 (pre ++ nh ++ post) = W55 (pre ++ h :: post) + (W55 nh - w55 h) ∧
    P55 (pre ++ nh ++ post) = xor (P55 (pre ++ h :: post)) (xor (p55 h) (P55 nh)) := by
  constructor
  · simp [W55_append, W55]; omega
  · simp [P55_append, P55]
    cases P55 pre <;> cases p55 h <;> cases P55 post <;> cases P55 nh <;> rfl

-- Obligation 1: Left soundness
theorem left_sound_55 {M M' : List Nat} (hp : AllPos M)
    (hnotL : ¬ predL55 (W55 M) (P55 M) (C55 M))
    (hm : MoveL game055033 M M') :
    predR55 (W55 M') (P55 M') (C55 M') := by
  cases hm with
  | mk pre post h nh hmv =>
    have ⟨hdw, hdp⟩ := left_move_dw_le_1_55 hmv
    have ⟨hW', hP'⟩ := move_WP55 pre post nh h
    unfold predL55 at hnotL
    unfold predR55
    by_cases hWm2 : W55 (pre ++ h :: post) ≤ -2
    · left; omega
    · by_cases hWm1 : W55 (pre ++ h :: post) = -1
      · have hPt : P55 (pre ++ h :: post) = true := by
          cases hpp : P55 (pre ++ h :: post)
          · exact False.elim (hnotL (Or.inr (Or.inr ⟨hWm1, hpp⟩)))
          · rfl
        by_cases hdw1 : W55 nh - w55 h = 1
        · right
          have hpEq := hdp hdw1
          rw [hW', hP', hpEq]
          exact ⟨by omega, by cases p55 h <;> simp [hPt]⟩
        · left; omega
      · have hW0 : W55 (pre ++ h :: post) = 0 := by omega
        have hPf : P55 (pre ++ h :: post) = false := by
          cases hpp : P55 (pre ++ h :: post)
          · rfl
          · exact False.elim (hnotL (Or.inr (Or.inl ⟨hW0, Or.inl hpp⟩)))
        have hCf : C55 (pre ++ h :: post) = false := by
          cases hcc : C55 (pre ++ h :: post)
          · rfl
          · exact False.elim (hnotL (Or.inr (Or.inl ⟨hW0, Or.inr hcc⟩)))
        have hall0 := all_w55_eq_0_of_W55_eq_0_and_le_0 hW0 (w55_nonpos_all_of_C55_false hCf)
        have hmem : h ∈ pre ++ h :: post := List.mem_append_right pre (List.Mem.head post)
        have hwh0 : w55 h = 0 := hall0 h hmem
        have hch : c55 h = false := by
          cases hch' : c55 h
          · rfl
          · have := C55_true_of_mem hmem hch'; rw [hCf] at this; cases this
        have hhpos : h ≥ 1 := hp h hmem
        have hh15 : h = 1 ∨ h = 5 := by
          by_cases h7 : h ≥ 7
          · have := c55_ge_7 h7; rw [hch] at this; cases this
          · have : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · simp [w55] at hwh0
            · simp [c55] at hch
            · simp [c55] at hch
            · exact Or.inr rfl
            · simp [w55] at hwh0
        rcases hh15 with rfl | rfl
        · cases hmv with
          | take1_0 _ => right; rw [hW', hP', hW0, hPf]; decide
          | take1_1 _ hb _ => simp [game055033, OctalRules.bit1] at hb
          | take1_2 _ _ _ _ _ _ hab => omega
          | take2_1 _ _ hh => omega
          | take2_2 _ _ _ _ _ _ hab => omega
        · cases hmv with
          | take1_1 _ hb _ => simp [game055033, OctalRules.bit1] at hb
          | take2_1 _ hb _ => simp [game055033, OctalRules.bit1] at hb
          | take1_2 _ a b _ ha hb hab =>
            have : (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 1) := by omega
            rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · right; rw [hW', hP', hW0, hPf]; decide
            · left; rw [hW', hW0]; decide
            · right; rw [hW', hP', hW0, hPf]; decide
          | take2_2 _ a b _ ha hb hab =>
            have : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
            rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · left; rw [hW', hW0]; decide
            · left; rw [hW', hW0]; decide

-- Obligation 2: Right soundness
theorem right_sound_55 {M M' : List Nat} (hp : AllPos M)
    (hnotR : ¬ predR55 (W55 M) (P55 M) (C55 M))
    (hm : MoveR game055033 M M') :
    predL55 (W55 M') (P55 M') (C55 M') := by
  cases hm with
  | mk pre post h nh hmv =>
    have ⟨hdw, hdp, h9c, hcc⟩ := right_move_bounds_55 hmv
    have ⟨hW', hP'⟩ := move_WP55 pre post nh h
    unfold predR55 at hnotR
    unfold predL55
    by_cases hW2 : W55 (pre ++ h :: post) ≥ 2
    · left; omega
    · by_cases hW1 : W55 (pre ++ h :: post) = 1
      · by_cases hdw0 : W55 nh - w55 h ≥ 0
        · left; omega
        · right; left
          refine ⟨by omega, Or.inr ?_⟩
          rcases exists_ge_9_of_W55_gt_0 hp (by omega) with ⟨x, hxmem, hx9⟩
          cases List.mem_append.mp hxmem with
          | inl hxpre =>
            exact C55_true_of_mem (List.mem_append_left post (List.mem_append_left nh hxpre)) (c55_ge_7 (by omega))
          | inr hxrest =>
            cases hxrest with
            | head =>
              have := h9c hx9
              simp [C55_append, this]
            | tail _ hxpost =>
              exact C55_true_of_mem (List.mem_append_right (pre ++ nh) hxpost) (c55_ge_7 (by omega))
      · have hW0 : W55 (pre ++ h :: post) = 0 := by omega
        have hPf : P55 (pre ++ h :: post) = false := by
          cases hpp : P55 (pre ++ h :: post)
          · rfl
          · exact False.elim (hnotR (Or.inr ⟨hW0, hpp⟩))
        by_cases hdwpos : W55 nh - w55 h ≥ 1
        · left; omega
        · by_cases hdwm1 : W55 nh - w55 h = -1
          · right; right
            have hpEq := hdp hdwm1
            rw [hW', hP', hpEq]
            exact ⟨by omega, by cases p55 h <;> simp [hPf]⟩
          · have hdw0 : W55 nh - w55 h = 0 := by omega
            right; left
            refine ⟨by omega, ?_⟩
            by_cases hP't : P55 (pre ++ nh ++ post) = true
            · exact Or.inl hP't
            · right
              have hP'f : P55 (pre ++ nh ++ post) = false := Bool.eq_false_iff.mpr hP't
              have hpEq : P55 nh = p55 h := by
                rw [hP', hPf] at hP'f
                cases h1 : p55 h <;> cases h2 : P55 nh <;> rw [h1, h2] at hP'f <;> simp at hP'f ⊢
              by_cases hch : c55 h = true
              · have hcnh := hcc hch hdw0 hpEq
                simp [C55_append, hcnh]
              · have hchf : c55 h = false := Bool.eq_false_iff.mpr hch
                by_cases hCpre : C55 pre = true
                · simp [C55_append, hCpre]
                · by_cases hCpost : C55 post = true
                  · simp [C55_append, hCpost]
                  · have hCf : C55 (pre ++ h :: post) = false := by
                      simp [C55_append, C55, hchf, Bool.eq_false_iff.mpr hCpre, Bool.eq_false_iff.mpr hCpost]
                    have hall0 := all_w55_eq_0_of_W55_eq_0_and_le_0 hW0 (w55_nonpos_all_of_C55_false hCf)
                    have hmem : h ∈ pre ++ h :: post := List.mem_append_right pre (List.Mem.head post)
                    have hwh0 := hall0 h hmem
                    have hhpos := hp h hmem
                    have hh15 : h = 1 ∨ h = 5 := by
                      by_cases h7 : h ≥ 7
                      · have := c55_ge_7 h7; rw [hchf] at this; cases this
                      · have : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by omega
                        rcases this with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact Or.inl rfl
                        · simp [w55] at hwh0
                        · simp [c55] at hchf
                        · simp [c55] at hchf
                        · exact Or.inr rfl
                        · simp [w55] at hwh0
                    rcases hh15 with rfl | rfl
                    · cases hmv with
                      | take1_0 _ => simp [P55, p55] at hpEq
                      | take1_1 _ _ hh => omega
                      | take1_2 _ _ _ hb _ _ _ => simp [game055033, OctalRules.bit2] at hb
                      | take2_1 _ _ hh => omega
                      | take2_2 _ _ _ hb _ _ _ => simp [game055033, OctalRules.bit2] at hb
                    · cases hmv with
                      | take1_2 _ _ _ hb _ _ _ => simp [game055033, OctalRules.bit2] at hb
                      | take2_2 _ _ _ hb _ _ _ => simp [game055033, OctalRules.bit2] at hb
                      | take1_1 _ _ _ => simp [C55_append, C55, c55]
                      | take2_1 _ _ _ => simp [C55_append, C55, c55]

-- Helper lemmas for Left completeness
theorem left_witness_dw_plus1_55 {h : Nat} (h26 : h = 2 ∨ h = 6) :
    ∃ nh, OctalMove game055033.left h nh ∧ W55 nh - w55 h = 1 ∧ P55 nh = p55 h := by
  rcases h26 with rfl | rfl
  · exact ⟨[], OctalMove.take2_0 rfl, by decide, by decide⟩
  · exact ⟨[1, 4], OctalMove.take1_2 6 1 4 rfl (by omega) (by omega) (by omega), by decide, by decide⟩

theorem left_complete_W0_Pt_55 {M : List Nat} (hp : AllPos M) (hW0 : W55 M = 0) (hPt : P55 M = true) :
    ∃ M', MoveL game055033 M M' ∧ ¬ predR55 (W55 M') (P55 M') (C55 M') := by
  rcases exists_p55_true hPt with ⟨h, hmem, hph⟩
  by_cases hh9 : h ≥ 9
  · rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
    have hwh : w55 h ≥ 1 := (w55_pos_iff (by omega)).mpr hh9
    have hWrest : W55 (pre ++ post) < 0 := by simp [W55_append, W55] at hW0 ⊢; omega
    have hprest : AllPos (pre ++ post) := by
      rw [allPos_append, allPos_cons] at hp; rw [allPos_append]; exact ⟨hp.1, hp.2.2⟩
    rcases exists_neg_of_W55_lt_0 hprest hWrest with ⟨x, hxmem, hx26⟩
    have hxM : x ∈ pre ++ h :: post := by
      cases List.mem_append.mp hxmem with
      | inl a => exact List.mem_append_left (h :: post) a
      | inr b => exact List.mem_append_right pre (List.Mem.tail h b)
    rcases exists_split_of_mem hxM with ⟨pre2, post2, heq⟩
    rw [heq] at hW0 ⊢
    rcases left_witness_dw_plus1_55 hx26 with ⟨nh, hmv, hdw, _⟩
    refine ⟨pre2 ++ nh ++ post2, Move.mk pre2 post2 x nh hmv, ?_⟩
    have ⟨hW', _⟩ := move_WP55 pre2 post2 nh x
    unfold predR55; omega
  · rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
    have hhpos := hp h (List.mem_append_right pre (List.Mem.head post))
    have : h = 1 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by
      have : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · simp [p55] at hph
      · simp [p55] at hph
      · simp [p55] at hph
      · simp [p55] at hph
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases this with rfl | rfl | rfl | rfl
    · refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] (OctalMove.take1_0 rfl), ?_⟩
      have ⟨hW', hP'⟩ := move_WP55 pre post [] 1
      unfold predR55; rw [hW', hP', hW0, hPt]; decide
    · refine ⟨pre ++ [1, 4] ++ post, Move.mk pre post 6 [1, 4] (OctalMove.take1_2 6 1 4 rfl (by omega) (by omega) (by omega)), ?_⟩
      have ⟨hW', _⟩ := move_WP55 pre post [1, 4] 6
      unfold predR55; rw [hW', hW0]; simp [W55, w55]
    · refine ⟨pre ++ [3, 3] ++ post, Move.mk pre post 7 [3, 3] (OctalMove.take1_2 7 3 3 rfl (by omega) (by omega) (by omega)), ?_⟩
      have ⟨hW', hP'⟩ := move_WP55 pre post [3, 3] 7
      unfold predR55; rw [hW', hP', hW0, hPt]; decide
    · refine ⟨pre ++ [3, 3] ++ post, Move.mk pre post 8 [3, 3] (OctalMove.take2_2 8 3 3 rfl (by omega) (by omega) (by omega)), ?_⟩
      have ⟨hW', hP'⟩ := move_WP55 pre post [3, 3] 8
      unfold predR55; rw [hW', hP', hW0, hPt]; decide

-- Obligation 3: Left completeness
theorem left_complete_55 {M : List Nat} (hp : AllPos M)
    (hL : predL55 (W55 M) (P55 M) (C55 M)) :
    ∃ M', MoveL game055033 M M' ∧ ¬ predR55 (W55 M') (P55 M') (C55 M') := by
  unfold predL55 at hL
  rcases hL with hW1 | ⟨hW0, hPC⟩ | ⟨hWm1, hPf⟩
  · -- W >= 1
    by_cases hW2 : W55 M ≥ 2
    · rcases exists_ge_9_of_W55_gt_0 hp hW1 with ⟨h, hmem, hh9⟩
      rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
      have hmv : OctalMove game055033.left h [1, h - 2] :=
        OctalMove.take1_2 h 1 (h - 2) rfl (by omega) (by omega) (by omega)
      refine ⟨pre ++ [1, h - 2] ++ post, Move.mk pre post h [1, h - 2] hmv, ?_⟩
      have ⟨hW', _⟩ := move_WP55 pre post [1, h - 2] h
      have hdw : W55 [1, h - 2] - w55 h = -1 := by
        have h1 : w55 h = (((h - 7) / 2 : Nat) : Int) := w55_ge_7 (by omega)
        have h2 : w55 (h - 2) = (((h - 2 - 7) / 2 : Nat) : Int) := w55_ge_7 (by omega)
        simp only [W55]; rw [h1, h2]; simp [w55]; omega
      unfold predR55; omega
    · have hWeq1 : W55 M = 1 := by omega
      by_cases hPt : P55 M = true
      · rcases exists_ge_9_of_W55_gt_0 hp hW1 with ⟨h, hmem, hh9⟩
        rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
        have hmv : OctalMove game055033.left h [1, h - 2] :=
          OctalMove.take1_2 h 1 (h - 2) rfl (by omega) (by omega) (by omega)
        refine ⟨pre ++ [1, h - 2] ++ post, Move.mk pre post h [1, h - 2] hmv, ?_⟩
        have ⟨hW', hP'⟩ := move_WP55 pre post [1, h - 2] h
        have hdw : W55 [1, h - 2] - w55 h = -1 := by
          have h1 : w55 h = (((h - 7) / 2 : Nat) : Int) := w55_ge_7 (by omega)
          have h2 : w55 (h - 2) = (((h - 2 - 7) / 2 : Nat) : Int) := w55_ge_7 (by omega)
          simp only [W55]; rw [h1, h2]; simp [w55]; omega
        have hdp : P55 [1, h - 2] = false := by
          have hp2 : p55 (h - 2) = true := p55_ge_7 (by omega)
          simp only [P55]; rw [hp2]; decide
        have hph : p55 h = true := p55_ge_7 (by omega)
        unfold predR55
        rw [hW', hP', hdw, hdp, hph, hWeq1, hPt]
        decide
      · have hPf : P55 M = false := Bool.eq_false_iff.mpr hPt
        by_cases hex : ∃ h ∈ M, h = 1 ∨ h = 2 ∨ h = 6 ∨ h = 7 ∨ h = 8
        · rcases hex with ⟨h, hmem, hcase⟩
          rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
          rcases hcase with rfl | rfl | rfl | rfl | rfl
          · refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] (OctalMove.take1_0 rfl), ?_⟩
            have ⟨hW', _⟩ := move_WP55 pre post [] 1
            unfold predR55; rw [hW', hWeq1]; simp [W55, w55]
          · refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] (OctalMove.take2_0 rfl), ?_⟩
            have ⟨hW', _⟩ := move_WP55 pre post [] 2
            unfold predR55; rw [hW', hWeq1]; simp [W55, w55]
          · refine ⟨pre ++ [1, 4] ++ post, Move.mk pre post 6 [1, 4] (OctalMove.take1_2 6 1 4 rfl (by omega) (by omega) (by omega)), ?_⟩
            have ⟨hW', _⟩ := move_WP55 pre post [1, 4] 6
            unfold predR55; rw [hW', hWeq1]; simp [W55, w55]
          · refine ⟨pre ++ [1, 5] ++ post, Move.mk pre post 7 [1, 5] (OctalMove.take1_2 7 1 5 rfl (by omega) (by omega) (by omega)), ?_⟩
            have ⟨hW', _⟩ := move_WP55 pre post [1, 5] 7
            unfold predR55; rw [hW', hWeq1]; simp [W55, w55]
          · refine ⟨pre ++ [1, 5] ++ post, Move.mk pre post 8 [1, 5] (OctalMove.take2_2 8 1 5 rfl (by omega) (by omega) (by omega)), ?_⟩
            have ⟨hW', _⟩ := move_WP55 pre post [1, 5] 8
            unfold predR55; rw [hW', hWeq1]; simp [W55, w55]
        · -- Impossible: W=1 and no heap in {1,2,6,7,8} forces unique heap h>=9 and all others in {3,4,5}, so P=true!
          rcases exists_ge_9_of_W55_gt_0 hp hW1 with ⟨h, hmem, hh9⟩
          rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
          have hall_nn_pre : ∀ x ∈ pre, w55 x ≥ 0 := fun x hx =>
            have hxM := List.mem_append_left (h :: post) hx
            w55_nonneg_unless_2_6 (hp x hxM) (fun h2 => hex ⟨x, hxM, Or.inr (Or.inl h2)⟩)
              (fun h6 => hex ⟨x, hxM, Or.inr (Or.inr (Or.inl h6))⟩)
          have hall_nn_post : ∀ x ∈ post, w55 x ≥ 0 := fun x hx =>
            have hxM := List.mem_append_right pre (List.Mem.tail h hx)
            w55_nonneg_unless_2_6 (hp x hxM) (fun h2 => hex ⟨x, hxM, Or.inr (Or.inl h2)⟩)
              (fun h6 => hex ⟨x, hxM, Or.inr (Or.inr (Or.inl h6))⟩)
          have hWpre_ge : W55 pre ≥ 0 := W55_ge_0_of_all_ge_0 hall_nn_pre
          have hWpost_ge : W55 post ≥ 0 := W55_ge_0_of_all_ge_0 hall_nn_post
          have hwh : w55 h ≥ 1 := (w55_pos_iff (by omega)).mpr hh9
          simp [W55_append, W55] at hWeq1
          have hWpre0 : W55 pre = 0 := by omega
          have hWpost0 : W55 post = 0 := by omega
          have hall_p_false : ∀ xs : List Nat, (∀ x ∈ xs, w55 x = 0 ∧ x ≥ 1 ∧ x ≠ 1 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 8) → P55 xs = false := by
            intro xs hxs
            induction xs with
            | nil => rfl
            | cons x ys ih =>
              have ⟨hw0, hpos, h1, h6, h7, h8⟩ := hxs x (List.Mem.head ys)
              have hpx : p55 x = false := by
                by_cases hx9 : x ≥ 9
                · have := (w55_pos_iff hpos).mpr hx9; omega
                · have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by omega
                  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
              simp [P55, hpx, ih (fun y hy => hxs y (List.Mem.tail x hy))]
          have hPpre : P55 pre = false := hall_p_false pre (fun x hx =>
            have hxM := List.mem_append_left (h :: post) hx
            ⟨all_w55_eq_0_of_W55_eq_0_and_ge_0 hWpre0 hall_nn_pre x hx, hp x hxM,
             fun h1 => hex ⟨x, hxM, Or.inl h1⟩,
             fun h6 => hex ⟨x, hxM, Or.inr (Or.inr (Or.inl h6))⟩,
             fun h7 => hex ⟨x, hxM, Or.inr (Or.inr (Or.inr (Or.inl h7)))⟩,
             fun h8 => hex ⟨x, hxM, Or.inr (Or.inr (Or.inr (Or.inr h8)))⟩⟩)
          have hPpost : P55 post = false := hall_p_false post (fun x hx =>
            have hxM := List.mem_append_right pre (List.Mem.tail h hx)
            ⟨all_w55_eq_0_of_W55_eq_0_and_ge_0 hWpost0 hall_nn_post x hx, hp x hxM,
             fun h1 => hex ⟨x, hxM, Or.inl h1⟩,
             fun h6 => hex ⟨x, hxM, Or.inr (Or.inr (Or.inl h6))⟩,
             fun h7 => hex ⟨x, hxM, Or.inr (Or.inr (Or.inr (Or.inl h7)))⟩,
             fun h8 => hex ⟨x, hxM, Or.inr (Or.inr (Or.inr (Or.inr h8)))⟩⟩)
          simp [P55_append, P55, hPpre, hPpost, p55_ge_7 (by omega : h ≥ 7)] at hPf
  · -- W = 0, (P = true or C = true)
    rcases hPC with hPt | hCt
    · exact left_complete_W0_Pt_55 hp hW0 hPt
    · by_cases hPt : P55 M = true
      · exact left_complete_W0_Pt_55 hp hW0 hPt
      · have hPf : P55 M = false := Bool.eq_false_iff.mpr hPt
        rcases exists_c55_true hCt with ⟨h, hmem, hch⟩
        by_cases hh9 : h ≥ 9
        · rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
          have hwh : w55 h ≥ 1 := (w55_pos_iff (by omega)).mpr hh9
          have hWrest : W55 (pre ++ post) < 0 := by simp [W55_append, W55] at hW0 ⊢; omega
          have hprest : AllPos (pre ++ post) := by
            rw [allPos_append, allPos_cons] at hp; rw [allPos_append]; exact ⟨hp.1, hp.2.2⟩
          rcases exists_neg_of_W55_lt_0 hprest hWrest with ⟨x, hxmem, hx26⟩
          have hxM : x ∈ pre ++ h :: post := by
            cases List.mem_append.mp hxmem with
            | inl a => exact List.mem_append_left (h :: post) a
            | inr b => exact List.mem_append_right pre (List.Mem.tail h b)
          rcases exists_split_of_mem hxM with ⟨pre2, post2, heq⟩
          rw [heq] at hW0 ⊢
          rcases left_witness_dw_plus1_55 hx26 with ⟨nh, hmv, hdw, _⟩
          refine ⟨pre2 ++ nh ++ post2, Move.mk pre2 post2 x nh hmv, ?_⟩
          have ⟨hW', _⟩ := move_WP55 pre2 post2 nh x
          unfold predR55; omega
        · rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
          have hhpos := hp h (List.mem_append_right pre (List.Mem.head post))
          have : h = 3 ∨ h = 4 ∨ h = 7 ∨ h = 8 := by
            have : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp [c55] at hch
            · simp [c55] at hch
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · simp [c55] at hch
            · simp [c55] at hch
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          rcases this with rfl | rfl | rfl | rfl
          · refine ⟨pre ++ [1, 1] ++ post, Move.mk pre post 3 [1, 1] (OctalMove.take1_2 3 1 1 rfl (by omega) (by omega) (by omega)), ?_⟩
            have ⟨hW', hP'⟩ := move_WP55 pre post [1, 1] 3
            unfold predR55; rw [hW', hP', hW0, hPf]; decide
          · refine ⟨pre ++ [1, 1] ++ post, Move.mk pre post 4 [1, 1] (OctalMove.take2_2 4 1 1 rfl (by omega) (by omega) (by omega)), ?_⟩
            have ⟨hW', hP'⟩ := move_WP55 pre post [1, 1] 4
            unfold predR55; rw [hW', hP', hW0, hPf]; decide
          · refine ⟨pre ++ [1, 5] ++ post, Move.mk pre post 7 [1, 5] (OctalMove.take1_2 7 1 5 rfl (by omega) (by omega) (by omega)), ?_⟩
            have ⟨hW', hP'⟩ := move_WP55 pre post [1, 5] 7
            unfold predR55; rw [hW', hP', hW0, hPf]; decide
          · refine ⟨pre ++ [1, 5] ++ post, Move.mk pre post 8 [1, 5] (OctalMove.take2_2 8 1 5 rfl (by omega) (by omega) (by omega)), ?_⟩
            have ⟨hW', hP'⟩ := move_WP55 pre post [1, 5] 8
            unfold predR55; rw [hW', hP', hW0, hPf]; decide
  · -- W = -1, P = false
    rcases exists_neg_of_W55_lt_0 hp (by omega) with ⟨h, hmem, h26⟩
    rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
    rcases left_witness_dw_plus1_55 h26 with ⟨nh, hmv, hdw, hdp⟩
    refine ⟨pre ++ nh ++ post, Move.mk pre post h nh hmv, ?_⟩
    have ⟨hW', hP'⟩ := move_WP55 pre post nh h
    unfold predR55
    rw [hW', hP', hdw, hdp, hWm1, hPf]
    cases p55 h <;> decide

-- Helper for Right completeness: any c55 h = true has a Right move with Delta W = -1, Delta P = false
theorem right_witness_dw_minus1_55 {h : Nat} (hc : c55 h = true) :
    ∃ nh, OctalMove game055033.right h nh ∧ W55 nh - w55 h = -1 ∧ P55 nh = p55 h := by
  by_cases h9 : h ≥ 9
  · refine ⟨[h - 2], OctalMove.take2_1 h rfl (by omega), ?_, ?_⟩
    · have h1 : w55 h = (((h - 7) / 2 : Nat) : Int) := w55_ge_7 (by omega)
      have h2 : w55 (h - 2) = (((h - 2 - 7) / 2 : Nat) : Int) := w55_ge_7 (by omega)
      simp only [W55]; rw [h1, h2]; omega
    · simp [P55, p55_ge_7 (by omega : h ≥ 7), p55_ge_7 (by omega : h - 2 ≥ 7)]
  · have : h = 3 ∨ h = 4 ∨ h = 7 ∨ h = 8 := by
      have : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [c55] at hc
      · simp [c55] at hc
      · simp [c55] at hc
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · simp [c55] at hc
      · simp [c55] at hc
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨[2], OctalMove.take1_1 3 rfl (by omega), by decide, by decide⟩
    · exact ⟨[2], OctalMove.take2_1 4 rfl (by omega), by decide, by decide⟩
    · exact ⟨[6], OctalMove.take1_1 7 rfl (by omega), by decide, by decide⟩
    · exact ⟨[6], OctalMove.take2_1 8 rfl (by omega), by decide, by decide⟩

theorem not_predL55_of_Wm1_Pt {W : Int} {p c : Bool} (hW : W = -1) (hp : p = true) :
    ¬ predL55 W p c := by
  unfold predL55; rw [hW, hp]; simp

theorem not_predL55_of_Wm2 {W : Int} {p c : Bool} (hW : W ≤ -2) :
    ¬ predL55 W p c := by
  unfold predL55; omega

theorem all6_WP {xs : List Nat} (hall : ∀ x ∈ xs, x = 6) :
    W55 xs = -((xs.length : Nat) : Int) ∧ P55 xs = decide (xs.length % 2 = 1) := by
  induction xs with
  | nil => decide
  | cons x ys ih =>
    have hx6 := hall x (List.Mem.head ys)
    subst hx6
    have ⟨hw, hp_⟩ := ih (fun y hy => hall y (List.Mem.tail 6 hy))
    constructor
    · simp [W55, w55, hw]; omega
    · simp [P55, p55, hp_]
      by_cases hmod : ys.length % 2 = 1
      · have h2 : (ys.length + 1) % 2 ≠ 1 := by omega
        simp [hmod, h2]
      · have h2 : (ys.length + 1) % 2 = 1 := by omega
        simp [hmod, h2]

-- Obligation 4: Right completeness
theorem right_complete_55 {M : List Nat} (hp : AllPos M)
    (hR : predR55 (W55 M) (P55 M) (C55 M)) :
    ∃ M', MoveR game055033 M M' ∧ ¬ predL55 (W55 M') (P55 M') (C55 M') := by
  unfold predR55 at hR
  by_cases hWm3 : W55 M ≤ -3
  · rcases exists_neg_of_W55_lt_0 hp (by omega) with ⟨h, hmem, h26⟩
    rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
    rcases h26 with rfl | rfl
    · refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] (OctalMove.take2_0 rfl), ?_⟩
      have ⟨hW', _⟩ := move_WP55 pre post [] 2
      have hdw : W55 [] - w55 2 = 1 := rfl
      exact not_predL55_of_Wm2 (by omega)
    · refine ⟨pre ++ [5] ++ post, Move.mk pre post 6 [5] (OctalMove.take1_1 6 rfl (by omega)), ?_⟩
      have ⟨hW', _⟩ := move_WP55 pre post [5] 6
      have hdw : W55 [5] - w55 6 = 1 := rfl
      exact not_predL55_of_Wm2 (by omega)
  · by_cases hCt : C55 M = true
    · rcases exists_c55_true hCt with ⟨h, hmem, hch⟩
      rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
      rcases right_witness_dw_minus1_55 hch with ⟨nh, hmv, hdw, hdp⟩
      refine ⟨pre ++ nh ++ post, Move.mk pre post h nh hmv, ?_⟩
      have ⟨hW', hP'⟩ := move_WP55 pre post nh h
      rcases hR with hWm1 | ⟨hW0, hPt⟩
      · exact not_predL55_of_Wm2 (by omega)
      · refine not_predL55_of_Wm1_Pt (by omega) ?_
        rw [hP', hdp, hPt]; cases p55 h <;> decide
    · have hCf : C55 M = false := Bool.eq_false_iff.mpr hCt
      by_cases hWm2 : W55 M = -2
      · by_cases h1 : 1 ∈ M
        · rcases exists_split_of_mem h1 with ⟨pre, post, rfl⟩
          refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] (OctalMove.take1_0 rfl), ?_⟩
          have ⟨hW', _⟩ := move_WP55 pre post [] 1
          have hdw : W55 [] - w55 1 = 0 := rfl
          exact not_predL55_of_Wm2 (by omega)
        · by_cases h5 : 5 ∈ M
          · rcases exists_split_of_mem h5 with ⟨pre, post, rfl⟩
            refine ⟨pre ++ [4] ++ post, Move.mk pre post 5 [4] (OctalMove.take1_1 5 rfl (by omega)), ?_⟩
            have ⟨hW', _⟩ := move_WP55 pre post [4] 5
            have hdw : W55 [4] - w55 5 = 0 := rfl
            exact not_predL55_of_Wm2 (by omega)
          · by_cases h2 : 2 ∈ M
            · rcases exists_split_of_mem h2 with ⟨pre, post, rfl⟩
              by_cases hPt : P55 (pre ++ 2 :: post) = true
              · refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] (OctalMove.take2_0 rfl), ?_⟩
                have ⟨hW', hP'⟩ := move_WP55 pre post [] 2
                have hdw : W55 [] - w55 2 = 1 := rfl
                refine not_predL55_of_Wm1_Pt (by omega) ?_
                rw [hP', hPt]; decide
              · have hPf : P55 (pre ++ 2 :: post) = false := Bool.eq_false_iff.mpr hPt
                refine ⟨pre ++ [1] ++ post, Move.mk pre post 2 [1] (OctalMove.take1_1 2 rfl (by omega)), ?_⟩
                have ⟨hW', hP'⟩ := move_WP55 pre post [1] 2
                have hdw : W55 [1] - w55 2 = 1 := rfl
                refine not_predL55_of_Wm1_Pt (by omega) ?_
                rw [hP', hPf]; decide
            · rcases exists_neg_of_W55_lt_0 hp (by omega) with ⟨h, hmem, h26⟩
              have hh6 : h = 6 := by rcases h26 with rfl | rfl; exact False.elim (h2 hmem); rfl
              subst hh6
              rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
              have hall6 : ∀ x ∈ pre ++ 6 :: post, x = 6 := by
                intro x hx
                have hpos := hp x hx
                have hcx0 : c55 x = false := by
                  cases h' : c55 x
                  · rfl
                  · have := C55_true_of_mem hx h'; rw [hCf] at this; cases this
                by_cases hx7 : x ≥ 7
                · have := c55_ge_7 hx7; rw [hcx0] at this; cases this
                · have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
                  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact False.elim (h1 hx)
                  · exact False.elim (h2 hx)
                  · simp [c55] at hcx0
                  · simp [c55] at hcx0
                  · exact False.elim (h5 hx)
                  · rfl
              have ⟨hWlen, hPlen⟩ := all6_WP hall6
              have hlen2 : (pre ++ 6 :: post).length = 2 := by rw [hWm2] at hWlen; omega
              have hPf : P55 (pre ++ 6 :: post) = false := by rw [hPlen, hlen2]; decide
              refine ⟨pre ++ [5] ++ post, Move.mk pre post 6 [5] (OctalMove.take1_1 6 rfl (by omega)), ?_⟩
              have ⟨hW', hP'⟩ := move_WP55 pre post [5] 6
              have hdw : W55 [5] - w55 6 = 1 := rfl
              refine not_predL55_of_Wm1_Pt (by omega) ?_
              rw [hP', hPf]; decide
      · by_cases hWm1 : W55 M = -1
        · rcases exists_neg_of_W55_lt_0 hp (by omega) with ⟨h, hmem, h26⟩
          rcases exists_split_of_mem hmem with ⟨pre, post, rfl⟩
          have hCpre : C55 pre = false := by simp [C55_append, C55] at hCf; exact hCf.1
          have hCpost : C55 post = false := by simp [C55_append, C55] at hCf; exact hCf.2.2
          rcases h26 with rfl | rfl
          · by_cases hPt : P55 (pre ++ 2 :: post) = true
            · refine ⟨pre ++ [1] ++ post, Move.mk pre post 2 [1] (OctalMove.take1_1 2 rfl (by omega)), ?_⟩
              have ⟨hW', hP'⟩ := move_WP55 pre post [1] 2
              have hC' : C55 (pre ++ [1] ++ post) = false := by simp [C55_append, C55, c55, hCpre, hCpost]
              unfold predL55; rw [hW', hP', hC', hWm1, hPt]; decide
            · have hPf : P55 (pre ++ 2 :: post) = false := Bool.eq_false_iff.mpr hPt
              refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] (OctalMove.take2_0 rfl), ?_⟩
              have ⟨hW', hP'⟩ := move_WP55 pre post [] 2
              have hC' : C55 (pre ++ [] ++ post) = false := by simp [C55_append, hCpre, hCpost]
              unfold predL55; rw [hW', hP', hC', hWm1, hPf]; decide
          · by_cases hPt : P55 (pre ++ 6 :: post) = true
            · refine ⟨pre ++ [5] ++ post, Move.mk pre post 6 [5] (OctalMove.take1_1 6 rfl (by omega)), ?_⟩
              have ⟨hW', hP'⟩ := move_WP55 pre post [5] 6
              have hC' : C55 (pre ++ [5] ++ post) = false := by simp [C55_append, C55, c55, hCpre, hCpost]
              unfold predL55; rw [hW', hP', hC', hWm1, hPt]; decide
            · have hPf : P55 (pre ++ 6 :: post) = false := Bool.eq_false_iff.mpr hPt
              have hPrest : P55 (pre ++ post) = true := by
                simp [P55_append, P55, p55] at hPf ⊢
                cases h1 : P55 pre <;> cases h2 : P55 post <;> rw [h1, h2] at hPf <;> simp at hPf ⊢
              rcases exists_p55_true hPrest with ⟨x, hxmem, hxpt⟩
              have hWrest : W55 (pre ++ post) = 0 := by simp [W55_append, W55, w55] at hWm1 ⊢; omega
              have hprest : AllPos (pre ++ post) := by
                rw [allPos_append, allPos_cons] at hp; rw [allPos_append]; exact ⟨hp.1, hp.2.2⟩
              have hCrest : C55 (pre ++ post) = false := by simp [C55_append, hCpre, hCpost]
              have hwx0 := all_w55_eq_0_of_W55_eq_0_and_le_0 hWrest (w55_nonpos_all_of_C55_false hCrest) x hxmem
              have hx1 : x = 1 := by
                have hxp := hprest x hxmem
                have hcx0 : c55 x = false := by
                  cases h' : c55 x
                  · rfl
                  · have := C55_true_of_mem hxmem h'; rw [hCrest] at this; cases this
                by_cases hx7 : x ≥ 7
                · have := c55_ge_7 hx7; rw [hcx0] at this; cases this
                · have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
                  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
                  · rfl
                  · simp [w55] at hwx0
                  · simp [c55] at hcx0
                  · simp [c55] at hcx0
                  · simp [p55] at hxpt
                  · simp [w55] at hwx0
              subst hx1
              have h1M : 1 ∈ pre ++ 6 :: post := by
                cases List.mem_append.mp hxmem with
                | inl a => exact List.mem_append_left (6 :: post) a
                | inr b => exact List.mem_append_right pre (List.Mem.tail 6 b)
              rcases exists_split_of_mem h1M with ⟨pre2, post2, heq⟩
              rw [heq] at hWm1 hPf ⊢
              refine ⟨pre2 ++ [] ++ post2, Move.mk pre2 post2 1 [] (OctalMove.take1_0 rfl), ?_⟩
              have ⟨hW', hP'⟩ := move_WP55 pre2 post2 [] 1
              have hdw : W55 [] - w55 1 = 0 := rfl
              refine not_predL55_of_Wm1_Pt (by omega) ?_
              rw [hP', hPf]; decide
        · have hW0 : W55 M = 0 := by rcases hR with h1 | ⟨h2, _⟩ <;> omega
          have hPt : P55 M = true := by rcases hR with h1 | ⟨_, h2⟩; omega; exact h2
          rcases exists_p55_true hPt with ⟨x, hxmem, hxpt⟩
          have hwx0 := all_w55_eq_0_of_W55_eq_0_and_le_0 hW0 (w55_nonpos_all_of_C55_false hCf) x hxmem
          have hx1 : x = 1 := by
            have hxp := hp x hxmem
            have hcx0 : c55 x = false := by
              cases h' : c55 x
              · rfl
              · have := C55_true_of_mem hxmem h'; rw [hCf] at this; cases this
            by_cases hx7 : x ≥ 7
            · have := c55_ge_7 hx7; rw [hcx0] at this; cases this
            · have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl
              · rfl
              · simp [w55] at hwx0
              · simp [c55] at hcx0
              · simp [c55] at hcx0
              · simp [p55] at hxpt
              · simp [w55] at hwx0
          subst hx1
          rcases exists_split_of_mem hxmem with ⟨pre, post, rfl⟩
          have hCpre : C55 pre = false := by simp [C55_append, C55] at hCf; exact hCf.1
          have hCpost : C55 post = false := by simp [C55_append, C55] at hCf; exact hCf.2.2
          refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] (OctalMove.take1_0 rfl), ?_⟩
          have ⟨hW', hP'⟩ := move_WP55 pre post [] 1
          have hC' : C55 (pre ++ [] ++ post) = false := by simp [C55_append, hCpre, hCpost]
          unfold predL55; rw [hW', hP', hC', hW0, hPt]; decide

-- Main induction for Theorem 1 (0.55:0.33)
theorem wins_iff_055_033_aux : ∀ (n : Nat) (M : List Nat),
    totalTokens M ≤ n → AllPos M →
    (WinsL game055033 M ↔ predL55 (W55 M) (P55 M) (C55 M)) ∧
    (WinsR game055033 M ↔ predR55 (W55 M) (P55 M) (C55 M)) := by
  intro n
  induction n with
  | zero =>
    intro M htot hp
    cases M with
    | nil =>
      constructor
      · constructor
        · intro hl; rw [winsL_iff] at hl; rcases hl with ⟨M', hm, _⟩; have := move_decreases hm; simp [totalTokens] at this
        · intro hpl; unfold predL55 at hpl; simp [W55, P55, C55] at hpl
      · constructor
        · intro hr; rw [winsR_iff] at hr; rcases hr with ⟨M', hm, _⟩; have := move_decreases hm; simp [totalTokens] at this
        · intro hpr; unfold predR55 at hpr; simp [W55, P55] at hpr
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
          have hR' := left_sound_55 hp hnotL hm
          exact hnotR' ((ih M' hlt hp').2.mpr hR')
      · intro hL
        rcases left_complete_55 hp hL with ⟨M', hm, hnotR'⟩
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
          have hL' := right_sound_55 hp hnotR hm
          exact hnotL' ((ih M' hlt hp').1.mpr hL')
      · intro hR
        rcases right_complete_55 hp hR with ⟨M', hm, hnotL'⟩
        rw [winsR_iff]
        have hlt : totalTokens M' ≤ k := by have := move_decreases hm; omega
        have hp' := move_allPos hp hm
        exact ⟨M', hm, fun hl => hnotL' ((ih M' hlt hp').1.mp hl)⟩

/-- **Theorem 1**: Unconditional one-counter SPA classification for `0.55:0.33`. -/
theorem thm_055_033 (M : List Nat) (hp : AllPos M) :
    HasOutcome game055033 M (classify55 (W55 M) (P55 M) (C55 M)) := by
  have ⟨hL, hR⟩ := wins_iff_055_033_aux (totalTokens M) M (Nat.le_refl _) hp
  exact classify55_iff_preds game055033 M (W55 M) (P55 M) (C55 M) hL hR

/-- **Corollary 1a**: Heap `5` is an invisible `P`-heap in `0.55:0.33` (`[5] = 0`). -/
theorem p_heap_invisible_055_033 (M : List Nat) (hp : AllPos M) :
    ∀ o, HasOutcome game055033 (5 :: M) o ↔ HasOutcome game055033 M o := by
  intro o
  have hp5 : AllPos (5 :: M) := allPos_cons.mpr ⟨by omega, hp⟩
  have h1 := thm_055_033 (5 :: M) hp5
  have h2 := thm_055_033 M hp
  have heq : classify55 (W55 (5 :: M)) (P55 (5 :: M)) (C55 (5 :: M)) =
             classify55 (W55 M) (P55 M) (C55 M) := by
    simp [W55, P55, C55, w55, p55, c55]
  rw [heq] at h1
  constructor
  · intro ho; rw [hasOutcome_unique ho h1]; exact h2
  · intro ho; rw [hasOutcome_unique ho h2]; exact h1

/-- **Corollary 1b**: `h = 6` is the unique single-heap `R`-position in `0.55:0.33`. -/
theorem unique_single_heap_R_055_033 :
    HasOutcome game055033 [6] Outcome.R ∧
    ∀ h : Nat, h ≥ 1 → h ≠ 6 → ¬ HasOutcome game055033 [h] Outcome.R := by
  constructor
  · have h := thm_055_033 [6] (allPos_cons.mpr ⟨by omega, allPos_nil⟩)
    simpa [W55, P55, C55, w55, p55, c55, classify55] using h
  · intro h hh hne6 hR
    have h1 := thm_055_033 [h] (allPos_cons.mpr ⟨hh, allPos_nil⟩)
    have hEq := hasOutcome_unique hR h1
    by_cases h7 : h ≥ 7
    · have : W55 [h] ≥ 0 := by simp [W55, w55_ge_7 h7]; omega
      have hne : classify55 (W55 [h]) (P55 [h]) (C55 [h]) ≠ Outcome.R := by
        unfold classify55
        split <;> try decide
        split
        · split <;> try decide
          split <;> decide
        · omega
      exact hne hEq.symm
    · have : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;>
        simp [W55, P55, C55, w55, p55, c55, classify55] at hEq

end Octal33SPA
