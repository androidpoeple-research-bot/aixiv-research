import PartizanOctal.Core
import PartizanOctal.SPA

namespace PartizanOctal

/-! ## Concrete Game Definitions (all 6 games) -/

def game_045_022 : PartizanGame := ⟨⟨4, 5⟩, ⟨2, 2⟩⟩
def game_045_023 : PartizanGame := ⟨⟨4, 5⟩, ⟨2, 3⟩⟩
def game_047_022 : PartizanGame := ⟨⟨4, 7⟩, ⟨2, 2⟩⟩
def game_047_023 : PartizanGame := ⟨⟨4, 7⟩, ⟨2, 3⟩⟩
def game_057_033 : PartizanGame := ⟨⟨5, 7⟩, ⟨3, 3⟩⟩
def game_057_031 : PartizanGame := ⟨⟨5, 7⟩, ⟨3, 1⟩⟩

/-! ## Concrete SPA Specifications (Families I, II, III) -/

/-- Family I: Unshifted slope-1/2 (`0.45:0.22`, `0.45:0.23`, `0.47:0.22`, `0.47:0.23`). -/
def specFam1 : SPASpec where
  isBig  h := decide (h ≥ 4)
  isPar  h := decide (h = 2)
  isQ    h := decide (h = 3)
  weight h := if h ≥ 4 then (h - 4) / 2 else 0
  weight_zero_of_not_big := by
    intro h hb
    simp at hb
    simp [Nat.not_le_of_lt hb]

/-- Family II: Shifted slope-1/2 (`0.57:0.33`). -/
def specFam2 : SPASpec where
  isBig  h := decide (h ≥ 3)
  isPar  h := decide (h = 1)
  isQ    h := decide (h = 2)
  weight h := if h ≥ 3 then (h - 3) / 2 else 0
  weight_zero_of_not_big := by
    intro h hb
    simp at hb
    simp [Nat.not_le_of_lt hb]

/-- Family III: Shifted slope-1 (`0.57:0.31`). -/
def specFam3 : SPASpec where
  isBig  h := decide (h ≥ 3)
  isPar  h := decide (h = 1)
  isQ    h := decide (h = 2)
  weight h := if h ≥ 3 then h - 3 else 0
  weight_zero_of_not_big := by
    intro h hb
    simp at hb
    simp [Nat.not_le_of_lt hb]

/-! ## Generic Helper Lemmas for Local Move Deltas -/

/-- Express `W` after replacing `h` by `nh` using abstract delta numbers `ds, dq, dp`,
    keeping `spec` completely opaque for `omega`. -/
private theorem W_replace_delta (spec : SPASpec) (pre post : List Nat) (h : Nat) (nh : List Nat)
    (s_old s_new q_old q_new p_old p_new : Nat)
    (hs1 : spec.weight h = s_old) (hs2 : sSum spec nh = s_new)
    (hq1 : (if spec.isQ h then 1 else 0) = q_old) (hq2 : qCount spec nh = q_new)
    (hp1 : (if spec.isPar h then 1 else 0) = p_old) (hp2 : countBool spec.isPar nh = p_new) :
    W spec (pre ++ nh ++ post) =
      W spec (pre ++ h :: post) + ((s_new : Int) - (s_old : Int)) -
        ((q_new : Int) - (q_old : Int)) -
        (((par spec (pre ++ h :: post) + p_new + p_old) % 2 : Nat) : Int) +
        (par spec (pre ++ h :: post) : Int) := by
  have hs := sSum_replace spec pre post h nh
  have hq := qCount_replace spec pre post h nh
  have hp := par_replace spec pre post h nh
  rw [hs1, hs2] at hs
  rw [hq2] at hq
  rw [hp1, hp2] at hp
  have hqi : (if spec.isQ h then (1 : Int) else 0) = (q_old : Int) := by
    cases hq0 : spec.isQ h <;> simp [hq0] at hq1 ⊢ <;> omega
  rw [hqi] at hq
  unfold W
  omega

private theorem par_replace_delta (spec : SPASpec) (pre post : List Nat) (h : Nat) (nh : List Nat)
    (p_old p_new : Nat)
    (hp1 : (if spec.isPar h then 1 else 0) = p_old) (hp2 : countBool spec.isPar nh = p_new) :
    par spec (pre ++ nh ++ post) = (par spec (pre ++ h :: post) + p_new + p_old) % 2 := by
  rw [par_replace, hp1, hp2]

private theorem qCount_replace_delta (spec : SPASpec) (pre post : List Nat) (h : Nat) (nh : List Nat)
    (q_old q_new : Nat)
    (hq1 : (if spec.isQ h then 1 else 0) = q_old) (hq2 : qCount spec nh = q_new) :
    (qCount spec (pre ++ nh ++ post) : Int) =
      (qCount spec (pre ++ h :: post) : Int) + (q_new : Int) - (q_old : Int) := by
  have hq := qCount_replace spec pre post h nh
  have hqi : (if spec.isQ h then (1 : Int) else 0) = (q_old : Int) := by
    cases hq0 : spec.isQ h <;> simp [hq0] at hq1 ⊢ <;> omega
  rw [hq2, hqi] at hq
  exact hq

private theorem hasBig_after_singleton_neg (spec : SPASpec) (pre post : List Nat) (h x : Nat)
    (hnb : ¬ hasBig spec (pre ++ h :: post)) (hx : spec.isBig x = false) :
    ¬ hasBig spec (pre ++ [x] ++ post) := by
  intro hbig
  rw [hasBig_replace_iff spec pre post h [x]] at hbig
  rcases hbig with ⟨y, hy, hyb⟩ | ⟨y, hy, hyb⟩ | ⟨y, hy, hyb⟩
  · exact hnb ⟨y, List.mem_append_left _ hy, hyb⟩
  · cases hy with
    | head => rw [hx] at hyb; cases hyb
    | tail _ ht => cases ht
  · exact hnb ⟨y, List.mem_append_right _ (List.Mem.tail _ hy), hyb⟩

private theorem hasBig_after_nil_neg (spec : SPASpec) (pre post : List Nat) (h : Nat)
    (hnb : ¬ hasBig spec (pre ++ h :: post)) :
    ¬ hasBig spec (pre ++ [] ++ post) := by
  intro hbig
  rw [hasBig_replace_iff spec pre post h []] at hbig
  rcases hbig with ⟨y, hy, hyb⟩ | ⟨y, hy, hyb⟩ | ⟨y, hy, hyb⟩
  · exact hnb ⟨y, List.mem_append_left _ hy, hyb⟩
  · cases hy
  · exact hnb ⟨y, List.mem_append_right _ (List.Mem.tail _ hy), hyb⟩

private theorem not_spaLWin_of_no_features {spec : SPASpec} {M : List Nat}
    (hnl : ¬ spaLWin spec M) (hw : ¬ W spec M ≤ -2) :
    ¬ hasBig spec M ∧ par spec M = 0 ∧ qCount spec M = 0 := by
  unfold spaLWin at hnl
  have hp01 := par_eq_zero_or_one spec M
  by_cases hb : hasBig spec M
  · exact False.elim (hnl ⟨Or.inl hb, by omega⟩)
  · by_cases hp1 : par spec M = 1
    · exact False.elim (hnl ⟨Or.inr (Or.inl hp1), by omega⟩)
    · by_cases hq : qCount spec M > 0
      · exact False.elim (hnl ⟨Or.inr (Or.inr hq), by omega⟩)
      · exact ⟨hb, by omega, by omega⟩

private theorem move_045_to_047 {M M' : List Nat} (hm : Move ⟨4, 5⟩ M M') :
    Move ⟨4, 7⟩ M M' := by
  cases hm with
  | mk pre post h nh hmv =>
    refine Move.mk pre post h nh ?_
    cases hmv with
    | take1_0 b => cases b
    | take1_1 _ b _ => cases b
    | take1_2 _ a b bt ha hb heq => exact HeapMove.take1_2 _ a b bt ha hb heq
    | take2_0 _ => exact HeapMove.take2_0 rfl
    | take2_1 _ b _ => cases b
    | take2_2 _ a b _ ha hb heq => exact HeapMove.take2_2 _ a b rfl ha hb heq

private theorem move_022_to_023 {M M' : List Nat} (hm : Move ⟨2, 2⟩ M M') :
    Move ⟨2, 3⟩ M M' := by
  cases hm with
  | mk pre post h nh hmv =>
    refine Move.mk pre post h nh ?_
    cases hmv with
    | take1_0 b => cases b
    | take1_1 _ _ hh => exact HeapMove.take1_1 _ rfl hh
    | take1_2 _ _ _ b _ _ _ => cases b
    | take2_0 b => cases b
    | take2_1 _ _ hh => exact HeapMove.take2_1 _ rfl hh
    | take2_2 _ _ _ b _ _ _ => cases b

/-! ## Local Delta Specializations -/

private theorem W_fam1_nil (pre post : List Nat) (h : Nat) :
    W specFam1 (pre ++ [] ++ post) =
      W specFam1 (pre ++ h :: post) - ((if h ≥ 4 then (h - 4) / 2 else 0 : Nat) : Int) +
        ((if h = 3 then 1 else 0 : Nat) : Int) -
        (((par specFam1 (pre ++ h :: post) + (if h = 2 then 1 else 0)) % 2 : Nat) : Int) +
        (par specFam1 (pre ++ h :: post) : Int) := by
  have := W_replace_delta specFam1 pre post h []
    (if h ≥ 4 then (h - 4) / 2 else 0) 0
    (if h = 3 then 1 else 0) 0
    (if h = 2 then 1 else 0) 0
    rfl rfl (by simp [specFam1]) rfl (by simp [specFam1]) rfl
  omega

private theorem W_fam1_one (pre post : List Nat) (h x : Nat) :
    W specFam1 (pre ++ [x] ++ post) =
      W specFam1 (pre ++ h :: post) +
        (((if x ≥ 4 then (x - 4) / 2 else 0 : Nat) : Int) -
         ((if h ≥ 4 then (h - 4) / 2 else 0 : Nat) : Int)) -
        (((if x = 3 then 1 else 0 : Nat) : Int) -
         ((if h = 3 then 1 else 0 : Nat) : Int)) -
        (((par specFam1 (pre ++ h :: post) + (if x = 2 then 1 else 0) +
           (if h = 2 then 1 else 0)) % 2 : Nat) : Int) +
        (par specFam1 (pre ++ h :: post) : Int) := by
  exact W_replace_delta specFam1 pre post h [x]
    (if h ≥ 4 then (h - 4) / 2 else 0) (if x ≥ 4 then (x - 4) / 2 else 0)
    (if h = 3 then 1 else 0) (if x = 3 then 1 else 0)
    (if h = 2 then 1 else 0) (if x = 2 then 1 else 0)
    rfl (by simp [sSum, sumNat, specFam1])
    (by simp [specFam1]) (by simp [qCount, countBool, specFam1])
    (by simp [specFam1]) (by simp [countBool, specFam1])

private theorem W_fam1_two (pre post : List Nat) (h a b : Nat) :
    W specFam1 (pre ++ [a, b] ++ post) =
      W specFam1 (pre ++ h :: post) +
        (((if a ≥ 4 then (a - 4) / 2 else 0 : Nat) : Int) +
         ((if b ≥ 4 then (b - 4) / 2 else 0 : Nat) : Int) -
         ((if h ≥ 4 then (h - 4) / 2 else 0 : Nat) : Int)) -
        (((if a = 3 then 1 else 0 : Nat) : Int) +
         ((if b = 3 then 1 else 0 : Nat) : Int) -
         ((if h = 3 then 1 else 0 : Nat) : Int)) -
        (((par specFam1 (pre ++ h :: post) +
           ((if a = 2 then 1 else 0) + (if b = 2 then 1 else 0)) +
           (if h = 2 then 1 else 0)) % 2 : Nat) : Int) +
        (par specFam1 (pre ++ h :: post) : Int) := by
  have := W_replace_delta specFam1 pre post h [a, b]
    (if h ≥ 4 then (h - 4) / 2 else 0)
    ((if a ≥ 4 then (a - 4) / 2 else 0) + (if b ≥ 4 then (b - 4) / 2 else 0))
    (if h = 3 then 1 else 0)
    ((if a = 3 then 1 else 0) + (if b = 3 then 1 else 0))
    (if h = 2 then 1 else 0)
    ((if a = 2 then 1 else 0) + (if b = 2 then 1 else 0))
    rfl (by simp [sSum, sumNat, specFam1])
    (by simp [specFam1]) (by simp [qCount, countBool, specFam1])
    (by simp [specFam1]) (by simp [countBool, specFam1])
  omega

private theorem W_fam2_nil (pre post : List Nat) (h : Nat) :
    W specFam2 (pre ++ [] ++ post) =
      W specFam2 (pre ++ h :: post) - ((if h ≥ 3 then (h - 3) / 2 else 0 : Nat) : Int) +
        ((if h = 2 then 1 else 0 : Nat) : Int) -
        (((par specFam2 (pre ++ h :: post) + (if h = 1 then 1 else 0)) % 2 : Nat) : Int) +
        (par specFam2 (pre ++ h :: post) : Int) := by
  have := W_replace_delta specFam2 pre post h []
    (if h ≥ 3 then (h - 3) / 2 else 0) 0
    (if h = 2 then 1 else 0) 0
    (if h = 1 then 1 else 0) 0
    rfl rfl (by simp [specFam2]) rfl (by simp [specFam2]) rfl
  omega

private theorem W_fam2_one (pre post : List Nat) (h x : Nat) :
    W specFam2 (pre ++ [x] ++ post) =
      W specFam2 (pre ++ h :: post) +
        (((if x ≥ 3 then (x - 3) / 2 else 0 : Nat) : Int) -
         ((if h ≥ 3 then (h - 3) / 2 else 0 : Nat) : Int)) -
        (((if x = 2 then 1 else 0 : Nat) : Int) -
         ((if h = 2 then 1 else 0 : Nat) : Int)) -
        (((par specFam2 (pre ++ h :: post) + (if x = 1 then 1 else 0) +
           (if h = 1 then 1 else 0)) % 2 : Nat) : Int) +
        (par specFam2 (pre ++ h :: post) : Int) := by
  exact W_replace_delta specFam2 pre post h [x]
    (if h ≥ 3 then (h - 3) / 2 else 0) (if x ≥ 3 then (x - 3) / 2 else 0)
    (if h = 2 then 1 else 0) (if x = 2 then 1 else 0)
    (if h = 1 then 1 else 0) (if x = 1 then 1 else 0)
    rfl (by simp [sSum, sumNat, specFam2])
    (by simp [specFam2]) (by simp [qCount, countBool, specFam2])
    (by simp [specFam2]) (by simp [countBool, specFam2])

private theorem W_fam2_two (pre post : List Nat) (h a b : Nat) :
    W specFam2 (pre ++ [a, b] ++ post) =
      W specFam2 (pre ++ h :: post) +
        (((if a ≥ 3 then (a - 3) / 2 else 0 : Nat) : Int) +
         ((if b ≥ 3 then (b - 3) / 2 else 0 : Nat) : Int) -
         ((if h ≥ 3 then (h - 3) / 2 else 0 : Nat) : Int)) -
        (((if a = 2 then 1 else 0 : Nat) : Int) +
         ((if b = 2 then 1 else 0 : Nat) : Int) -
         ((if h = 2 then 1 else 0 : Nat) : Int)) -
        (((par specFam2 (pre ++ h :: post) +
           ((if a = 1 then 1 else 0) + (if b = 1 then 1 else 0)) +
           (if h = 1 then 1 else 0)) % 2 : Nat) : Int) +
        (par specFam2 (pre ++ h :: post) : Int) := by
  have := W_replace_delta specFam2 pre post h [a, b]
    (if h ≥ 3 then (h - 3) / 2 else 0)
    ((if a ≥ 3 then (a - 3) / 2 else 0) + (if b ≥ 3 then (b - 3) / 2 else 0))
    (if h = 2 then 1 else 0)
    ((if a = 2 then 1 else 0) + (if b = 2 then 1 else 0))
    (if h = 1 then 1 else 0)
    ((if a = 1 then 1 else 0) + (if b = 1 then 1 else 0))
    rfl (by simp [sSum, sumNat, specFam2])
    (by simp [specFam2]) (by simp [qCount, countBool, specFam2])
    (by simp [specFam2]) (by simp [countBool, specFam2])
  omega

private theorem W_fam3_nil (pre post : List Nat) (h : Nat) :
    W specFam3 (pre ++ [] ++ post) =
      W specFam3 (pre ++ h :: post) - ((if h ≥ 3 then h - 3 else 0 : Nat) : Int) +
        ((if h = 2 then 1 else 0 : Nat) : Int) -
        (((par specFam3 (pre ++ h :: post) + (if h = 1 then 1 else 0)) % 2 : Nat) : Int) +
        (par specFam3 (pre ++ h :: post) : Int) := by
  have := W_replace_delta specFam3 pre post h []
    (if h ≥ 3 then h - 3 else 0) 0
    (if h = 2 then 1 else 0) 0
    (if h = 1 then 1 else 0) 0
    rfl rfl (by simp [specFam3]) rfl (by simp [specFam3]) rfl
  omega

private theorem W_fam3_one (pre post : List Nat) (h x : Nat) :
    W specFam3 (pre ++ [x] ++ post) =
      W specFam3 (pre ++ h :: post) +
        (((if x ≥ 3 then x - 3 else 0 : Nat) : Int) -
         ((if h ≥ 3 then h - 3 else 0 : Nat) : Int)) -
        (((if x = 2 then 1 else 0 : Nat) : Int) -
         ((if h = 2 then 1 else 0 : Nat) : Int)) -
        (((par specFam3 (pre ++ h :: post) + (if x = 1 then 1 else 0) +
           (if h = 1 then 1 else 0)) % 2 : Nat) : Int) +
        (par specFam3 (pre ++ h :: post) : Int) := by
  exact W_replace_delta specFam3 pre post h [x]
    (if h ≥ 3 then h - 3 else 0) (if x ≥ 3 then x - 3 else 0)
    (if h = 2 then 1 else 0) (if x = 2 then 1 else 0)
    (if h = 1 then 1 else 0) (if x = 1 then 1 else 0)
    rfl (by simp [sSum, sumNat, specFam3])
    (by simp [specFam3]) (by simp [qCount, countBool, specFam3])
    (by simp [specFam3]) (by simp [countBool, specFam3])

private theorem W_fam3_two (pre post : List Nat) (h a b : Nat) :
    W specFam3 (pre ++ [a, b] ++ post) =
      W specFam3 (pre ++ h :: post) +
        (((if a ≥ 3 then a - 3 else 0 : Nat) : Int) +
         ((if b ≥ 3 then b - 3 else 0 : Nat) : Int) -
         ((if h ≥ 3 then h - 3 else 0 : Nat) : Int)) -
        (((if a = 2 then 1 else 0 : Nat) : Int) +
         ((if b = 2 then 1 else 0 : Nat) : Int) -
         ((if h = 2 then 1 else 0 : Nat) : Int)) -
        (((par specFam3 (pre ++ h :: post) +
           ((if a = 1 then 1 else 0) + (if b = 1 then 1 else 0)) +
           (if h = 1 then 1 else 0)) % 2 : Nat) : Int) +
        (par specFam3 (pre ++ h :: post) : Int) := by
  exact W_replace_delta specFam3 pre post h [a, b]
    (if h ≥ 3 then h - 3 else 0)
    ((if a ≥ 3 then a - 3 else 0) + (if b ≥ 3 then b - 3 else 0))
    (if h = 2 then 1 else 0)
    ((if a = 2 then 1 else 0) + (if b = 2 then 1 else 0))
    (if h = 1 then 1 else 0)
    ((if a = 1 then 1 else 0) + (if b = 1 then 1 else 0))
    rfl (by simp [sSum, sumNat, specFam3])
    (by simp [specFam3]) (by simp [qCount, countBool, specFam3])
    (by simp [specFam3]) (by simp [countBool, specFam3])


local macro "somega" : tactic => `(tactic| (
  try simp only [ge_iff_le, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv,
    ite_true, ite_false] at *
  first
  | omega
  | (repeat' (first | (split at hwr) | omega))
  | (repeat' (first | (split at hpr) | omega))
  | (repeat' (first | (split at *) | omega))))


private theorem f1_delta_two (p a b h : Nat) (hp : p = 0 ∨ p = 1) (ha : a ≥ 1) (hb : b ≥ 1)
    (hh : a + b + 1 ≤ h) :
    (((if a ≥ 4 then (a - 4) / 2 else 0 : Nat) : Int) +
     ((if b ≥ 4 then (b - 4) / 2 else 0 : Nat) : Int) -
     ((if h ≥ 4 then (h - 4) / 2 else 0 : Nat) : Int)) -
    (((if a = 3 then 1 else 0 : Nat) : Int) +
     ((if b = 3 then 1 else 0 : Nat) : Int) -
     ((if h = 3 then 1 else 0 : Nat) : Int)) -
    (((p + ((if a = 2 then 1 else 0) + (if b = 2 then 1 else 0)) + (if h = 2 then 1 else 0)) % 2 : Nat) : Int) +
    (p : Int) ≤ 1 := by
  have f1_le_half : ∀ x : Nat, ((if x ≥ 4 then (x - 4) / 2 else 0 : Nat) : Int) - ((if x = 3 then 1 else 0 : Nat) : Int) ≤ 0 ∨ x ≥ 4 := by
    intro x; by_cases hx : x ≥ 4
    · exact Or.inr hx
    · left; by_cases hx3 : x = 3 <;> simp [hx, hx3]
  have ha4 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a ≥ 4 := by omega
  have hb4 : b = 1 ∨ b = 2 ∨ b = 3 ∨ b ≥ 4 := by omega
  have hh4 : h = 3 ∨ h = 4 ∨ h = 5 ∨ h ≥ 6 := by omega
  rcases hp with rfl | rfl <;>
    rcases ha4 with rfl | rfl | rfl | ha4 <;>
    rcases hb4 with rfl | rfl | rfl | hb4 <;>
    rcases hh4 with rfl | rfl | rfl | hh4 <;>
    (try omega) <;>
    (simp only [ge_iff_le, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, ite_true, ite_false];
     try simp only [ite_eq_left (show 4 ≤ a by omega), ite_eq_right (show a ≠ 3 by omega), ite_eq_right (show a ≠ 2 by omega)];
     try simp only [ite_eq_left (show 4 ≤ b by omega), ite_eq_right (show b ≠ 3 by omega), ite_eq_right (show b ≠ 2 by omega)];
     try simp only [ite_eq_left (show 4 ≤ h by omega), ite_eq_right (show h ≠ 3 by omega), ite_eq_right (show h ≠ 2 by omega)];
     omega)

private theorem f1_delta_sub2 (p h : Nat) (hp : p = 0 ∨ p = 1) (hh : h ≥ 3) :
    (((if h - 2 ≥ 4 then (h - 2 - 4) / 2 else 0 : Nat) : Int) -
     ((if h ≥ 4 then (h - 4) / 2 else 0 : Nat) : Int)) -
    (((if h - 2 = 3 then 1 else 0 : Nat) : Int) -
     ((if h = 3 then 1 else 0 : Nat) : Int)) -
    (((p + (if h - 2 = 2 then 1 else 0) + (if h = 2 then 1 else 0)) % 2 : Nat) : Int) +
    (p : Int) ≤ 1 := by
  have h6 : h = 3 ∨ h = 4 ∨ h = 5 ∨ h ≥ 6 := by omega
  rcases hp with rfl | rfl <;> rcases h6 with rfl | rfl | rfl | h6
  all_goals
    simp only [ge_iff_le, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, ite_true, ite_false]
    try simp only [ite_eq_left (show 4 ≤ h - 2 by omega), ite_eq_left (show 4 ≤ h by omega),
                   ite_eq_right (show h - 2 ≠ 3 by omega), ite_eq_right (show h ≠ 3 by omega),
                   ite_eq_right (show h - 2 ≠ 2 by omega), ite_eq_right (show h ≠ 2 by omega)]
    omega

private theorem f1_delta_sub1_ge (p h : Nat) (hp : p = 0 ∨ p = 1) (hh : h ≥ 5) :
    (((if h - 1 ≥ 4 then (h - 1 - 4) / 2 else 0 : Nat) : Int) -
     ((if h ≥ 4 then (h - 4) / 2 else 0 : Nat) : Int)) -
    (((if h - 1 = 3 then 1 else 0 : Nat) : Int) -
     ((if h = 3 then 1 else 0 : Nat) : Int)) -
    (((p + (if h - 1 = 2 then 1 else 0) + (if h = 2 then 1 else 0)) % 2 : Nat) : Int) +
    (p : Int) ≥ -1 := by
  simp [show h - 1 ≥ 4 by omega, show h ≥ 4 by omega, show h - 1 ≠ 3 by omega,
        show h ≠ 3 by omega, show h - 1 ≠ 2 by omega, show h ≠ 2 by omega]
  rcases hp with rfl | rfl <;> omega

private theorem f1_delta_sub2_ge (p h : Nat) (hp : p = 0 ∨ p = 1) (hh : h ≥ 6) :
    (((if h - 2 ≥ 4 then (h - 2 - 4) / 2 else 0 : Nat) : Int) -
     ((if h ≥ 4 then (h - 4) / 2 else 0 : Nat) : Int)) -
    (((if h - 2 = 3 then 1 else 0 : Nat) : Int) -
     ((if h = 3 then 1 else 0 : Nat) : Int)) -
    (((p + (if h - 2 = 2 then 1 else 0) + (if h = 2 then 1 else 0)) % 2 : Nat) : Int) +
    (p : Int) ≥ -1 := by
  simp [show h - 2 ≥ 4 by omega, show h ≥ 4 by omega, show h - 2 ≠ 3 by omega,
        show h ≠ 3 by omega, show h - 2 ≠ 2 by omega, show h ≠ 2 by omega]
  rcases hp with rfl | rfl <;> omega

private theorem f1_delta_sub2_le0 (p h : Nat) (hp : p = 0 ∨ p = 1) (hh : h ≥ 5) :
    (((if h - 2 ≥ 4 then (h - 2 - 4) / 2 else 0 : Nat) : Int) -
     ((if h ≥ 4 then (h - 4) / 2 else 0 : Nat) : Int)) -
    (((if h - 2 = 3 then 1 else 0 : Nat) : Int) -
     ((if h = 3 then 1 else 0 : Nat) : Int)) -
    (((p + (if h - 2 = 2 then 1 else 0) + (if h = 2 then 1 else 0)) % 2 : Nat) : Int) +
    (p : Int) ≤ -1 := by
  by_cases h5 : h = 5
  · subst h5; rcases hp with rfl | rfl <;> somega
  · simp [show h - 2 ≥ 4 by omega, show h ≥ 4 by omega, show h - 2 ≠ 3 by omega,
          show h ≠ 3 by omega, show h - 2 ≠ 2 by omega, show h ≠ 2 by omega]
    rcases hp with rfl | rfl <;> omega

private theorem f2_delta_two (p a b h : Nat) (hp : p = 0 ∨ p = 1) (ha : a ≥ 1) (hb : b ≥ 1)
    (hh : a + b + 1 ≤ h) :
    (((if a ≥ 3 then (a - 3) / 2 else 0 : Nat) : Int) +
     ((if b ≥ 3 then (b - 3) / 2 else 0 : Nat) : Int) -
     ((if h ≥ 3 then (h - 3) / 2 else 0 : Nat) : Int)) -
    (((if a = 2 then 1 else 0 : Nat) : Int) +
     ((if b = 2 then 1 else 0 : Nat) : Int) -
     ((if h = 2 then 1 else 0 : Nat) : Int)) -
    (((p + ((if a = 1 then 1 else 0) + (if b = 1 then 1 else 0)) + (if h = 1 then 1 else 0)) % 2 : Nat) : Int) +
    (p : Int) ≤ 1 := by
  have ha3 : a = 1 ∨ a = 2 ∨ a ≥ 3 := by omega
  have hb3 : b = 1 ∨ b = 2 ∨ b ≥ 3 := by omega
  have hh3 : h = 3 ∨ h = 4 ∨ h ≥ 5 := by omega
  rcases hp with rfl | rfl <;>
    rcases ha3 with rfl | rfl | ha3 <;>
    rcases hb3 with rfl | rfl | hb3 <;>
    rcases hh3 with rfl | rfl | hh3 <;>
    (try omega) <;>
    (simp only [ge_iff_le, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, ite_true, ite_false];
     try simp only [ite_eq_left (show 3 ≤ a by omega), ite_eq_right (show a ≠ 2 by omega), ite_eq_right (show a ≠ 1 by omega)];
     try simp only [ite_eq_left (show 3 ≤ b by omega), ite_eq_right (show b ≠ 2 by omega), ite_eq_right (show b ≠ 1 by omega)];
     try simp only [ite_eq_left (show 3 ≤ h by omega), ite_eq_right (show h ≠ 2 by omega), ite_eq_right (show h ≠ 1 by omega)];
     omega)

private theorem f2_delta_sub2 (p h : Nat) (hp : p = 0 ∨ p = 1) (hh : h ≥ 3) :
    (((if h - 2 ≥ 3 then (h - 2 - 3) / 2 else 0 : Nat) : Int) -
     ((if h ≥ 3 then (h - 3) / 2 else 0 : Nat) : Int)) -
    (((if h - 2 = 2 then 1 else 0 : Nat) : Int) -
     ((if h = 2 then 1 else 0 : Nat) : Int)) -
    (((p + (if h - 2 = 1 then 1 else 0) + (if h = 1 then 1 else 0)) % 2 : Nat) : Int) +
    (p : Int) ≤ 1 := by
  have h5 : h = 3 ∨ h = 4 ∨ h ≥ 5 := by omega
  rcases hp with rfl | rfl <;> rcases h5 with rfl | rfl | h5
  all_goals
    simp only [ge_iff_le, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, ite_true, ite_false]
    try simp only [ite_eq_left (show 3 ≤ h - 2 by omega), ite_eq_left (show 3 ≤ h by omega),
                   ite_eq_right (show h - 2 ≠ 2 by omega), ite_eq_right (show h ≠ 2 by omega),
                   ite_eq_right (show h - 2 ≠ 1 by omega), ite_eq_right (show h ≠ 1 by omega)]
    omega

private theorem f2_delta_sub1_ge (p h : Nat) (hp : p = 0 ∨ p = 1) (hh : h ≥ 4) :
    (((if h - 1 ≥ 3 then (h - 1 - 3) / 2 else 0 : Nat) : Int) -
     ((if h ≥ 3 then (h - 3) / 2 else 0 : Nat) : Int)) -
    (((if h - 1 = 2 then 1 else 0 : Nat) : Int) -
     ((if h = 2 then 1 else 0 : Nat) : Int)) -
    (((p + (if h - 1 = 1 then 1 else 0) + (if h = 1 then 1 else 0)) % 2 : Nat) : Int) +
    (p : Int) ≥ -1 := by
  simp [show h - 1 ≥ 3 by omega, show h ≥ 3 by omega, show h - 1 ≠ 2 by omega,
        show h ≠ 2 by omega, show h - 1 ≠ 1 by omega, show h ≠ 1 by omega]
  rcases hp with rfl | rfl <;> omega

private theorem f2_delta_sub2_ge (p h : Nat) (hp : p = 0 ∨ p = 1) (hh : h ≥ 5) :
    (((if h - 2 ≥ 3 then (h - 2 - 3) / 2 else 0 : Nat) : Int) -
     ((if h ≥ 3 then (h - 3) / 2 else 0 : Nat) : Int)) -
    (((if h - 2 = 2 then 1 else 0 : Nat) : Int) -
     ((if h = 2 then 1 else 0 : Nat) : Int)) -
    (((p + (if h - 2 = 1 then 1 else 0) + (if h = 1 then 1 else 0)) % 2 : Nat) : Int) +
    (p : Int) ≥ -1 := by
  simp [show h - 2 ≥ 3 by omega, show h ≥ 3 by omega, show h - 2 ≠ 2 by omega,
        show h ≠ 2 by omega, show h - 2 ≠ 1 by omega, show h ≠ 1 by omega]
  rcases hp with rfl | rfl <;> omega

private theorem f2_delta_sub2_le0 (p h : Nat) (hp : p = 0 ∨ p = 1) (hh : h ≥ 4) :
    (((if h - 2 ≥ 3 then (h - 2 - 3) / 2 else 0 : Nat) : Int) -
     ((if h ≥ 3 then (h - 3) / 2 else 0 : Nat) : Int)) -
    (((if h - 2 = 2 then 1 else 0 : Nat) : Int) -
     ((if h = 2 then 1 else 0 : Nat) : Int)) -
    (((p + (if h - 2 = 1 then 1 else 0) + (if h = 1 then 1 else 0)) % 2 : Nat) : Int) +
    (p : Int) ≤ -1 := by
  by_cases h4 : h = 4
  · subst h4; rcases hp with rfl | rfl <;> somega
  · simp [show h - 2 ≥ 3 by omega, show h ≥ 3 by omega, show h - 2 ≠ 2 by omega,
          show h ≠ 2 by omega, show h - 2 ≠ 1 by omega, show h ≠ 1 by omega]
    rcases hp with rfl | rfl <;> omega

private theorem f3_delta_two (p a b h : Nat) (hp : p = 0 ∨ p = 1) (ha : a ≥ 1) (hb : b ≥ 1)
    (hh : a + b + 1 ≤ h) :
    (((if a ≥ 3 then a - 3 else 0 : Nat) : Int) +
     ((if b ≥ 3 then b - 3 else 0 : Nat) : Int) -
     ((if h ≥ 3 then h - 3 else 0 : Nat) : Int)) -
    (((if a = 2 then 1 else 0 : Nat) : Int) +
     ((if b = 2 then 1 else 0 : Nat) : Int) -
     ((if h = 2 then 1 else 0 : Nat) : Int)) -
    (((p + ((if a = 1 then 1 else 0) + (if b = 1 then 1 else 0)) + (if h = 1 then 1 else 0)) % 2 : Nat) : Int) +
    (p : Int) ≤ 1 := by
  have ha3 : a = 1 ∨ a = 2 ∨ a ≥ 3 := by omega
  have hb3 : b = 1 ∨ b = 2 ∨ b ≥ 3 := by omega
  have hh3 : h = 3 ∨ h = 4 ∨ h ≥ 5 := by omega
  rcases hp with rfl | rfl <;>
    rcases ha3 with rfl | rfl | ha3 <;>
    rcases hb3 with rfl | rfl | hb3 <;>
    rcases hh3 with rfl | rfl | hh3 <;>
    (try omega) <;>
    (simp only [ge_iff_le, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false];
     try simp only [ite_eq_left (show 3 ≤ a by omega), ite_eq_right (show a ≠ 2 by omega), ite_eq_right (show a ≠ 1 by omega)];
     try simp only [ite_eq_left (show 3 ≤ b by omega), ite_eq_right (show b ≠ 2 by omega), ite_eq_right (show b ≠ 1 by omega)];
     try simp only [ite_eq_left (show 3 ≤ h by omega), ite_eq_right (show h ≠ 2 by omega), ite_eq_right (show h ≠ 1 by omega)];
     omega)

private theorem f3_delta_sub2 (p h : Nat) (hp : p = 0 ∨ p = 1) (hh : h ≥ 3) :
    (((if h - 2 ≥ 3 then h - 2 - 3 else 0 : Nat) : Int) -
     ((if h ≥ 3 then h - 3 else 0 : Nat) : Int)) -
    (((if h - 2 = 2 then 1 else 0 : Nat) : Int) -
     ((if h = 2 then 1 else 0 : Nat) : Int)) -
    (((p + (if h - 2 = 1 then 1 else 0) + (if h = 1 then 1 else 0)) % 2 : Nat) : Int) +
    (p : Int) ≤ 1 := by
  have h5 : h = 3 ∨ h = 4 ∨ h ≥ 5 := by omega
  rcases hp with rfl | rfl <;> rcases h5 with rfl | rfl | h5
  all_goals
    simp only [ge_iff_le, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false]
    try simp only [ite_eq_left (show 3 ≤ h - 2 by omega), ite_eq_left (show 3 ≤ h by omega),
                   ite_eq_right (show h - 2 ≠ 2 by omega), ite_eq_right (show h ≠ 2 by omega),
                   ite_eq_right (show h - 2 ≠ 1 by omega), ite_eq_right (show h ≠ 1 by omega)]
    omega

private theorem f3_delta_sub1_ge (p h : Nat) (hp : p = 0 ∨ p = 1) (hh : h ≥ 4) :
    (((if h - 1 ≥ 3 then h - 1 - 3 else 0 : Nat) : Int) -
     ((if h ≥ 3 then h - 3 else 0 : Nat) : Int)) -
    (((if h - 1 = 2 then 1 else 0 : Nat) : Int) -
     ((if h = 2 then 1 else 0 : Nat) : Int)) -
    (((p + (if h - 1 = 1 then 1 else 0) + (if h = 1 then 1 else 0)) % 2 : Nat) : Int) +
    (p : Int) ≥ -1 := by
  simp [show h - 1 ≥ 3 by omega, show h ≥ 3 by omega, show h - 1 ≠ 2 by omega,
        show h ≠ 2 by omega, show h - 1 ≠ 1 by omega, show h ≠ 1 by omega]
  rcases hp with rfl | rfl <;> omega

private theorem f3_delta_sub1_le0 (p h : Nat) (hp : p = 0 ∨ p = 1) (hh : h ≥ 3) :
    (((if h - 1 ≥ 3 then h - 1 - 3 else 0 : Nat) : Int) -
     ((if h ≥ 3 then h - 3 else 0 : Nat) : Int)) -
    (((if h - 1 = 2 then 1 else 0 : Nat) : Int) -
     ((if h = 2 then 1 else 0 : Nat) : Int)) -
    (((p + (if h - 1 = 1 then 1 else 0) + (if h = 1 then 1 else 0)) % 2 : Nat) : Int) +
    (p : Int) ≤ -1 := by
  by_cases h3 : h = 3
  · subst h3; rcases hp with rfl | rfl <;> somega
  · simp [show h - 1 ≥ 3 by omega, show h ≥ 3 by omega, show h - 1 ≠ 2 by omega,
          show h ≠ 2 by omega, show h - 1 ≠ 1 by omega, show h ≠ 1 by omega]
    rcases hp with rfl | rfl <;> omega

/-! ## Family I Move Obligations -/

private theorem fam1_lLoss_047 (M : List Nat) (_hpos : AllPos M)
    (hnl : ¬ spaLWin specFam1 M) (M' : List Nat) (hm : Move ⟨4, 7⟩ M M') :
    W specFam1 M' ≤ -1 := by
  by_cases hw : W specFam1 M ≤ -2
  · cases hm with
    | mk pre post h nh hmv =>
      have hp01 := par_eq_zero_or_one specFam1 (pre ++ h :: post)
      cases hmv with
      | take1_0 b => cases b
      | take1_1 _ b _ => cases b
      | take1_2 _ a b _ ha hb heq =>
        have hwr := W_fam1_two pre post h a b
        have hd := f1_delta_two (par specFam1 (pre ++ h :: post)) a b h hp01 ha hb (by omega)
        omega
      | take2_0 _ =>
        have hwr := W_fam1_nil pre post 2
        rcases hp01 with hp0 | hp1 <;> somega
      | take2_1 _ _ hh =>
        have hwr := W_fam1_one pre post h (h - 2)
        have hd := f1_delta_sub2 (par specFam1 (pre ++ h :: post)) h hp01 hh
        omega
      | take2_2 _ a b _ ha hb heq =>
        have hwr := W_fam1_two pre post h a b
        have hd := f1_delta_two (par specFam1 (pre ++ h :: post)) a b h hp01 ha hb (by omega)
        omega
  · have hno := not_spaLWin_of_no_features hnl hw
    have hs0 := sSum_eq_zero_of_not_hasBig specFam1 M hno.1
    have hw0 : W specFam1 M = 0 := by unfold W; rw [hs0, hno.2.1, hno.2.2]; rfl
    cases hm with
    | mk pre post h nh hmv =>
      have hmem : h ∈ pre ++ h :: post := List.mem_append_right pre (List.Mem.head post)
      have hnotbig : ¬ (h ≥ 4) := fun hge => hno.1 ⟨h, hmem, by simp [specFam1, hge]⟩
      have hnotq : h ≠ 3 := fun heq => by
        have hf := all_false_of_countBool_eq_zero hno.2.2 h hmem
        simp [specFam1, heq] at hf
      cases hmv with
      | take1_0 b => cases b
      | take1_1 _ b _ => cases b
      | take1_2 _ a b _ ha hb hab => omega
      | take2_0 _ =>
        have hwr := W_fam1_nil pre post 2
        rw [hw0, hno.2.1] at hwr; somega
      | take2_1 _ _ hh => omega
      | take2_2 _ a b _ ha hb hab => omega

private theorem fam1_lLoss_045 (M : List Nat) (hpos : AllPos M)
    (hnl : ¬ spaLWin specFam1 M) (M' : List Nat) (hm : Move ⟨4, 5⟩ M M') :
    W specFam1 M' ≤ -1 :=
  fam1_lLoss_047 M hpos hnl M' (move_045_to_047 hm)

private theorem fam1_lWin_045 (M : List Nat) (_hpos : AllPos M)
    (hl : spaLWin specFam1 M) :
    ∃ M', Move ⟨4, 5⟩ M M' ∧ W specFam1 M' ≥ 0 := by
  have ⟨hne, hw⟩ := hl
  by_cases hp1 : par specFam1 M = 1
  · rcases exists_mem_of_countBool_pos (by unfold par at hp1; omega : countBool specFam1.isPar M > 0) with ⟨h, hmem, hh⟩
    simp [specFam1] at hh; subst hh
    rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
    refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] (HeapMove.take2_0 rfl), ?_⟩
    have hwr := W_fam1_nil pre post 2
    rw [hp1] at hwr; somega
  · have hp0 : par specFam1 M = 0 := by have := par_eq_zero_or_one specFam1 M; somega
    by_cases hq : qCount specFam1 M > 0
    · rcases exists_mem_of_countBool_pos (show countBool specFam1.isQ M > 0 from hq) with ⟨h, hmem, hh⟩
      simp [specFam1] at hh; subst hh
      rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
      refine ⟨pre ++ [1, 1] ++ post,
              Move.mk pre post 3 [1, 1] (HeapMove.take1_2 3 1 1 rfl (by omega) (by omega) (by omega)), ?_⟩
      have hwr := W_fam1_two pre post 3 1 1
      rw [hp0] at hwr; somega
    · have hq0 : qCount specFam1 M = 0 := by omega
      have hb : hasBig specFam1 M := by
        rcases hne with hb | hp | hqp
        · exact hb
        · exact False.elim (hp1 hp)
        · exact False.elim (hq hqp)
      rcases hb with ⟨h, hmem, hhb⟩; simp [specFam1] at hhb
      rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
      have hw0 : W specFam1 (pre ++ h :: post) ≥ 0 := by unfold W; rw [hq0, hp0]; omega
      by_cases h4 : h = 4
      · subst h4
        refine ⟨pre ++ [1, 1] ++ post,
                Move.mk pre post 4 [1, 1] (HeapMove.take2_2 4 1 1 rfl (by omega) (by omega) (by omega)), ?_⟩
        have hwr := W_fam1_two pre post 4 1 1
        rw [hp0] at hwr; somega
      · by_cases h5 : h = 5
        · subst h5
          refine ⟨pre ++ [2, 2] ++ post,
                  Move.mk pre post 5 [2, 2] (HeapMove.take1_2 5 2 2 rfl (by omega) (by omega) (by omega)), ?_⟩
          have hwr := W_fam1_two pre post 5 2 2
          rw [hp0] at hwr; somega
        · have h6 : h ≥ 6 := by omega
          refine ⟨pre ++ [h - 2, 1] ++ post,
                  Move.mk pre post h [h - 2, 1]
                    (HeapMove.take1_2 h (h - 2) 1 rfl (by omega) (by omega) (by omega)), ?_⟩
          have hwr := W_fam1_two pre post h (h - 2) 1
          rw [hp0] at hwr
          have hs_ge : sSum specFam1 (pre ++ h :: post) ≥ (h - 4) / 2 := by
            simp [sSum, sumNat_append, sumNat_cons, specFam1]
            have : h ≥ 4 := by omega
            simp [this]; omega
          have hw_ge1 : W specFam1 (pre ++ h :: post) ≥ 1 := by unfold W; rw [hq0, hp0]; omega
          simp only [ite_eq_left (show h - 2 ≥ 4 by omega), ite_eq_right (show ¬(1 ≥ 4) by omega),
                     ite_eq_left (show h ≥ 4 by omega), ite_eq_right (show h - 2 ≠ 3 by omega),
                     ite_eq_right (show (1 : Nat) ≠ 3 by omega), ite_eq_right (show h ≠ 3 by omega),
                     ite_eq_right (show h - 2 ≠ 2 by omega), ite_eq_right (show (1 : Nat) ≠ 2 by omega),
                     ite_eq_right (show h ≠ 2 by omega)] at hwr
          omega

private theorem fam1_lWin_047 (M : List Nat) (hpos : AllPos M)
    (hl : spaLWin specFam1 M) :
    ∃ M', Move ⟨4, 7⟩ M M' ∧ W specFam1 M' ≥ 0 := by
  rcases fam1_lWin_045 M hpos hl with ⟨M', hm, hw⟩
  exact ⟨M', move_045_to_047 hm, hw⟩

private theorem fam1_rLoss_023 (M : List Nat) (_hpos : AllPos M)
    (hw : W specFam1 M ≥ 0) (M' : List Nat) (hm : Move ⟨2, 3⟩ M M') :
    spaLWin specFam1 M' := by
  cases hm with
  | mk pre post h nh hmv =>
    have hp01 := par_eq_zero_or_one specFam1 (pre ++ h :: post)
    cases hmv with
    | take1_0 b => cases b
    | take1_1 _ _ hh =>
      have hwr := W_fam1_one pre post h (h - 1)
      have hpr := par_replace_delta specFam1 pre post h [h - 1]
        (if h = 2 then 1 else 0) (if h - 1 = 2 then 1 else 0)
        (by simp [specFam1]) (by simp [countBool, specFam1])
      by_cases h2 : h = 2
      · subst h2
        rcases hp01 with hp0 | hp1
        · rw [hp0] at hwr hpr; exact ⟨Or.inr (Or.inl (by somega)), by somega⟩
        · rw [hp1] at hwr; exact ⟨Or.inl (hasBig_of_W_pos specFam1 _ (by somega)), by somega⟩
      · by_cases h3 : h = 3
        · subst h3
          rcases hp01 with hp0 | hp1
          · rw [hp0] at hwr hpr; exact ⟨Or.inr (Or.inl (by somega)), by somega⟩
          · rw [hp1] at hwr; exact ⟨Or.inl (hasBig_of_W_pos specFam1 _ (by somega)), by somega⟩
        · by_cases h4 : h = 4
          · subst h4
            have hqr := qCount_replace_delta specFam1 pre post 4 [3] 0 1
              (by simp [specFam1]) (by simp [qCount, countBool, specFam1])
            exact ⟨Or.inr (Or.inr (by somega)), by somega⟩
          · have h5 : h ≥ 5 := by omega
            have hb' : hasBig specFam1 (pre ++ [h - 1] ++ post) := by
              rw [hasBig_replace_iff specFam1 pre post h [h - 1]]
              exact Or.inr (Or.inl ⟨h - 1, List.Mem.head [], by simp [specFam1]; omega⟩)
            have hp01' := par_eq_zero_or_one specFam1 (pre ++ h :: post)
            have hd := f1_delta_sub1_ge (par specFam1 (pre ++ h :: post)) h hp01' h5
            exact ⟨Or.inl hb', by omega⟩
    | take1_2 _ _ _ b _ _ _ => cases b
    | take2_0 _ =>
      have hwr := W_fam1_nil pre post 2
      have hpr := par_replace_delta specFam1 pre post 2 [] 1 0
        (by simp [specFam1]) rfl
      rcases hp01 with hp0 | hp1
      · rw [hp0] at hwr hpr; exact ⟨Or.inr (Or.inl (by somega)), by somega⟩
      · rw [hp1] at hwr; exact ⟨Or.inl (hasBig_of_W_pos specFam1 _ (by somega)), by somega⟩
    | take2_1 _ _ hh =>
      have hwr := W_fam1_one pre post h (h - 2)
      have hpr := par_replace_delta specFam1 pre post h [h - 2]
        (if h = 2 then 1 else 0) (if h - 2 = 2 then 1 else 0)
        (by simp [specFam1]) (by simp [countBool, specFam1])
      by_cases h3 : h = 3
      · subst h3
        exact ⟨Or.inl (hasBig_of_W_pos specFam1 _ (by somega)), by somega⟩
      · by_cases h4 : h = 4
        · subst h4
          rcases hp01 with hp0 | hp1
          · rw [hp0] at hwr hpr; exact ⟨Or.inr (Or.inl (by somega)), by somega⟩
          · rw [hp1] at hwr; exact ⟨Or.inl (hasBig_of_W_pos specFam1 _ (by somega)), by somega⟩
        · by_cases h5 : h = 5
          · subst h5
            have hqr := qCount_replace_delta specFam1 pre post 5 [3] 0 1
              (by simp [specFam1]) (by simp [qCount, countBool, specFam1])
            exact ⟨Or.inr (Or.inr (by somega)), by somega⟩
          · have h6 : h ≥ 6 := by omega
            have hb' : hasBig specFam1 (pre ++ [h - 2] ++ post) := by
              rw [hasBig_replace_iff specFam1 pre post h [h - 2]]
              exact Or.inr (Or.inl ⟨h - 2, List.Mem.head [], by simp [specFam1]; omega⟩)
            have hd := f1_delta_sub2_ge (par specFam1 (pre ++ h :: post)) h hp01 h6
            exact ⟨Or.inl hb', by omega⟩
    | take2_2 _ _ _ b _ _ _ => cases b

private theorem fam1_rLoss_022 (M : List Nat) (hpos : AllPos M)
    (hw : W specFam1 M ≥ 0) (M' : List Nat) (hm : Move ⟨2, 2⟩ M M') :
    spaLWin specFam1 M' :=
  fam1_rLoss_023 M hpos hw M' (move_022_to_023 hm)

private theorem fam1_rWin_022 (M : List Nat) (_hpos : AllPos M)
    (hw : W specFam1 M ≤ -1) :
    ∃ M', Move ⟨2, 2⟩ M M' ∧ ¬ spaLWin specFam1 M' := by
  by_cases hb : hasBig specFam1 M
  · rcases hb with ⟨h, hmem, hhb⟩; simp [specFam1] at hhb
    rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
    by_cases h4 : h = 4
    · subst h4
      refine ⟨pre ++ [3] ++ post, Move.mk pre post 4 [3] (HeapMove.take1_1 4 rfl (by omega)), ?_⟩
      intro hl; have hwr := W_fam1_one pre post 4 3
      have hp01 := par_eq_zero_or_one specFam1 (pre ++ 4 :: post)
      have := hl.2; rcases hp01 with hp0 | hp1
      · rw [hp0] at hwr; somega
      · rw [hp1] at hwr; somega
    · have h5 : h ≥ 5 := by omega
      refine ⟨pre ++ [h - 2] ++ post, Move.mk pre post h [h - 2] (HeapMove.take2_1 h rfl (by omega)), ?_⟩
      intro hl; have hwr := W_fam1_one pre post h (h - 2)
      have hd := f1_delta_sub2_le0 (par specFam1 (pre ++ h :: post)) h (par_eq_zero_or_one specFam1 _) h5
      have := hl.2; omega
  · have hs0 := sSum_eq_zero_of_not_hasBig specFam1 M hb
    have hp01 := par_eq_zero_or_one specFam1 M
    have hqp : qCount specFam1 M + par specFam1 M ≥ 1 := by unfold W at hw; omega
    rcases hp01 with hp0 | hp1
    · have hqpos : qCount specFam1 M ≥ 1 := by omega
      rcases exists_mem_of_countBool_pos (show countBool specFam1.isQ M > 0 from hqpos) with ⟨h, hmem, hhq⟩
      simp [specFam1] at hhq; subst hhq
      rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
      by_cases hq1 : qCount specFam1 (pre ++ 3 :: post) = 1
      · refine ⟨pre ++ [1] ++ post, Move.mk pre post 3 [1] (HeapMove.take2_1 3 rfl (by omega)), ?_⟩
        intro hl
        have hb' := hasBig_after_singleton_neg specFam1 pre post 3 1 hb (by simp [specFam1])
        have hpr := par_replace_delta specFam1 pre post 3 [1] 0 0 (by simp [specFam1]) (by simp [countBool, specFam1])
        have hqr := qCount_replace_delta specFam1 pre post 3 [1] 1 0 (by simp [specFam1]) (by simp [qCount, countBool, specFam1])
        rcases hl.1 with h1 | h2 | h3
        · exact hb' h1
        · omega
        · omega
      · have hq2 : qCount specFam1 (pre ++ 3 :: post) ≥ 2 := by omega
        refine ⟨pre ++ [2] ++ post, Move.mk pre post 3 [2] (HeapMove.take1_1 3 rfl (by omega)), ?_⟩
        intro hl
        have hwr := W_fam1_one pre post 3 2
        have hw_le : W specFam1 (pre ++ 3 :: post) ≤ -2 := by unfold W; rw [hs0, hp0]; somega
        rw [hp0] at hwr; have := hl.2; somega
    · by_cases hq0 : qCount specFam1 M = 0
      · rcases exists_mem_of_countBool_pos (by unfold par at hp1; omega : countBool specFam1.isPar M > 0) with ⟨h, hmem, hhp⟩
        simp [specFam1] at hhp; subst hhp
        rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
        refine ⟨pre ++ [1] ++ post, Move.mk pre post 2 [1] (HeapMove.take1_1 2 rfl (by omega)), ?_⟩
        intro hl
        have hb' := hasBig_after_singleton_neg specFam1 pre post 2 1 hb (by simp [specFam1])
        have hpr := par_replace_delta specFam1 pre post 2 [1] 1 0 (by simp [specFam1]) (by simp [countBool, specFam1])
        have hqr := qCount_replace_delta specFam1 pre post 2 [1] 0 0 (by simp [specFam1]) (by simp [qCount, countBool, specFam1])
        rcases hl.1 with h1 | h2 | h3
        · exact hb' h1
        · omega
        · omega
      · by_cases hq1 : qCount specFam1 M = 1
        · rcases exists_mem_of_countBool_pos (show countBool specFam1.isQ M > 0 by unfold qCount at hq1; omega) with ⟨h, hmem, hhq⟩
          simp [specFam1] at hhq; subst hhq
          rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
          refine ⟨pre ++ [2] ++ post, Move.mk pre post 3 [2] (HeapMove.take1_1 3 rfl (by omega)), ?_⟩
          intro hl
          have hb' := hasBig_after_singleton_neg specFam1 pre post 3 2 hb (by simp [specFam1])
          have hpr := par_replace_delta specFam1 pre post 3 [2] 0 1 (by simp [specFam1]) (by simp [countBool, specFam1])
          have hqr := qCount_replace_delta specFam1 pre post 3 [2] 1 0 (by simp [specFam1]) (by simp [qCount, countBool, specFam1])
          rcases hl.1 with h1 | h2 | h3
          · exact hb' h1
          · omega
          · omega
        · have hq2 : qCount specFam1 M ≥ 2 := by omega
          rcases exists_mem_of_countBool_pos (by unfold par at hp1; omega : countBool specFam1.isPar M > 0) with ⟨h, hmem, hhp⟩
          simp [specFam1] at hhp; subst hhp
          rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
          refine ⟨pre ++ [1] ++ post, Move.mk pre post 2 [1] (HeapMove.take1_1 2 rfl (by omega)), ?_⟩
          intro hl
          have hwr := W_fam1_one pre post 2 1
          have hw_le : W specFam1 (pre ++ 2 :: post) ≤ -3 := by unfold W; rw [hs0, hp1]; somega
          rw [hp1] at hwr; have := hl.2; somega

private theorem fam1_rWin_023 (M : List Nat) (hpos : AllPos M)
    (hw : W specFam1 M ≤ -1) :
    ∃ M', Move ⟨2, 3⟩ M M' ∧ ¬ spaLWin specFam1 M' := by
  rcases fam1_rWin_022 M hpos hw with ⟨M', hm, hnl⟩
  exact ⟨M', move_022_to_023 hm, hnl⟩

/-! ## Family II Move Obligations (`0.57:0.33`) -/

private theorem fam2_lLoss (M : List Nat) (_hpos : AllPos M)
    (hnl : ¬ spaLWin specFam2 M) (M' : List Nat) (hm : Move ⟨5, 7⟩ M M') :
    W specFam2 M' ≤ -1 := by
  by_cases hw : W specFam2 M ≤ -2
  · cases hm with
    | mk pre post h nh hmv =>
      have hp01 := par_eq_zero_or_one specFam2 (pre ++ h :: post)
      cases hmv with
      | take1_0 _ =>
        have hwr := W_fam2_nil pre post 1
        rcases hp01 with hp0 | hp1 <;> somega
      | take1_1 _ b _ => cases b
      | take1_2 _ a b _ ha hb heq =>
        have hwr := W_fam2_two pre post h a b
        have hd := f2_delta_two (par specFam2 (pre ++ h :: post)) a b h hp01 ha hb (by omega)
        omega
      | take2_0 _ =>
        have hwr := W_fam2_nil pre post 2
        rcases hp01 with hp0 | hp1 <;> somega
      | take2_1 _ _ hh =>
        have hwr := W_fam2_one pre post h (h - 2)
        have hd := f2_delta_sub2 (par specFam2 (pre ++ h :: post)) h hp01 hh
        omega
      | take2_2 _ a b _ ha hb heq =>
        have hwr := W_fam2_two pre post h a b
        have hd := f2_delta_two (par specFam2 (pre ++ h :: post)) a b h hp01 ha hb (by omega)
        omega
  · have hno := not_spaLWin_of_no_features hnl hw
    have hs0 := sSum_eq_zero_of_not_hasBig specFam2 M hno.1
    have hw0 : W specFam2 M = 0 := by unfold W; rw [hs0, hno.2.1, hno.2.2]; rfl
    cases hm with
    | mk pre post h nh hmv =>
      have hmem : h ∈ pre ++ h :: post := List.mem_append_right pre (List.Mem.head post)
      have hnotbig : ¬ (h ≥ 3) := fun hge => hno.1 ⟨h, hmem, by simp [specFam2, hge]⟩
      have hnotq : h ≠ 2 := fun heq => by
        have hf := all_false_of_countBool_eq_zero hno.2.2 h hmem
        simp [specFam2, heq] at hf
      cases hmv with
      | take1_0 _ =>
        have hwr := W_fam2_nil pre post 1
        rw [hw0, hno.2.1] at hwr; somega
      | take1_1 _ b _ => cases b
      | take1_2 _ a b _ ha hb hab => omega
      | take2_0 _ => omega
      | take2_1 _ _ hh => omega
      | take2_2 _ a b _ ha hb hab => omega

private theorem fam2_lWin (M : List Nat) (_hpos : AllPos M)
    (hl : spaLWin specFam2 M) :
    ∃ M', Move ⟨5, 7⟩ M M' ∧ W specFam2 M' ≥ 0 := by
  have ⟨hne, hw⟩ := hl
  by_cases hp1 : par specFam2 M = 1
  · rcases exists_mem_of_countBool_pos (by unfold par at hp1; omega : countBool specFam2.isPar M > 0) with ⟨h, hmem, hh⟩
    simp [specFam2] at hh; subst hh
    rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
    refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] (HeapMove.take1_0 rfl), ?_⟩
    have hwr := W_fam2_nil pre post 1
    rw [hp1] at hwr; somega
  · have hp0 : par specFam2 M = 0 := by have := par_eq_zero_or_one specFam2 M; somega
    by_cases hq : qCount specFam2 M > 0
    · rcases exists_mem_of_countBool_pos (show countBool specFam2.isQ M > 0 from hq) with ⟨h, hmem, hh⟩
      simp [specFam2] at hh; subst hh
      rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
      refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] (HeapMove.take2_0 rfl), ?_⟩
      have hwr := W_fam2_nil pre post 2
      rw [hp0] at hwr; somega
    · have hq0 : qCount specFam2 M = 0 := by omega
      have hb : hasBig specFam2 M := by
        rcases hne with hb | hp | hqp
        · exact hb
        · exact False.elim (hp1 hp)
        · exact False.elim (hq hqp)
      rcases hb with ⟨h, hmem, hhb⟩; simp [specFam2] at hhb
      rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
      have hw0 : W specFam2 (pre ++ h :: post) ≥ 0 := by unfold W; rw [hq0, hp0]; omega
      by_cases h3 : h = 3
      · subst h3
        refine ⟨pre ++ [1, 1] ++ post,
                Move.mk pre post 3 [1, 1] (HeapMove.take1_2 3 1 1 rfl (by omega) (by omega) (by omega)), ?_⟩
        have hwr := W_fam2_two pre post 3 1 1
        rw [hp0] at hwr; somega
      · by_cases h4 : h = 4
        · subst h4
          refine ⟨pre ++ [1, 1] ++ post,
                  Move.mk pre post 4 [1, 1] (HeapMove.take2_2 4 1 1 rfl (by omega) (by omega) (by omega)), ?_⟩
          have hwr := W_fam2_two pre post 4 1 1
          rw [hp0] at hwr; somega
        · have h5 : h ≥ 5 := by omega
          refine ⟨pre ++ [h - 2] ++ post,
                  Move.mk pre post h [h - 2] (HeapMove.take2_1 h rfl (by omega)), ?_⟩
          have hwr := W_fam2_one pre post h (h - 2)
          rw [hp0] at hwr
          have hs_ge : sSum specFam2 (pre ++ h :: post) ≥ (h - 3) / 2 := by
            simp [sSum, sumNat_append, sumNat_cons, specFam2]
            have : h ≥ 3 := by omega
            simp [this]; omega
          have hw_ge1 : W specFam2 (pre ++ h :: post) ≥ 1 := by unfold W; rw [hq0, hp0]; omega
          simp only [ite_eq_left (show h - 2 ≥ 3 by omega), ite_eq_left (show h ≥ 3 by omega),
                     ite_eq_right (show h - 2 ≠ 2 by omega), ite_eq_right (show h ≠ 2 by omega),
                     ite_eq_right (show h - 2 ≠ 1 by omega), ite_eq_right (show h ≠ 1 by omega)] at hwr
          omega

private theorem fam2_rLoss (M : List Nat) (_hpos : AllPos M)
    (hw : W specFam2 M ≥ 0) (M' : List Nat) (hm : Move ⟨3, 3⟩ M M') :
    spaLWin specFam2 M' := by
  cases hm with
  | mk pre post h nh hmv =>
    have hp01 := par_eq_zero_or_one specFam2 (pre ++ h :: post)
    cases hmv with
    | take1_0 _ =>
      have hwr := W_fam2_nil pre post 1
      have hpr := par_replace_delta specFam2 pre post 1 [] 1 0 (by simp [specFam2]) rfl
      rcases hp01 with hp0 | hp1
      · rw [hp0] at hwr hpr; exact ⟨Or.inr (Or.inl (by somega)), by somega⟩
      · rw [hp1] at hwr; exact ⟨Or.inl (hasBig_of_W_pos specFam2 _ (by somega)), by somega⟩
    | take1_1 _ _ hh =>
      have hwr := W_fam2_one pre post h (h - 1)
      have hpr := par_replace_delta specFam2 pre post h [h - 1]
        (if h = 1 then 1 else 0) (if h - 1 = 1 then 1 else 0)
        (by simp [specFam2]) (by simp [countBool, specFam2])
      by_cases h2 : h = 2
      · subst h2
        rcases hp01 with hp0 | hp1
        · rw [hp0] at hwr hpr; exact ⟨Or.inr (Or.inl (by somega)), by somega⟩
        · rw [hp1] at hwr; exact ⟨Or.inl (hasBig_of_W_pos specFam2 _ (by somega)), by somega⟩
      · by_cases h3 : h = 3
        · subst h3
          have hqr := qCount_replace_delta specFam2 pre post 3 [2] 0 1
            (by simp [specFam2]) (by simp [qCount, countBool, specFam2])
          exact ⟨Or.inr (Or.inr (by somega)), by somega⟩
        · have h4 : h ≥ 4 := by omega
          have hb' : hasBig specFam2 (pre ++ [h - 1] ++ post) := by
            rw [hasBig_replace_iff specFam2 pre post h [h - 1]]
            exact Or.inr (Or.inl ⟨h - 1, List.Mem.head [], by simp [specFam2]; omega⟩)
          have hd := f2_delta_sub1_ge (par specFam2 (pre ++ h :: post)) h hp01 h4
          exact ⟨Or.inl hb', by omega⟩
    | take1_2 _ _ _ b _ _ _ => cases b
    | take2_0 _ =>
      have hwr := W_fam2_nil pre post 2
      exact ⟨Or.inl (hasBig_of_W_pos specFam2 _ (by somega)), by somega⟩
    | take2_1 _ _ hh =>
      have hwr := W_fam2_one pre post h (h - 2)
      have hpr := par_replace_delta specFam2 pre post h [h - 2]
        (if h = 1 then 1 else 0) (if h - 2 = 1 then 1 else 0)
        (by simp [specFam2]) (by simp [countBool, specFam2])
      by_cases h3 : h = 3
      · subst h3
        rcases hp01 with hp0 | hp1
        · rw [hp0] at hwr hpr; exact ⟨Or.inr (Or.inl (by somega)), by somega⟩
        · rw [hp1] at hwr; exact ⟨Or.inl (hasBig_of_W_pos specFam2 _ (by somega)), by somega⟩
      · by_cases h4 : h = 4
        · subst h4
          have hqr := qCount_replace_delta specFam2 pre post 4 [2] 0 1
            (by simp [specFam2]) (by simp [qCount, countBool, specFam2])
          exact ⟨Or.inr (Or.inr (by somega)), by somega⟩
        · have h5 : h ≥ 5 := by omega
          have hb' : hasBig specFam2 (pre ++ [h - 2] ++ post) := by
            rw [hasBig_replace_iff specFam2 pre post h [h - 2]]
            exact Or.inr (Or.inl ⟨h - 2, List.Mem.head [], by simp [specFam2]; omega⟩)
          have hd := f2_delta_sub2_ge (par specFam2 (pre ++ h :: post)) h hp01 h5
          exact ⟨Or.inl hb', by omega⟩
    | take2_2 _ _ _ b _ _ _ => cases b

private theorem fam2_rWin (M : List Nat) (_hpos : AllPos M)
    (hw : W specFam2 M ≤ -1) :
    ∃ M', Move ⟨3, 3⟩ M M' ∧ ¬ spaLWin specFam2 M' := by
  by_cases hb : hasBig specFam2 M
  · rcases hb with ⟨h, hmem, hhb⟩; simp [specFam2] at hhb
    rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
    by_cases h3 : h = 3
    · subst h3
      refine ⟨pre ++ [2] ++ post, Move.mk pre post 3 [2] (HeapMove.take1_1 3 rfl (by omega)), ?_⟩
      intro hl; have hwr := W_fam2_one pre post 3 2
      have hp01 := par_eq_zero_or_one specFam2 (pre ++ 3 :: post)
      have := hl.2; rcases hp01 with hp0 | hp1
      · rw [hp0] at hwr; somega
      · rw [hp1] at hwr; somega
    · have h4 : h ≥ 4 := by omega
      refine ⟨pre ++ [h - 2] ++ post, Move.mk pre post h [h - 2] (HeapMove.take2_1 h rfl (by omega)), ?_⟩
      intro hl; have hwr := W_fam2_one pre post h (h - 2)
      have hd := f2_delta_sub2_le0 (par specFam2 (pre ++ h :: post)) h (par_eq_zero_or_one specFam2 _) h4
      have := hl.2; omega
  · have hs0 := sSum_eq_zero_of_not_hasBig specFam2 M hb
    have hp01 := par_eq_zero_or_one specFam2 M
    have hqp : qCount specFam2 M + par specFam2 M ≥ 1 := by unfold W at hw; omega
    rcases hp01 with hp0 | hp1
    · have hqpos : qCount specFam2 M ≥ 1 := by omega
      rcases exists_mem_of_countBool_pos (show countBool specFam2.isQ M > 0 from hqpos) with ⟨h, hmem, hhq⟩
      simp [specFam2] at hhq; subst hhq
      rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
      by_cases hq1 : qCount specFam2 (pre ++ 2 :: post) = 1
      · refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] (HeapMove.take2_0 rfl), ?_⟩
        intro hl
        have hb' := hasBig_after_nil_neg specFam2 pre post 2 hb
        have hpr := par_replace_delta specFam2 pre post 2 [] 0 0 (by simp [specFam2]) rfl
        have hqr := qCount_replace_delta specFam2 pre post 2 [] 1 0 (by simp [specFam2]) rfl
        rcases hl.1 with h1 | h2 | h3
        · exact hb' h1
        · omega
        · omega
      · have hq2 : qCount specFam2 (pre ++ 2 :: post) ≥ 2 := by omega
        refine ⟨pre ++ [1] ++ post, Move.mk pre post 2 [1] (HeapMove.take1_1 2 rfl (by omega)), ?_⟩
        intro hl
        have hwr := W_fam2_one pre post 2 1
        have hw_le : W specFam2 (pre ++ 2 :: post) ≤ -2 := by unfold W; rw [hs0, hp0]; somega
        rw [hp0] at hwr; have := hl.2; somega
    · by_cases hq0 : qCount specFam2 M = 0
      · rcases exists_mem_of_countBool_pos (by unfold par at hp1; omega : countBool specFam2.isPar M > 0) with ⟨h, hmem, hhp⟩
        simp [specFam2] at hhp; subst hhp
        rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
        refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] (HeapMove.take1_0 rfl), ?_⟩
        intro hl
        have hb' := hasBig_after_nil_neg specFam2 pre post 1 hb
        have hpr := par_replace_delta specFam2 pre post 1 [] 1 0 (by simp [specFam2]) rfl
        have hqr := qCount_replace_delta specFam2 pre post 1 [] 0 0 (by simp [specFam2]) rfl
        rcases hl.1 with h1 | h2 | h3
        · exact hb' h1
        · omega
        · omega
      · by_cases hq1 : qCount specFam2 M = 1
        · rcases exists_mem_of_countBool_pos (show countBool specFam2.isQ M > 0 by unfold qCount at hq1; omega) with ⟨h, hmem, hhq⟩
          simp [specFam2] at hhq; subst hhq
          rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
          refine ⟨pre ++ [1] ++ post, Move.mk pre post 2 [1] (HeapMove.take1_1 2 rfl (by omega)), ?_⟩
          intro hl
          have hb' := hasBig_after_singleton_neg specFam2 pre post 2 1 hb (by simp [specFam2])
          have hpr := par_replace_delta specFam2 pre post 2 [1] 0 1 (by simp [specFam2]) (by simp [countBool, specFam2])
          have hqr := qCount_replace_delta specFam2 pre post 2 [1] 1 0 (by simp [specFam2]) (by simp [qCount, countBool, specFam2])
          rcases hl.1 with h1 | h2 | h3
          · exact hb' h1
          · omega
          · omega
        · have hq2 : qCount specFam2 M ≥ 2 := by omega
          rcases exists_mem_of_countBool_pos (by unfold par at hp1; omega : countBool specFam2.isPar M > 0) with ⟨h, hmem, hhp⟩
          simp [specFam2] at hhp; subst hhp
          rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
          refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] (HeapMove.take1_0 rfl), ?_⟩
          intro hl
          have hwr := W_fam2_nil pre post 1
          have hw_le : W specFam2 (pre ++ 1 :: post) ≤ -3 := by unfold W; rw [hs0, hp1]; somega
          rw [hp1] at hwr; have := hl.2; somega

/-! ## Family III Move Obligations (`0.57:0.31`) -/

private theorem fam3_lLoss (M : List Nat) (_hpos : AllPos M)
    (hnl : ¬ spaLWin specFam3 M) (M' : List Nat) (hm : Move ⟨5, 7⟩ M M') :
    W specFam3 M' ≤ -1 := by
  by_cases hw : W specFam3 M ≤ -2
  · cases hm with
    | mk pre post h nh hmv =>
      have hp01 := par_eq_zero_or_one specFam3 (pre ++ h :: post)
      cases hmv with
      | take1_0 _ =>
        have hwr := W_fam3_nil pre post 1
        rcases hp01 with hp0 | hp1 <;> somega
      | take1_1 _ b _ => cases b
      | take1_2 _ a b _ ha hb heq =>
        have hwr := W_fam3_two pre post h a b
        have hd := f3_delta_two (par specFam3 (pre ++ h :: post)) a b h hp01 ha hb (by omega)
        omega
      | take2_0 _ =>
        have hwr := W_fam3_nil pre post 2
        rcases hp01 with hp0 | hp1 <;> somega
      | take2_1 _ _ hh =>
        have hwr := W_fam3_one pre post h (h - 2)
        have hd := f3_delta_sub2 (par specFam3 (pre ++ h :: post)) h hp01 hh
        omega
      | take2_2 _ a b _ ha hb heq =>
        have hwr := W_fam3_two pre post h a b
        have hd := f3_delta_two (par specFam3 (pre ++ h :: post)) a b h hp01 ha hb (by omega)
        omega
  · have hno := not_spaLWin_of_no_features hnl hw
    have hs0 := sSum_eq_zero_of_not_hasBig specFam3 M hno.1
    have hw0 : W specFam3 M = 0 := by unfold W; rw [hs0, hno.2.1, hno.2.2]; rfl
    cases hm with
    | mk pre post h nh hmv =>
      have hmem : h ∈ pre ++ h :: post := List.mem_append_right pre (List.Mem.head post)
      have hnotbig : ¬ (h ≥ 3) := fun hge => hno.1 ⟨h, hmem, by simp [specFam3, hge]⟩
      have hnotq : h ≠ 2 := fun heq => by
        have hf := all_false_of_countBool_eq_zero hno.2.2 h hmem
        simp [specFam3, heq] at hf
      cases hmv with
      | take1_0 _ =>
        have hwr := W_fam3_nil pre post 1
        rw [hw0, hno.2.1] at hwr; somega
      | take1_1 _ b _ => cases b
      | take1_2 _ a b _ ha hb hab => omega
      | take2_0 _ => omega
      | take2_1 _ _ hh => omega
      | take2_2 _ a b _ ha hb hab => omega

private theorem fam3_lWin (M : List Nat) (_hpos : AllPos M)
    (hl : spaLWin specFam3 M) :
    ∃ M', Move ⟨5, 7⟩ M M' ∧ W specFam3 M' ≥ 0 := by
  have ⟨hne, hw⟩ := hl
  by_cases hp1 : par specFam3 M = 1
  · rcases exists_mem_of_countBool_pos (by unfold par at hp1; omega : countBool specFam3.isPar M > 0) with ⟨h, hmem, hh⟩
    simp [specFam3] at hh; subst hh
    rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
    refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] (HeapMove.take1_0 rfl), ?_⟩
    have hwr := W_fam3_nil pre post 1
    rw [hp1] at hwr; somega
  · have hp0 : par specFam3 M = 0 := by have := par_eq_zero_or_one specFam3 M; somega
    by_cases hq : qCount specFam3 M > 0
    · rcases exists_mem_of_countBool_pos (show countBool specFam3.isQ M > 0 from hq) with ⟨h, hmem, hh⟩
      simp [specFam3] at hh; subst hh
      rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
      refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] (HeapMove.take2_0 rfl), ?_⟩
      have hwr := W_fam3_nil pre post 2
      rw [hp0] at hwr; somega
    · have hq0 : qCount specFam3 M = 0 := by omega
      have hb : hasBig specFam3 M := by
        rcases hne with hb | hp | hqp
        · exact hb
        · exact False.elim (hp1 hp)
        · exact False.elim (hq hqp)
      rcases hb with ⟨h, hmem, hhb⟩; simp [specFam3] at hhb
      rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
      have hw0 : W specFam3 (pre ++ h :: post) ≥ 0 := by unfold W; rw [hq0, hp0]; omega
      by_cases h3 : h = 3
      · subst h3
        refine ⟨pre ++ [1, 1] ++ post,
                Move.mk pre post 3 [1, 1] (HeapMove.take1_2 3 1 1 rfl (by omega) (by omega) (by omega)), ?_⟩
        have hwr := W_fam3_two pre post 3 1 1
        rw [hp0] at hwr; somega
      · by_cases h4 : h = 4
        · subst h4
          refine ⟨pre ++ [1, 1] ++ post,
                  Move.mk pre post 4 [1, 1] (HeapMove.take2_2 4 1 1 rfl (by omega) (by omega) (by omega)), ?_⟩
          have hwr := W_fam3_two pre post 4 1 1
          rw [hp0] at hwr
          have hs_ge : sSum specFam3 (pre ++ 4 :: post) ≥ 1 := by
            simp [sSum, sumNat_append, sumNat_cons, specFam3]; omega
          have hw_ge1 : W specFam3 (pre ++ 4 :: post) ≥ 1 := by unfold W; rw [hq0, hp0]; omega
          somega
        · have h5 : h ≥ 5 := by omega
          refine ⟨pre ++ [h - 2] ++ post,
                  Move.mk pre post h [h - 2] (HeapMove.take2_1 h rfl (by omega)), ?_⟩
          have hwr := W_fam3_one pre post h (h - 2)
          rw [hp0] at hwr
          have hs_ge : sSum specFam3 (pre ++ h :: post) ≥ h - 3 := by
            simp [sSum, sumNat_append, sumNat_cons, specFam3]
            have : h ≥ 3 := by omega
            simp [this]; omega
          have hw_ge2 : W specFam3 (pre ++ h :: post) ≥ 2 := by unfold W; rw [hq0, hp0]; omega
          simp only [ite_eq_left (show h - 2 ≥ 3 by omega), ite_eq_left (show h ≥ 3 by omega),
                     ite_eq_right (show h - 2 ≠ 2 by omega), ite_eq_right (show h ≠ 2 by omega),
                     ite_eq_right (show h - 2 ≠ 1 by omega), ite_eq_right (show h ≠ 1 by omega)] at hwr
          omega

private theorem fam3_rLoss (M : List Nat) (_hpos : AllPos M)
    (hw : W specFam3 M ≥ 0) (M' : List Nat) (hm : Move ⟨3, 1⟩ M M') :
    spaLWin specFam3 M' := by
  cases hm with
  | mk pre post h nh hmv =>
    have hp01 := par_eq_zero_or_one specFam3 (pre ++ h :: post)
    cases hmv with
    | take1_0 _ =>
      have hwr := W_fam3_nil pre post 1
      have hpr := par_replace_delta specFam3 pre post 1 [] 1 0 (by simp [specFam3]) rfl
      rcases hp01 with hp0 | hp1
      · rw [hp0] at hwr hpr; exact ⟨Or.inr (Or.inl (by somega)), by somega⟩
      · rw [hp1] at hwr; exact ⟨Or.inl (hasBig_of_W_pos specFam3 _ (by somega)), by somega⟩
    | take1_1 _ _ hh =>
      have hwr := W_fam3_one pre post h (h - 1)
      have hpr := par_replace_delta specFam3 pre post h [h - 1]
        (if h = 1 then 1 else 0) (if h - 1 = 1 then 1 else 0)
        (by simp [specFam3]) (by simp [countBool, specFam3])
      by_cases h2 : h = 2
      · subst h2
        rcases hp01 with hp0 | hp1
        · rw [hp0] at hwr hpr; exact ⟨Or.inr (Or.inl (by somega)), by somega⟩
        · rw [hp1] at hwr; exact ⟨Or.inl (hasBig_of_W_pos specFam3 _ (by somega)), by somega⟩
      · by_cases h3 : h = 3
        · subst h3
          have hqr := qCount_replace_delta specFam3 pre post 3 [2] 0 1
            (by simp [specFam3]) (by simp [qCount, countBool, specFam3])
          exact ⟨Or.inr (Or.inr (by somega)), by somega⟩
        · have h4 : h ≥ 4 := by omega
          have hb' : hasBig specFam3 (pre ++ [h - 1] ++ post) := by
            rw [hasBig_replace_iff specFam3 pre post h [h - 1]]
            exact Or.inr (Or.inl ⟨h - 1, List.Mem.head [], by simp [specFam3]; omega⟩)
          have hd := f3_delta_sub1_ge (par specFam3 (pre ++ h :: post)) h hp01 h4
          exact ⟨Or.inl hb', by omega⟩
    | take1_2 _ _ _ b _ _ _ => cases b
    | take2_0 _ =>
      have hwr := W_fam3_nil pre post 2
      exact ⟨Or.inl (hasBig_of_W_pos specFam3 _ (by somega)), by somega⟩
    | take2_1 _ b _ => cases b
    | take2_2 _ _ _ b _ _ _ => cases b

private theorem fam3_rWin (M : List Nat) (_hpos : AllPos M)
    (hw : W specFam3 M ≤ -1) :
    ∃ M', Move ⟨3, 1⟩ M M' ∧ ¬ spaLWin specFam3 M' := by
  by_cases hb : hasBig specFam3 M
  · rcases hb with ⟨h, hmem, hhb⟩; simp [specFam3] at hhb
    rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
    refine ⟨pre ++ [h - 1] ++ post, Move.mk pre post h [h - 1] (HeapMove.take1_1 h rfl (by omega)), ?_⟩
    intro hl; have hwr := W_fam3_one pre post h (h - 1)
    have hd := f3_delta_sub1_le0 (par specFam3 (pre ++ h :: post)) h (par_eq_zero_or_one specFam3 _) hhb
    have := hl.2; omega
  · have hs0 := sSum_eq_zero_of_not_hasBig specFam3 M hb
    have hp01 := par_eq_zero_or_one specFam3 M
    have hqp : qCount specFam3 M + par specFam3 M ≥ 1 := by unfold W at hw; omega
    rcases hp01 with hp0 | hp1
    · have hqpos : qCount specFam3 M ≥ 1 := by omega
      rcases exists_mem_of_countBool_pos (show countBool specFam3.isQ M > 0 from hqpos) with ⟨h, hmem, hhq⟩
      simp [specFam3] at hhq; subst hhq
      rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
      by_cases hq1 : qCount specFam3 (pre ++ 2 :: post) = 1
      · refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] (HeapMove.take2_0 rfl), ?_⟩
        intro hl
        have hb' := hasBig_after_nil_neg specFam3 pre post 2 hb
        have hpr := par_replace_delta specFam3 pre post 2 [] 0 0 (by simp [specFam3]) rfl
        have hqr := qCount_replace_delta specFam3 pre post 2 [] 1 0 (by simp [specFam3]) rfl
        rcases hl.1 with h1 | h2 | h3
        · exact hb' h1
        · omega
        · omega
      · have hq2 : qCount specFam3 (pre ++ 2 :: post) ≥ 2 := by omega
        refine ⟨pre ++ [1] ++ post, Move.mk pre post 2 [1] (HeapMove.take1_1 2 rfl (by omega)), ?_⟩
        intro hl
        have hwr := W_fam3_one pre post 2 1
        have hw_le : W specFam3 (pre ++ 2 :: post) ≤ -2 := by unfold W; rw [hs0, hp0]; somega
        rw [hp0] at hwr; have := hl.2; somega
    · by_cases hq0 : qCount specFam3 M = 0
      · rcases exists_mem_of_countBool_pos (by unfold par at hp1; omega : countBool specFam3.isPar M > 0) with ⟨h, hmem, hhp⟩
        simp [specFam3] at hhp; subst hhp
        rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
        refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] (HeapMove.take1_0 rfl), ?_⟩
        intro hl
        have hb' := hasBig_after_nil_neg specFam3 pre post 1 hb
        have hpr := par_replace_delta specFam3 pre post 1 [] 1 0 (by simp [specFam3]) rfl
        have hqr := qCount_replace_delta specFam3 pre post 1 [] 0 0 (by simp [specFam3]) rfl
        rcases hl.1 with h1 | h2 | h3
        · exact hb' h1
        · omega
        · omega
      · by_cases hq1 : qCount specFam3 M = 1
        · rcases exists_mem_of_countBool_pos (show countBool specFam3.isQ M > 0 by unfold qCount at hq1; omega) with ⟨h, hmem, hhq⟩
          simp [specFam3] at hhq; subst hhq
          rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
          refine ⟨pre ++ [1] ++ post, Move.mk pre post 2 [1] (HeapMove.take1_1 2 rfl (by omega)), ?_⟩
          intro hl
          have hb' := hasBig_after_singleton_neg specFam3 pre post 2 1 hb (by simp [specFam3])
          have hpr := par_replace_delta specFam3 pre post 2 [1] 0 1 (by simp [specFam3]) (by simp [countBool, specFam3])
          have hqr := qCount_replace_delta specFam3 pre post 2 [1] 1 0 (by simp [specFam3]) (by simp [qCount, countBool, specFam3])
          rcases hl.1 with h1 | h2 | h3
          · exact hb' h1
          · omega
          · omega
        · have hq2 : qCount specFam3 M ≥ 2 := by omega
          rcases exists_mem_of_countBool_pos (by unfold par at hp1; omega : countBool specFam3.isPar M > 0) with ⟨h, hmem, hhp⟩
          simp [specFam3] at hhp; subst hhp
          rcases exists_split_of_mem hmem with ⟨pre, post, heq⟩; subst heq
          refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] (HeapMove.take1_0 rfl), ?_⟩
          intro hl
          have hwr := W_fam3_nil pre post 1
          have hw_le : W specFam3 (pre ++ 1 :: post) ≤ -3 := by unfold W; rw [hs0, hp1]; somega
          rw [hp1] at hwr; have := hl.2; somega

/-! ## Theorem 2: Unconditional All-`h` Classification of All 6 Games -/

theorem thm_045_022 : ∀ M : List Nat, AllPos M → HasOutcome game_045_022 M (spaOutcome specFam1 M) :=
  fun M hp => (spa_soundness_and_completeness game_045_022 specFam1
    fam1_lWin_045 fam1_lLoss_045 fam1_rWin_022 fam1_rLoss_022 M hp).2.2

theorem thm_045_023 : ∀ M : List Nat, AllPos M → HasOutcome game_045_023 M (spaOutcome specFam1 M) :=
  fun M hp => (spa_soundness_and_completeness game_045_023 specFam1
    fam1_lWin_045 fam1_lLoss_045 fam1_rWin_023 fam1_rLoss_023 M hp).2.2

theorem thm_047_022 : ∀ M : List Nat, AllPos M → HasOutcome game_047_022 M (spaOutcome specFam1 M) :=
  fun M hp => (spa_soundness_and_completeness game_047_022 specFam1
    fam1_lWin_047 fam1_lLoss_047 fam1_rWin_022 fam1_rLoss_022 M hp).2.2

theorem thm_047_023 : ∀ M : List Nat, AllPos M → HasOutcome game_047_023 M (spaOutcome specFam1 M) :=
  fun M hp => (spa_soundness_and_completeness game_047_023 specFam1
    fam1_lWin_047 fam1_lLoss_047 fam1_rWin_023 fam1_rLoss_023 M hp).2.2

theorem thm_057_033 : ∀ M : List Nat, AllPos M → HasOutcome game_057_033 M (spaOutcome specFam2 M) :=
  fun M hp => (spa_soundness_and_completeness game_057_033 specFam2
    fam2_lWin fam2_lLoss fam2_rWin fam2_rLoss M hp).2.2

theorem thm_057_031 : ∀ M : List Nat, AllPos M → HasOutcome game_057_031 M (spaOutcome specFam3 M) :=
  fun M hp => (spa_soundness_and_completeness game_057_031 specFam3
    fam3_lWin fam3_lLoss fam3_rWin fam3_rLoss M hp).2.2

end PartizanOctal
