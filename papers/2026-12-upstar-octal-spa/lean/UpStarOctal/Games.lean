import UpStarOctal.Core
import UpStarOctal.UpStarSPA

namespace UpStarOctal

/-! ## Concrete Game Definitions and Up-Star SPA Specifications -/

/-- Partizan octal game `0.53:0.31`. -/
def game_053_031 : PartizanGame := ⟨⟨5, 3⟩, ⟨3, 1⟩⟩

/-- Partizan octal game `0.55:0.31`. -/
def game_055_031 : PartizanGame := ⟨⟨5, 5⟩, ⟨3, 1⟩⟩

/-- Weight function for `0.53:0.31`: `w(1)=0, w(2)=-1, w(3)=0, w(h)=h-4` for `h≥4`. -/
def w53 (h : Nat) : Int :=
  if h ≤ 1 then 0 else if h = 2 then -1 else if h = 3 then 0 else (h : Int) - 4

/-- Weight function for `0.55:0.31`: `w(1)=0, w(2)=-1, w(3)=0, w(4)=1, w(h)=h-5` for `h≥5`. -/
def w55 (h : Nat) : Int :=
  if h ≤ 1 then 0 else if h = 2 then -1 else if h = 3 then 0 else if h = 4 then 1 else (h : Int) - 5

/-- Up-Star SPA specification for `0.53:0.31`. -/
def spec_053_031 : UpStarSpec where
  w := w53
  isOne h := h == 1
  cwt h := if h == 3 then 1 else 0

/-- Up-Star SPA specification for `0.55:0.31`. -/
def spec_055_031 : UpStarSpec where
  w := w55
  isOne h := h == 1
  cwt h := if h == 3 then 1 else if h == 4 then 2 else 0

/-! ## Shared Helper Lemmas -/

private theorem ones_pos_of_odd_W_even {spec : UpStarSpec} {M : List Nat}
    (hodd : par spec M = true) (hparW : W spec M % 2 = 0) : ones spec M ≥ 1 := by
  rw [par_eq_true_iff] at hodd; omega

private theorem W_nonneg_of_no_two (spec : UpStarSpec) {M : List Nat}
    (hpos : AllPos M) (hw_ge : ∀ h, h ≥ 1 → h ≠ 2 → spec.w h ≥ 0)
    (hno2 : 2 ∉ M) : W spec M ≥ 0 := by
  induction M with
  | nil => simp [W]
  | cons x xs ih =>
    have ⟨hxpos, hxspos⟩ := allPos_cons.mp hpos
    have hxne2 : x ≠ 2 := fun heq => hno2 (heq ▸ List.Mem.head xs)
    have hno2' : 2 ∉ xs := fun hm => hno2 (List.Mem.tail x hm)
    have := hw_ge x hxpos hxne2
    have := ih hxspos hno2'
    simp [W]; omega

private theorem has_mem_w_eq_one_of_no_two (spec : UpStarSpec) {M : List Nat}
    (hpos : AllPos M) (hw_ge : ∀ h, h ≥ 1 → h ≠ 2 → spec.w h ≥ 0)
    (hno2 : 2 ∉ M) (hW : W spec M = 1) : ∃ h ∈ M, spec.w h = 1 := by
  induction M with
  | nil => simp [W] at hW
  | cons x xs ih =>
    have ⟨hxpos, hxspos⟩ := allPos_cons.mp hpos
    have hxne2 : x ≠ 2 := fun heq => hno2 (heq ▸ List.Mem.head xs)
    have hno2' : 2 ∉ xs := fun hm => hno2 (List.Mem.tail x hm)
    have hwx : spec.w x ≥ 0 := hw_ge x hxpos hxne2
    have hWxs : W spec xs ≥ 0 := W_nonneg_of_no_two spec hxspos hw_ge hno2'
    simp [W] at hW
    by_cases h1 : spec.w x = 1
    · exact ⟨x, List.Mem.head xs, h1⟩
    · rcases ih hxspos hno2' (by omega) with ⟨h, hh, hwh⟩
      exact ⟨h, List.Mem.tail x hh, hwh⟩

/-- Helper lemma: updating `(W, par, rawC)` across a single-heap replacement `h ↦ nh`. -/
private theorem replace_state (spec : UpStarSpec) (pre post : List Nat) (h : Nat) (nh : List Nat)
    (dw : Int) (dp : Bool) (dc : Int)
    (hdw : W spec nh - spec.w h = dw)
    (hdp : (((W spec nh - spec.w h) +
      ((ones spec nh : Int) - (if spec.isOne h then (1 : Int) else 0))) % 2 != 0) = dp)
    (hdc : (rawC spec nh : Int) - (spec.cwt h : Int) = dc) :
    W spec (pre ++ nh ++ post) = W spec (pre ++ h :: post) + dw ∧
    par spec (pre ++ nh ++ post) = (if dp then !(par spec (pre ++ h :: post)) else par spec (pre ++ h :: post)) ∧
    (rawC spec (pre ++ nh ++ post) : Int) = (rawC spec (pre ++ h :: post) : Int) + dc := by
  refine ⟨?_, ?_, ?_⟩
  · have := W_replace spec pre post h nh; omega
  · have hp := par_replace_delta spec pre post h nh
    rw [hp]
    dsimp only
    cases dp
    · have : ((W spec nh - spec.w h) +
        ((ones spec nh : Int) - (if spec.isOne h then (1 : Int) else 0))) % 2 = 0 := by
        simp only [bne_eq_false_iff_eq] at hdp; exact hdp
      simp [this]
    · have : ((W spec nh - spec.w h) +
        ((ones spec nh : Int) - (if spec.isOne h then (1 : Int) else 0))) % 2 ≠ 0 := by
        simp only [bne_iff_ne, ne_eq] at hdp; exact hdp
      simp [this]
  · have := rawC_replace spec pre post h nh; omega

/-! ## All-`h` Move-Delta Lemmas for `0.53:0.31` -/

private theorem w53_ge_zero {h : Nat} (_hh : h ≥ 1) (hne2 : h ≠ 2) : w53 h ≥ 0 := by
  unfold w53; omega

private theorem l_delta_053_le_zero_of_ne_two {h : Nat} {nh : List Nat}
    (hm : OctalMove game_053_031.left h nh) (hne2 : h ≠ 2) :
    W spec_053_031 nh - spec_053_031.w h ≤ 0 := by
  cases hm with
  | take1_0 _ => simp [W, spec_053_031, w53]
  | take1_1 _ hb _ => simp [game_053_031, OctalRules.bit1] at hb
  | take1_2 h a b _ ha hb hab => simp [W, spec_053_031, w53]; split <;> split <;> omega
  | take2_0 _ => exact absurd rfl hne2
  | take2_1 h _ hh => simp [W, spec_053_031, w53]; omega
  | take2_2 _ _ _ hb _ _ _ => simp [game_053_031, OctalRules.bit2] at hb

private theorem l_delta_053_le_neg1_of_ge4 {h : Nat} {nh : List Nat}
    (hm : OctalMove game_053_031.left h nh) (hge : h ≥ 4) :
    W spec_053_031 nh - spec_053_031.w h ≤ -1 := by
  cases hm with
  | take1_0 _ => omega
  | take1_1 _ hb _ => simp [game_053_031, OctalRules.bit1] at hb
  | take1_2 h a b _ ha hb hab => simp [W, spec_053_031, w53]; omega
  | take2_0 _ => omega
  | take2_1 h _ hh => simp [W, spec_053_031, w53]; omega
  | take2_2 _ _ _ hb _ _ _ => simp [game_053_031, OctalRules.bit2] at hb

private theorem r_delta_053_ge_neg1 {h : Nat} {nh : List Nat}
    (hm : OctalMove game_053_031.right h nh) :
    W spec_053_031 nh - spec_053_031.w h ≥ -1 := by
  cases hm with
  | take1_0 _ => simp [W, spec_053_031, w53]
  | take1_1 h _ hh => simp [W, spec_053_031, w53]; omega
  | take1_2 _ _ _ hb _ _ _ => simp [game_053_031, OctalRules.bit2] at hb
  | take2_0 _ => simp [W, spec_053_031, w53]
  | take2_1 _ hb _ => simp [game_053_031, OctalRules.bit1] at hb
  | take2_2 _ _ _ hb _ _ _ => simp [game_053_031, OctalRules.bit2] at hb

private theorem l_delta_053_one {nh : List Nat} (hm : OctalMove game_053_031.left 1 nh) : nh = [] := by
  cases hm with
  | take1_0 _ => rfl
  | take1_1 _ hb _ => simp [game_053_031, OctalRules.bit1] at hb
  | take1_2 _ _ _ _ ha hb hab => omega
  | take2_1 _ _ hh => omega
  | take2_2 _ _ _ hb _ _ _ => simp [game_053_031, OctalRules.bit2] at hb

private theorem l_delta_053_two {nh : List Nat} (hm : OctalMove game_053_031.left 2 nh) : nh = [] := by
  cases hm with
  | take1_1 _ hb _ => simp [game_053_031, OctalRules.bit1] at hb
  | take1_2 _ _ _ _ ha hb hab => omega
  | take2_0 _ => rfl
  | take2_1 _ _ hh => omega
  | take2_2 _ _ _ hb _ _ _ => simp [game_053_031, OctalRules.bit2] at hb

private theorem r_delta_053_two {nh : List Nat} (hm : OctalMove game_053_031.right 2 nh) :
    nh = [] ∨ nh = [1] := by
  cases hm with
  | take1_1 _ _ _ => exact Or.inr rfl
  | take1_2 _ _ _ hb _ _ _ => simp [game_053_031, OctalRules.bit2] at hb
  | take2_0 _ => exact Or.inl rfl
  | take2_1 _ hb _ => simp [game_053_031, OctalRules.bit1] at hb
  | take2_2 _ _ _ hb _ _ _ => simp [game_053_031, OctalRules.bit2] at hb

/-! ## Move Constructors for `0.53:0.31` -/

private theorem l_053_1 : OctalMove game_053_031.left 1 [] := OctalMove.take1_0 rfl
private theorem l_053_2 : OctalMove game_053_031.left 2 [] := OctalMove.take2_0 rfl
private theorem l_053_3_11 : OctalMove game_053_031.left 3 [1, 1] :=
  OctalMove.take1_2 3 1 1 rfl (by omega) (by omega) (by omega)
private theorem l_053_5_3 : OctalMove game_053_031.left 5 [3] := OctalMove.take2_1 5 rfl (by omega)
private theorem l_053_5_13 : OctalMove game_053_031.left 5 [1, 3] :=
  OctalMove.take1_2 5 1 3 rfl (by omega) (by omega) (by omega)
private theorem l_053_sub2 (h : Nat) (hh : h ≥ 6) : OctalMove game_053_031.left h [h - 2] :=
  OctalMove.take2_1 h rfl (by omega)
private theorem l_053_split (h : Nat) (hh : h ≥ 6) : OctalMove game_053_031.left h [1, h - 2] :=
  OctalMove.take1_2 h 1 (h - 2) rfl (by omega) (by omega) (by omega)

private theorem r_053_1 : OctalMove game_053_031.right 1 [] := OctalMove.take1_0 rfl
private theorem r_053_2 : OctalMove game_053_031.right 2 [] := OctalMove.take2_0 rfl
private theorem r_053_2_1 : OctalMove game_053_031.right 2 [1] := OctalMove.take1_1 2 rfl (by omega)
private theorem r_053_3_2 : OctalMove game_053_031.right 3 [2] := OctalMove.take1_1 3 rfl (by omega)
private theorem r_053_sub1 (h : Nat) (hh : h ≥ 5) : OctalMove game_053_031.right h [h - 1] :=
  OctalMove.take1_1 h rfl (by omega)

/-! ## Four Local Obligations for `0.53:0.31` -/

private theorem lWin_step_053 (M : List Nat) (hpos : AllPos M) (hlw : LWin spec_053_031 M) :
    ∃ M', MoveL game_053_031 M M' ∧ ¬ RWin spec_053_031 M' := by
  by_cases hW0c : W spec_053_031 M = 0 ∧ par spec_053_031 M = false ∧ cVal spec_053_031 M ≥ 1
  · have hraw : rawC spec_053_031 M > 0 := by unfold cVal at hW0c; omega
    rcases exists_mem_of_rawC_pos spec_053_031 hraw with ⟨h, hh, hch⟩
    have hh3 : h = 3 := by dsimp [spec_053_031] at hch; split at hch <;> simp_all
    subst hh3
    rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
    subst hEq
    refine ⟨pre ++ [1, 1] ++ post, Move.mk pre post 3 [1, 1] l_053_3_11, ?_⟩
    have ⟨hw, hp, _⟩ := replace_state spec_053_031 pre post 3 [1, 1] 0 false (-1)
      (by simp [W, spec_053_031, w53])
      (by simp [W, ones, spec_053_031, w53])
      (by simp [rawC, spec_053_031])
    unfold RWin; rw [hp]; simp_all
  · by_cases h2 : 2 ∈ M
    · rcases exists_split_of_mem h2 with ⟨pre, post, hEq⟩
      subst hEq
      refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] l_053_2, ?_⟩
      have ⟨hw, hp, _⟩ := replace_state spec_053_031 pre post 2 [] 1 true 0
        (by simp [W, spec_053_031, w53])
        (by simp [W, ones, spec_053_031, w53])
        (by simp [rawC, spec_053_031])
      unfold LWin at hlw; unfold RWin; rw [hp]
      unfold cVal at *; cases hpm : par spec_053_031 (pre ++ 2 :: post) <;> simp_all <;> omega
    · unfold LWin at hlw
      by_cases hW0p : W spec_053_031 M = 0 ∧ par spec_053_031 M = true
      · have ho : ones spec_053_031 M ≥ 1 := ones_pos_of_odd_W_even hW0p.2 (by rw [hW0p.1]; decide)
        rcases exists_mem_of_ones_pos spec_053_031 ho with ⟨h, hh, h1⟩
        have hh1 : h = 1 := by dsimp [spec_053_031] at h1; simpa using h1
        subst hh1
        rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
        subst hEq
        refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] l_053_1, ?_⟩
        have ⟨hw, hp, _⟩ := replace_state spec_053_031 pre post 1 [] 0 true 0
          (by simp [W, spec_053_031, w53])
          (by simp [W, ones, spec_053_031, w53])
          (by simp [rawC, spec_053_031])
        unfold RWin; rw [hp, hW0p.2]; simp_all; try omega
      · have hWge0 : W spec_053_031 M ≥ 0 := W_nonneg_of_no_two spec_053_031 hpos (fun _ => w53_ge_zero) h2
        have hWge1 : W spec_053_031 M ≥ 1 := by
          rcases hlw with h | h | h
          · exact h
          · cases hp : par spec_053_031 M <;> simp_all
          · omega
        by_cases hW1 : W spec_053_031 M = 1
        · rcases has_mem_w_eq_one_of_no_two spec_053_031 hpos (fun _ => w53_ge_zero) h2 hW1 with ⟨h, hh, hwh⟩
          have hh5 : h = 5 := by dsimp [spec_053_031, w53] at hwh; omega
          subst hh5
          rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
          subst hEq
          cases hpm : par spec_053_031 (pre ++ 5 :: post)
          · refine ⟨pre ++ [1, 3] ++ post, Move.mk pre post 5 [1, 3] l_053_5_13, ?_⟩
            have ⟨hw, hp, _⟩ := replace_state spec_053_031 pre post 5 [1, 3] (-1) false 1
              (by simp [W, spec_053_031, w53])
              (by simp [W, ones, spec_053_031, w53])
              (by simp [rawC, spec_053_031])
            unfold RWin; rw [hp, hpm]; simp_all; try omega
          · refine ⟨pre ++ [3] ++ post, Move.mk pre post 5 [3] l_053_5_3, ?_⟩
            have ⟨hw, hp, _⟩ := replace_state spec_053_031 pre post 5 [3] (-1) true 1
              (by simp [W, spec_053_031, w53])
              (by simp [W, ones, spec_053_031, w53])
              (by simp [rawC, spec_053_031])
            unfold RWin; rw [hp, hpm]; simp_all; try omega
        · rcases exists_mem_of_W_pos spec_053_031 (M := M) (by omega) with ⟨h, hh, hwh⟩
          have hge5 : h ≥ 5 := by dsimp [spec_053_031, w53] at hwh; omega
          rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
          subst hEq
          by_cases hh5 : h = 5
          · subst hh5
            cases hpm : par spec_053_031 (pre ++ 5 :: post)
            · refine ⟨pre ++ [1, 3] ++ post, Move.mk pre post 5 [1, 3] l_053_5_13, ?_⟩
              have ⟨hw, hp, _⟩ := replace_state spec_053_031 pre post 5 [1, 3] (-1) false 1
                (by simp [W, spec_053_031, w53])
                (by simp [W, ones, spec_053_031, w53])
                (by simp [rawC, spec_053_031])
              unfold RWin; rw [hp, hpm]; simp_all; try omega
            · refine ⟨pre ++ [3] ++ post, Move.mk pre post 5 [3] l_053_5_3, ?_⟩
              have ⟨hw, hp, _⟩ := replace_state spec_053_031 pre post 5 [3] (-1) true 1
                (by simp [W, spec_053_031, w53])
                (by simp [W, ones, spec_053_031, w53])
                (by simp [rawC, spec_053_031])
              unfold RWin; rw [hp, hpm]; simp_all; try omega
          · have hge6 : h ≥ 6 := by omega
            cases hpm : par spec_053_031 (pre ++ h :: post)
            · refine ⟨pre ++ [h - 2] ++ post, Move.mk pre post h [h - 2] (l_053_sub2 h hge6), ?_⟩
              have ⟨hw, hp, _⟩ := replace_state spec_053_031 pre post h [h - 2] (-2) false 0
                (by simp [W, spec_053_031, w53]; omega)
                (by simp only [W, ones, spec_053_031, w53, List.filter_cons, List.filter_nil, beq_iff_eq, show ¬(h - 2 ≤ 1) by omega, show ¬(h - 2 = 2) by omega, show ¬(h - 2 = 3) by omega, show ¬(h - 2 = 1) by omega, show ¬(h ≤ 1) by omega, show ¬(h = 2) by omega, show ¬(h = 3) by omega, show ¬(h = 1) by omega, ite_false, List.length_nil, Int.ofNat_zero]; have hsub : ((h - 2 : Nat) : Int) - 4 + 0 - ((h : Int) - 4) + (0 - 0) = -2 := (by omega); rw [hsub]; decide)
                (by simp only [rawC, spec_053_031, beq_iff_eq, show ¬(h - 2 = 3) by omega, show ¬(h = 3) by omega, ite_false]; omega)
              unfold RWin; rw [hp, hpm]; simp_all; try omega
            · refine ⟨pre ++ [1, h - 2] ++ post, Move.mk pre post h [1, h - 2] (l_053_split h hge6), ?_⟩
              have ⟨hw, hp, _⟩ := replace_state spec_053_031 pre post h [1, h - 2] (-2) true 0
                (by simp [W, spec_053_031, w53]; omega)
                (by simp only [W, ones, spec_053_031, w53, List.filter_cons, List.filter_nil, beq_iff_eq, show ¬(h - 2 ≤ 1) by omega, show ¬(h - 2 = 2) by omega, show ¬(h - 2 = 3) by omega, show ¬(h - 2 = 1) by omega, show ¬(h ≤ 1) by omega, show ¬(h = 2) by omega, show ¬(h = 3) by omega, show ¬(h = 1) by omega, ite_false, ite_true, List.length_cons, List.length_nil, Nat.zero_add, Int.ofNat_one, Nat.le_refl]; have hsub : (0 : Int) + (((h - 2 : Nat) : Int) - 4 + 0) - ((h : Int) - 4) + (1 - 0) = -1 := (by omega); rw [hsub]; decide)
                (by simp only [rawC, spec_053_031, beq_iff_eq, show ¬(1 = 3) by decide, show ¬(h - 2 = 3) by omega, show ¬(h = 3) by omega, ite_false]; omega)
              unfold RWin; rw [hp, hpm]; simp_all; try omega

private theorem lLoss_step_053 (M : List Nat) (_hpos : AllPos M) (hnlw : ¬ LWin spec_053_031 M)
    (M' : List Nat) (hm : MoveL game_053_031 M M') : RWin spec_053_031 M' := by
  unfold LWin at hnlw
  cases hm with
  | mk pre post h nh hmv =>
    by_cases h2 : h = 2
    · subst h2
      have hnh := l_delta_053_two hmv; subst hnh
      have ⟨hw, hp, _⟩ := replace_state spec_053_031 pre post 2 [] 1 true 0
        (by simp [W, spec_053_031, w53])
        (by simp [W, ones, spec_053_031, w53])
        (by simp [rawC, spec_053_031])
      unfold RWin; rw [hp]
      unfold cVal at *; cases hpm : par spec_053_031 (pre ++ 2 :: post) <;> simp_all <;> omega
    · have hd := l_delta_053_le_zero_of_ne_two hmv h2
      have hw := W_replace spec_053_031 pre post h nh
      by_cases hWneg : W spec_053_031 (pre ++ h :: post) ≤ -1
      · unfold RWin; omega
      · have hW0 : W spec_053_031 (pre ++ h :: post) = 0 := by omega
        have hp0 : par spec_053_031 (pre ++ h :: post) = false := by
          cases hpm : par spec_053_031 (pre ++ h :: post) <;> simp_all
        have hc0 : cVal spec_053_031 (pre ++ h :: post) = 0 := by omega
        have hne3 : h ≠ 3 := by
          intro h3; subst h3
          unfold cVal at hc0
          simp [rawC_append, rawC_cons, spec_053_031] at hc0
        by_cases h1 : h = 1
        · subst h1
          have hnh := l_delta_053_one hmv; subst hnh
          have ⟨hw', hp', _⟩ := replace_state spec_053_031 pre post 1 [] 0 true 0
            (by simp [W, spec_053_031, w53])
            (by simp [W, ones, spec_053_031, w53])
            (by simp [rawC, spec_053_031])
          unfold RWin; rw [hp', hp0]; simp_all; try omega
        · have hge4 : h ≥ 4 := by have := octalMove_src_pos hmv; omega
          have hd_neg := l_delta_053_le_neg1_of_ge4 hmv hge4
          unfold RWin; omega

private theorem rWin_step_053 (M : List Nat) (hpos : AllPos M) (hrw : RWin spec_053_031 M) :
    ∃ M', MoveR game_053_031 M M' ∧ ¬ LWin spec_053_031 M' := by
  unfold RWin at hrw
  by_cases hW1 : W spec_053_031 M = 1 ∧ par spec_053_031 M = true ∧ cVal spec_053_031 M ≤ 1
  · by_cases hc1 : rawC spec_053_031 M > 0
    · rcases exists_mem_of_rawC_pos spec_053_031 hc1 with ⟨h, hh, hch⟩
      have hh3 : h = 3 := by dsimp [spec_053_031] at hch; split at hch <;> simp_all
      subst hh3
      rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
      subst hEq
      refine ⟨pre ++ [2] ++ post, Move.mk pre post 3 [2] r_053_3_2, ?_⟩
      have ⟨hw, hp, hrc⟩ := replace_state spec_053_031 pre post 3 [2] (-1) true (-1)
        (by simp [W, spec_053_031, w53])
        (by simp [W, ones, spec_053_031, w53])
        (by simp [rawC, spec_053_031])
      unfold LWin cVal at *; rw [hp, hW1.2.1]; simp_all; try omega
    · rcases exists_mem_of_W_pos spec_053_031 (M := M) (by have := hW1.1; omega) with ⟨h, hh, hwh⟩
      have hge5 : h ≥ 5 := by dsimp [spec_053_031, w53] at hwh; omega
      rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
      subst hEq
      refine ⟨pre ++ [h - 1] ++ post, Move.mk pre post h [h - 1] (r_053_sub1 h hge5), ?_⟩
      have ⟨hw, hp, hrc⟩ := replace_state spec_053_031 pre post h [h - 1] (-1) true 0
        (by simp [W, spec_053_031, w53]; omega)
        (by simp only [W, ones, spec_053_031, w53, List.filter_cons, List.filter_nil, beq_iff_eq, show ¬(h - 1 ≤ 1) by omega, show ¬(h - 1 = 2) by omega, show ¬(h - 1 = 3) by omega, show ¬(h - 1 = 1) by omega, show ¬(h ≤ 1) by omega, show ¬(h = 2) by omega, show ¬(h = 3) by omega, show ¬(h = 1) by omega, ite_false, List.length_nil, Int.ofNat_zero]; have hsub : ((h - 1 : Nat) : Int) - 4 + 0 - ((h : Int) - 4) + (0 - 0) = -1 := (by omega); rw [hsub]; decide)
        (by simp only [rawC, spec_053_031, beq_iff_eq, show ¬(h - 1 = 3) by omega, show ¬(h = 3) by omega, ite_false]; omega)
      unfold LWin cVal at *; rw [hp, hW1.2.1]; simp_all; try omega
  · by_cases hW0 : W spec_053_031 M = 0 ∧ par spec_053_031 M = true
    · by_cases hc1 : rawC spec_053_031 M > 0
      · rcases exists_mem_of_rawC_pos spec_053_031 hc1 with ⟨h, hh, hch⟩
        have hh3 : h = 3 := by dsimp [spec_053_031] at hch; split at hch <;> simp_all
        subst hh3
        rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
        subst hEq
        refine ⟨pre ++ [2] ++ post, Move.mk pre post 3 [2] r_053_3_2, ?_⟩
        have ⟨hw, hp, _⟩ := replace_state spec_053_031 pre post 3 [2] (-1) true (-1)
          (by simp [W, spec_053_031, w53])
          (by simp [W, ones, spec_053_031, w53])
          (by simp [rawC, spec_053_031])
        unfold LWin; rw [hp, hW0.2]; simp_all; try omega
      · have ho : ones spec_053_031 M ≥ 1 := ones_pos_of_odd_W_even hW0.2 (by rw [hW0.1]; decide)
        rcases exists_mem_of_ones_pos spec_053_031 ho with ⟨h, hh, h1⟩
        have hh1 : h = 1 := by dsimp [spec_053_031] at h1; simpa using h1
        subst hh1
        rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
        subst hEq
        refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] r_053_1, ?_⟩
        have ⟨hw, hp, hrc⟩ := replace_state spec_053_031 pre post 1 [] 0 true 0
          (by simp [W, spec_053_031, w53])
          (by simp [W, ones, spec_053_031, w53])
          (by simp [rawC, spec_053_031])
        unfold LWin cVal; rw [hp, hW0.2]; simp_all; try omega
    · have hWneg : W spec_053_031 M ≤ -1 := by
        rcases hrw with h | h | h
        · exact h
        · exact absurd h hW0
        · exact absurd h hW1
      rcases exists_mem_of_W_neg spec_053_031 (M := M) (by omega) with ⟨h, hh, hwh⟩
      have hh2 : h = 2 := by dsimp [spec_053_031, w53] at hwh; omega
      subst hh2
      by_cases hW_le3 : W spec_053_031 M ≤ -3
      · rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
        subst hEq
        refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] r_053_2, ?_⟩
        have ⟨hw, _, _⟩ := replace_state spec_053_031 pre post 2 [] 1 true 0
          (by simp [W, spec_053_031, w53])
          (by simp [W, ones, spec_053_031, w53])
          (by simp [rawC, spec_053_031])
        unfold LWin; omega
      · by_cases hW_eq2 : W spec_053_031 M = -2
        · rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
          subst hEq
          cases hpm : par spec_053_031 (pre ++ 2 :: post)
          · refine ⟨pre ++ [1] ++ post, Move.mk pre post 2 [1] r_053_2_1, ?_⟩
            have ⟨hw, hp, _⟩ := replace_state spec_053_031 pre post 2 [1] 1 false 0
              (by simp [W, spec_053_031, w53])
              (by simp [W, ones, spec_053_031, w53])
              (by simp [rawC, spec_053_031])
            unfold LWin; rw [hp, hpm]; simp_all; try omega
          · refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] r_053_2, ?_⟩
            have ⟨hw, hp, _⟩ := replace_state spec_053_031 pre post 2 [] 1 true 0
              (by simp [W, spec_053_031, w53])
              (by simp [W, ones, spec_053_031, w53])
              (by simp [rawC, spec_053_031])
            unfold LWin; rw [hp, hpm]; simp_all; try omega
        · by_cases hc1 : rawC spec_053_031 M > 0
          · rcases exists_mem_of_rawC_pos spec_053_031 hc1 with ⟨h3, hh3m, hch3⟩
            have hh3 : h3 = 3 := by dsimp [spec_053_031] at hch3; split at hch3 <;> simp_all
            subst hh3
            rcases exists_split_of_mem hh3m with ⟨pre, post, hEq⟩
            subst hEq
            refine ⟨pre ++ [2] ++ post, Move.mk pre post 3 [2] r_053_3_2, ?_⟩
            have ⟨hw, _, _⟩ := replace_state spec_053_031 pre post 3 [2] (-1) true (-1)
              (by simp [W, spec_053_031, w53])
              (by simp [W, ones, spec_053_031, w53])
              (by simp [rawC, spec_053_031])
            unfold LWin; omega
          · rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
            subst hEq
            cases hpm : par spec_053_031 (pre ++ 2 :: post)
            · refine ⟨pre ++ [1] ++ post, Move.mk pre post 2 [1] r_053_2_1, ?_⟩
              have ⟨hw, hp, hrc⟩ := replace_state spec_053_031 pre post 2 [1] 1 false 0
                (by simp [W, spec_053_031, w53])
                (by simp [W, ones, spec_053_031, w53])
                (by simp [rawC, spec_053_031])
              unfold LWin cVal; rw [hp, hpm]; simp_all; try omega
            · refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] r_053_2, ?_⟩
              have ⟨hw, hp, hrc⟩ := replace_state spec_053_031 pre post 2 [] 1 true 0
                (by simp [W, spec_053_031, w53])
                (by simp [W, ones, spec_053_031, w53])
                (by simp [rawC, spec_053_031])
              unfold LWin cVal; rw [hp, hpm]; simp_all; try omega

private theorem rLoss_step_053 (M : List Nat) (_hpos : AllPos M) (hnrw : ¬ RWin spec_053_031 M)
    (M' : List Nat) (hm : MoveR game_053_031 M M') : LWin spec_053_031 M' := by
  unfold RWin at hnrw
  cases hm with
  | mk pre post h nh hmv =>
    by_cases h2 : h = 2
    · subst h2
      rcases r_delta_053_two hmv with hnh | hnh <;> subst hnh
      · have ⟨hw, _, _⟩ := replace_state spec_053_031 pre post 2 [] 1 true 0
          (by simp [W, spec_053_031, w53])
          (by simp [W, ones, spec_053_031, w53])
          (by simp [rawC, spec_053_031])
        unfold LWin; omega
      · have ⟨hw, _, _⟩ := replace_state spec_053_031 pre post 2 [1] 1 false 0
          (by simp [W, spec_053_031, w53])
          (by simp [W, ones, spec_053_031, w53])
          (by simp [rawC, spec_053_031])
        unfold LWin; omega
    · by_cases hWge2 : W spec_053_031 (pre ++ h :: post) ≥ 2
      · have hd_ge := r_delta_053_ge_neg1 hmv
        have hw := W_replace spec_053_031 pre post h nh
        unfold LWin; omega
      · by_cases hW1 : W spec_053_031 (pre ++ h :: post) = 1
        · cases hmv with
          | take1_0 _ =>
            have ⟨hw, _, _⟩ := replace_state spec_053_031 pre post 1 [] 0 true 0
              (by simp [W, spec_053_031, w53])
              (by simp [W, ones, spec_053_031, w53])
              (by simp [rawC, spec_053_031])
            unfold LWin; omega
          | take1_1 h _ hh =>
            by_cases hh3 : h = 3
            · subst hh3
              have ⟨hw, hp, hrc⟩ := replace_state spec_053_031 pre post 3 [2] (-1) true (-1)
                (by simp [W, spec_053_031, w53])
                (by simp [W, ones, spec_053_031, w53])
                (by simp [rawC, spec_053_031])
              have hval : (3 - 1 : Nat) = 2 := rfl
              rw [hval]
              unfold LWin cVal at *
              cases hpm : par spec_053_031 (pre ++ 3 :: post) <;> rw [hp, hpm] <;> simp_all <;> omega
            · by_cases hh4 : h = 4
              · subst hh4
                have ⟨hw, _, _⟩ := replace_state spec_053_031 pre post 4 [3] 0 false 1
                  (by simp [W, spec_053_031, w53])
                  (by simp [W, ones, spec_053_031, w53])
                  (by simp [rawC, spec_053_031])
                have hval : (4 - 1 : Nat) = 3 := rfl
                rw [hval]; unfold LWin; omega
              · have hge5 : h ≥ 5 := by omega
                have ⟨hw, hp, hrc⟩ := replace_state spec_053_031 pre post h [h - 1] (-1) true 0
                  (by simp [W, spec_053_031, w53]; omega)
                  (by simp only [W, ones, spec_053_031, w53, List.filter_cons, List.filter_nil, beq_iff_eq, show ¬(h - 1 ≤ 1) by omega, show ¬(h - 1 = 2) by omega, show ¬(h - 1 = 3) by omega, show ¬(h - 1 = 1) by omega, show ¬(h ≤ 1) by omega, show ¬(h = 2) by omega, show ¬(h = 3) by omega, show ¬(h = 1) by omega, ite_false, List.length_nil, Int.ofNat_zero]; have hsub : ((h - 1 : Nat) : Int) - 4 + 0 - ((h : Int) - 4) + (0 - 0) = -1 := (by omega); rw [hsub]; decide)
                  (by simp only [rawC, spec_053_031, beq_iff_eq, show ¬(h - 1 = 3) by omega, show ¬(h = 3) by omega, ite_false]; omega)
                unfold LWin cVal at *
                cases hpm : par spec_053_031 (pre ++ h :: post) <;> rw [hp, hpm] <;> simp_all <;> omega
          | take1_2 _ _ _ hb _ _ _ => simp [game_053_031, OctalRules.bit2] at hb
          | take2_0 _ => exact absurd rfl h2
          | take2_1 _ hb _ => simp [game_053_031, OctalRules.bit1] at hb
          | take2_2 _ _ _ hb _ _ _ => simp [game_053_031, OctalRules.bit2] at hb
        · have hW0 : W spec_053_031 (pre ++ h :: post) = 0 := by omega
          have hp0 : par spec_053_031 (pre ++ h :: post) = false := by
            cases hpm : par spec_053_031 (pre ++ h :: post) <;> simp_all
          cases hmv with
          | take1_0 _ =>
            have ⟨hw, hp, _⟩ := replace_state spec_053_031 pre post 1 [] 0 true 0
              (by simp [W, spec_053_031, w53])
              (by simp [W, ones, spec_053_031, w53])
              (by simp [rawC, spec_053_031])
            unfold LWin; rw [hp, hp0]; simp_all; try omega
          | take1_1 h _ hh =>
            by_cases hh3 : h = 3
            · subst hh3
              have ⟨hw, hp, _⟩ := replace_state spec_053_031 pre post 3 [2] (-1) true (-1)
                (by simp [W, spec_053_031, w53])
                (by simp [W, ones, spec_053_031, w53])
                (by simp [rawC, spec_053_031])
              have hval : (3 - 1 : Nat) = 2 := rfl
              rw [hval]; unfold LWin; rw [hp, hp0]; simp_all; try omega
            · by_cases hh4 : h = 4
              · subst hh4
                have ⟨hw, hp, hrc⟩ := replace_state spec_053_031 pre post 4 [3] 0 false 1
                  (by simp [W, spec_053_031, w53])
                  (by simp [W, ones, spec_053_031, w53])
                  (by simp [rawC, spec_053_031])
                have hval : (4 - 1 : Nat) = 3 := rfl
                rw [hval]; unfold LWin cVal; rw [hp, hp0]; simp_all; try omega
              · have hge5 : h ≥ 5 := by omega
                have ⟨hw, hp, _⟩ := replace_state spec_053_031 pre post h [h - 1] (-1) true 0
                  (by simp [W, spec_053_031, w53]; omega)
                  (by simp only [W, ones, spec_053_031, w53, List.filter_cons, List.filter_nil, beq_iff_eq, show ¬(h - 1 ≤ 1) by omega, show ¬(h - 1 = 2) by omega, show ¬(h - 1 = 3) by omega, show ¬(h - 1 = 1) by omega, show ¬(h ≤ 1) by omega, show ¬(h = 2) by omega, show ¬(h = 3) by omega, show ¬(h = 1) by omega, ite_false, List.length_nil, Int.ofNat_zero]; have hsub : ((h - 1 : Nat) : Int) - 4 + 0 - ((h : Int) - 4) + (0 - 0) = -1 := (by omega); rw [hsub]; decide)
                  (by simp only [rawC, spec_053_031, beq_iff_eq, show ¬(h - 1 = 3) by omega, show ¬(h = 3) by omega, ite_false]; omega)
                unfold LWin; rw [hp, hp0]; simp_all; try omega
          | take1_2 _ _ _ hb _ _ _ => simp [game_053_031, OctalRules.bit2] at hb
          | take2_0 _ => exact absurd rfl h2
          | take2_1 _ hb _ => simp [game_053_031, OctalRules.bit1] at hb
          | take2_2 _ _ _ hb _ _ _ => simp [game_053_031, OctalRules.bit2] at hb

/-- Theorem 2(a): Unconditional All-`h` Classification of `0.53:0.31`. -/
theorem thm_053_031 :
    ∀ M, AllPos M →
      (WinsL game_053_031 M ↔ LWin spec_053_031 M) ∧
      (WinsR game_053_031 M ↔ RWin spec_053_031 M) ∧
      HasOutcome game_053_031 M (upStarOutcome spec_053_031 M) :=
  upstar_soundness_and_completeness game_053_031 spec_053_031
    lWin_step_053 lLoss_step_053 rWin_step_053 rLoss_step_053

/-- Exact invisible `P`-heap corollary for `0.53:0.31`: heap `4` preserves every outcome class. -/
theorem p_heap_invisible_053_031 (M : List Nat) (hpos : AllPos M) (o : Outcome) :
    HasOutcome game_053_031 (4 :: M) o ↔ HasOutcome game_053_031 M o := by
  have hpos4 : AllPos (4 :: M) := allPos_cons.mpr ⟨by omega, hpos⟩
  have hM := (thm_053_031 M hpos).2.2
  have h4M := (thm_053_031 (4 :: M) hpos4).2.2
  have hEq : upStarOutcome spec_053_031 (4 :: M) = upStarOutcome spec_053_031 M := by
    unfold upStarOutcome par cVal
    simp [W, ones_cons, rawC, spec_053_031, w53]
  rw [hEq] at h4M
  constructor
  · intro ho; exact (hasOutcome_unique h4M ho) ▸ hM
  · intro ho; exact (hasOutcome_unique hM ho) ▸ h4M

/-! ## All-`h` Move-Delta Lemmas for `0.55:0.31` -/

private theorem w55_ge_zero {h : Nat} (_hh : h ≥ 1) (hne2 : h ≠ 2) : w55 h ≥ 0 := by
  unfold w55; omega

private theorem l_delta_055_le_zero_of_ne_two {h : Nat} {nh : List Nat}
    (hm : OctalMove game_055_031.left h nh) (hne2 : h ≠ 2) :
    W spec_055_031 nh - spec_055_031.w h ≤ 0 := by
  cases hm with
  | take1_0 _ => simp [W, spec_055_031, w55]
  | take1_1 _ hb _ => simp [game_055_031, OctalRules.bit1] at hb
  | take1_2 h a b _ ha hb hab => simp [W, spec_055_031, w55]; omega
  | take2_0 _ => exact absurd rfl hne2
  | take2_1 _ hb _ => simp [game_055_031, OctalRules.bit1] at hb
  | take2_2 h a b _ ha hb hab => simp [W, spec_055_031, w55]; omega

private theorem l_delta_055_le_neg1_of_ge7 {h : Nat} {nh : List Nat}
    (hm : OctalMove game_055_031.left h nh) (hge : h ≥ 7) :
    W spec_055_031 nh - spec_055_031.w h ≤ -1 := by
  cases hm with
  | take1_0 _ => omega
  | take1_1 _ hb _ => simp [game_055_031, OctalRules.bit1] at hb
  | take1_2 h a b _ ha hb hab => simp [W, spec_055_031, w55]; omega
  | take2_0 _ => omega
  | take2_1 _ hb _ => simp [game_055_031, OctalRules.bit1] at hb
  | take2_2 h a b _ ha hb hab => simp [W, spec_055_031, w55]; omega

private theorem r_delta_055_ge_neg1 {h : Nat} {nh : List Nat}
    (hm : OctalMove game_055_031.right h nh) :
    W spec_055_031 nh - spec_055_031.w h ≥ -1 := by
  cases hm with
  | take1_0 _ => simp [W, spec_055_031, w55]
  | take1_1 h _ hh => simp [W, spec_055_031, w55]; omega
  | take1_2 _ _ _ hb _ _ _ => simp [game_055_031, OctalRules.bit2] at hb
  | take2_0 _ => simp [W, spec_055_031, w55]
  | take2_1 _ hb _ => simp [game_055_031, OctalRules.bit1] at hb
  | take2_2 _ _ _ hb _ _ _ => simp [game_055_031, OctalRules.bit2] at hb

private theorem l_delta_055_one {nh : List Nat} (hm : OctalMove game_055_031.left 1 nh) : nh = [] := by
  cases hm with
  | take1_0 _ => rfl
  | take1_1 _ hb _ => simp [game_055_031, OctalRules.bit1] at hb
  | take1_2 _ _ _ _ ha hb hab => omega
  | take2_1 _ hb _ => simp [game_055_031, OctalRules.bit1] at hb
  | take2_2 _ _ _ _ ha hb hab => omega

private theorem l_delta_055_two {nh : List Nat} (hm : OctalMove game_055_031.left 2 nh) : nh = [] := by
  cases hm with
  | take1_1 _ hb _ => simp [game_055_031, OctalRules.bit1] at hb
  | take1_2 _ _ _ _ ha hb hab => omega
  | take2_0 _ => rfl
  | take2_1 _ hb _ => simp [game_055_031, OctalRules.bit1] at hb
  | take2_2 _ _ _ _ ha hb hab => omega

private theorem r_delta_055_two {nh : List Nat} (hm : OctalMove game_055_031.right 2 nh) :
    nh = [] ∨ nh = [1] := by
  cases hm with
  | take1_1 _ _ _ => exact Or.inr rfl
  | take1_2 _ _ _ hb _ _ _ => simp [game_055_031, OctalRules.bit2] at hb
  | take2_0 _ => exact Or.inl rfl
  | take2_1 _ hb _ => simp [game_055_031, OctalRules.bit1] at hb
  | take2_2 _ _ _ hb _ _ _ => simp [game_055_031, OctalRules.bit2] at hb

/-! ## Move Constructors for `0.55:0.31` -/

private theorem l_055_1 : OctalMove game_055_031.left 1 [] := OctalMove.take1_0 rfl
private theorem l_055_2 : OctalMove game_055_031.left 2 [] := OctalMove.take2_0 rfl
private theorem l_055_3_11 : OctalMove game_055_031.left 3 [1, 1] :=
  OctalMove.take1_2 3 1 1 rfl (by omega) (by omega) (by omega)
private theorem l_055_4_11 : OctalMove game_055_031.left 4 [1, 1] :=
  OctalMove.take2_2 4 1 1 rfl (by omega) (by omega) (by omega)
private theorem l_055_6_14 : OctalMove game_055_031.left 6 [1, 4] :=
  OctalMove.take1_2 6 1 4 rfl (by omega) (by omega) (by omega)
private theorem l_055_6_13 : OctalMove game_055_031.left 6 [1, 3] :=
  OctalMove.take2_2 6 1 3 rfl (by omega) (by omega) (by omega)
private theorem l_055_7_24 : OctalMove game_055_031.left 7 [2, 4] :=
  OctalMove.take1_2 7 2 4 rfl (by omega) (by omega) (by omega)
private theorem l_055_split1 (h : Nat) (hh : h ≥ 7) : OctalMove game_055_031.left h [1, h - 2] :=
  OctalMove.take1_2 h 1 (h - 2) rfl (by omega) (by omega) (by omega)
private theorem l_055_split2 (h : Nat) (hh : h ≥ 7) : OctalMove game_055_031.left h [1, h - 3] :=
  OctalMove.take2_2 h 1 (h - 3) rfl (by omega) (by omega) (by omega)

private theorem r_055_1 : OctalMove game_055_031.right 1 [] := OctalMove.take1_0 rfl
private theorem r_055_2 : OctalMove game_055_031.right 2 [] := OctalMove.take2_0 rfl
private theorem r_055_2_1 : OctalMove game_055_031.right 2 [1] := OctalMove.take1_1 2 rfl (by omega)
private theorem r_055_3_2 : OctalMove game_055_031.right 3 [2] := OctalMove.take1_1 3 rfl (by omega)
private theorem r_055_4_3 : OctalMove game_055_031.right 4 [3] := OctalMove.take1_1 4 rfl (by omega)
private theorem r_055_sub1 (h : Nat) (hh : h ≥ 6) : OctalMove game_055_031.right h [h - 1] :=
  OctalMove.take1_1 h rfl (by omega)

/-! ## Helper for `W ≥ 2, 2 ∉ M` in `0.55:0.31` -/

private theorem has_ge6_or_rawC4 {M : List Nat}
    (hpos : AllPos M) (hno2 : 2 ∉ M) (hW : W spec_055_031 M ≥ 2) :
    (∃ h ∈ M, h ≥ 6) ∨ rawC spec_055_031 M ≥ 4 := by
  by_cases h6 : ∃ h ∈ M, h ≥ 6
  · exact Or.inl h6
  · right
    have hall : ∀ h ∈ M, h ≤ 5 := fun h hh => by
      by_cases hle5 : h ≤ 5
      · exact hle5
      · exact absurd ⟨h, hh, by omega⟩ h6
    have hle : ∀ (L : List Nat), AllPos L → 2 ∉ L → (∀ h ∈ L, h ≤ 5) →
        2 * W spec_055_031 L ≤ (rawC spec_055_031 L : Int) := by
      intro L hL h2L h5L
      induction L with
      | nil => simp [W, rawC]
      | cons x xs ih =>
        have ⟨hxpos, hxspos⟩ := allPos_cons.mp hL
        have hxne2 : x ≠ 2 := fun heq => h2L (heq ▸ List.Mem.head xs)
        have hxs2 : 2 ∉ xs := fun hm => h2L (List.Mem.tail x hm)
        have hx5 : x ≤ 5 := h5L x (List.Mem.head xs)
        have hxs5 : ∀ h ∈ xs, h ≤ 5 := fun h hh => h5L h (List.Mem.tail x hh)
        have hstep : 2 * spec_055_031.w x ≤ (spec_055_031.cwt x : Int) := by
          have hx : x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
          rcases hx with rfl | rfl | rfl | rfl <;> decide
        have := ih hxspos hxs2 hxs5
        simp [W, rawC]; omega
    have := hle M hpos hno2 hall; omega

/-! ## Four Local Obligations for `0.55:0.31` -/

private theorem lWin_step_055 (M : List Nat) (hpos : AllPos M) (hlw : LWin spec_055_031 M) :
    ∃ M', MoveL game_055_031 M M' ∧ ¬ RWin spec_055_031 M' := by
  by_cases hW0c : W spec_055_031 M = 0 ∧ par spec_055_031 M = false ∧ cVal spec_055_031 M ≥ 1
  · have hraw : rawC spec_055_031 M > 0 := by unfold cVal at hW0c; omega
    rcases exists_mem_of_rawC_pos spec_055_031 hraw with ⟨h, hh, hch⟩
    have hh34 : h = 3 ∨ h = 4 := by dsimp [spec_055_031] at hch; simp only [beq_iff_eq] at hch; by_cases h3 : h = 3; exact Or.inl h3; by_cases h4 : h = 4; exact Or.inr h4; simp [h3, h4] at hch
    rcases hh34 with rfl | rfl
    · rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
      subst hEq
      refine ⟨pre ++ [1, 1] ++ post, Move.mk pre post 3 [1, 1] l_055_3_11, ?_⟩
      have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post 3 [1, 1] 0 false (-1)
        (by simp [W, spec_055_031, w55])
        (by simp [W, ones, spec_055_031, w55])
        (by simp [rawC, spec_055_031])
      unfold RWin; rw [hp]; simp_all
    · rcases exists_split_of_mem hh with ⟨pre4, post4, hEq4⟩
      have hrcM : rawC spec_055_031 M ≥ 2 := by
        rw [hEq4, rawC_append, rawC_cons]; simp [spec_055_031]; omega
      have hwrest : W spec_055_031 (pre4 ++ post4) = -1 := by
        have := hEq4 ▸ hW0c.1
        simp [W_append, W_cons, spec_055_031, w55] at this ⊢; omega
      rcases exists_mem_of_W_neg spec_055_031 (by omega : W spec_055_031 (pre4 ++ post4) < 0) with ⟨y, hy, hwy⟩
      have hy2 : y = 2 := by dsimp [spec_055_031, w55] at hwy; omega
      subst hy2
      have h2m : 2 ∈ M := by
        rw [hEq4]
        cases List.mem_append.mp hy with
        | inl hp => exact List.mem_append_left _ hp
        | inr hq => exact List.mem_append_right _ (List.Mem.tail 4 hq)
      rcases exists_split_of_mem h2m with ⟨pre, post, hEq⟩
      subst hEq
      refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] l_055_2, ?_⟩
      have ⟨hw, hp, hrc⟩ := replace_state spec_055_031 pre post 2 [] 1 true 0
        (by simp [W, spec_055_031, w55])
        (by simp [W, ones, spec_055_031, w55])
        (by simp [rawC, spec_055_031])
      unfold RWin cVal; rw [hp, hW0c.2.1]; simp_all; try omega
  · by_cases h2 : 2 ∈ M
    · rcases exists_split_of_mem h2 with ⟨pre, post, hEq⟩
      subst hEq
      refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] l_055_2, ?_⟩
      have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post 2 [] 1 true 0
        (by simp [W, spec_055_031, w55])
        (by simp [W, ones, spec_055_031, w55])
        (by simp [rawC, spec_055_031])
      unfold LWin at hlw; unfold RWin; rw [hp]
      unfold cVal at *; cases hpm : par spec_055_031 (pre ++ 2 :: post) <;> simp_all <;> omega
    · unfold LWin at hlw
      by_cases hW0p : W spec_055_031 M = 0 ∧ par spec_055_031 M = true
      · have ho : ones spec_055_031 M ≥ 1 := ones_pos_of_odd_W_even hW0p.2 (by rw [hW0p.1]; decide)
        rcases exists_mem_of_ones_pos spec_055_031 ho with ⟨h, hh, h1⟩
        have hh1 : h = 1 := by dsimp [spec_055_031] at h1; simpa using h1
        subst hh1
        rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
        subst hEq
        refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] l_055_1, ?_⟩
        have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post 1 [] 0 true 0
          (by simp [W, spec_055_031, w55])
          (by simp [W, ones, spec_055_031, w55])
          (by simp [rawC, spec_055_031])
        unfold RWin; rw [hp, hW0p.2]; simp_all; try omega
      · have hWge0 : W spec_055_031 M ≥ 0 := W_nonneg_of_no_two spec_055_031 hpos (fun _ => w55_ge_zero) h2
        have hWge1 : W spec_055_031 M ≥ 1 := by
          rcases hlw with h | h | h
          · exact h
          · cases hp : par spec_055_031 M <;> simp_all
          · omega
        by_cases hW1 : W spec_055_031 M = 1
        · rcases has_mem_w_eq_one_of_no_two spec_055_031 hpos (fun _ => w55_ge_zero) h2 hW1 with ⟨h, hh, hwh⟩
          have hh46 : h = 4 ∨ h = 6 := by dsimp [spec_055_031, w55] at hwh; omega
          rcases hh46 with rfl | rfl
          · cases hpm : par spec_055_031 M
            · have ho : ones spec_055_031 M ≥ 1 := by rw [par_eq_false_iff] at hpm; omega
              have hrcM : rawC spec_055_031 M ≥ 2 := by
                rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
                rw [hEq, rawC_append, rawC_cons]; simp [spec_055_031]; omega
              rcases exists_mem_of_ones_pos spec_055_031 ho with ⟨x, hx, h1⟩
              have hx1 : x = 1 := by dsimp [spec_055_031] at h1; simpa using h1
              subst hx1
              rcases exists_split_of_mem hx with ⟨pre, post, hEq⟩
              subst hEq
              refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] l_055_1, ?_⟩
              have ⟨hw, hp, hrc⟩ := replace_state spec_055_031 pre post 1 [] 0 true 0
                (by simp [W, spec_055_031, w55])
                (by simp [W, ones, spec_055_031, w55])
                (by simp [rawC, spec_055_031])
              unfold RWin cVal; rw [hp, hpm]; simp_all; try omega
            · rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
              subst hEq
              refine ⟨pre ++ [1, 1] ++ post, Move.mk pre post 4 [1, 1] l_055_4_11, ?_⟩
              have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post 4 [1, 1] (-1) true (-2)
                (by simp [W, spec_055_031, w55])
                (by simp [W, ones, spec_055_031, w55])
                (by simp [rawC, spec_055_031])
              unfold RWin; rw [hp, hpm]; simp_all; try omega
          · rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
            subst hEq
            cases hpm : par spec_055_031 (pre ++ 6 :: post)
            · refine ⟨pre ++ [1, 3] ++ post, Move.mk pre post 6 [1, 3] l_055_6_13, ?_⟩
              have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post 6 [1, 3] (-1) false 1
                (by simp [W, spec_055_031, w55])
                (by simp [W, ones, spec_055_031, w55])
                (by simp [rawC, spec_055_031])
              unfold RWin; rw [hp, hpm]; simp_all; try omega
            · refine ⟨pre ++ [1, 4] ++ post, Move.mk pre post 6 [1, 4] l_055_6_14, ?_⟩
              have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post 6 [1, 4] 0 true 2
                (by simp [W, spec_055_031, w55])
                (by simp [W, ones, spec_055_031, w55])
                (by simp [rawC, spec_055_031])
              unfold RWin; rw [hp, hpm]; simp_all; try omega
        · rcases has_ge6_or_rawC4 hpos h2 (by omega) with ⟨h, hh, hge6⟩ | hrc4
          · rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
            subst hEq
            by_cases hh6 : h = 6
            · subst hh6
              refine ⟨pre ++ [1, 4] ++ post, Move.mk pre post 6 [1, 4] l_055_6_14, ?_⟩
              have ⟨hw, _, _⟩ := replace_state spec_055_031 pre post 6 [1, 4] 0 true 2
                (by simp [W, spec_055_031, w55])
                (by simp [W, ones, spec_055_031, w55])
                (by simp [rawC, spec_055_031])
              unfold RWin; omega
            · have hge7 : h ≥ 7 := by omega
              by_cases hW2 : W spec_055_031 (pre ++ h :: post) = 2
              · cases hpm : par spec_055_031 (pre ++ h :: post)
                · by_cases hh7 : h = 7
                  · subst hh7
                    refine ⟨pre ++ [2, 4] ++ post, Move.mk pre post 7 [2, 4] l_055_7_24, ?_⟩
                    have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post 7 [2, 4] (-2) false 2
                      (by simp [W, spec_055_031, w55])
                      (by simp [W, ones, spec_055_031, w55])
                      (by simp [rawC, spec_055_031])
                    unfold RWin; rw [hp, hpm]; simp_all; try omega
                  · have hpos_rest : AllPos (pre ++ post) := by
                      rw [allPos_append, allPos_cons] at hpos
                      exact allPos_append.mpr ⟨hpos.1, hpos.2.2⟩
                    have hno2_rest : 2 ∉ pre ++ post := by
                      intro hm; apply h2
                      cases List.mem_append.mp hm with
                      | inl hp => exact List.mem_append_left _ hp
                      | inr hq => exact List.mem_append_right _ (List.Mem.tail h hq)
                    have hrest := W_nonneg_of_no_two spec_055_031 hpos_rest (fun _ => w55_ge_zero) hno2_rest
                    simp [W_append, W_cons, spec_055_031, w55] at hW2 hrest; omega
                · refine ⟨pre ++ [1, h - 2] ++ post, Move.mk pre post h [1, h - 2] (l_055_split1 h hge7), ?_⟩
                  have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post h [1, h - 2] (-2) true (spec_055_031.cwt (h - 2) : Int)
                    (by simp [W, spec_055_031, w55]; omega)
                    (by simp only [W, ones, spec_055_031, w55, List.filter_cons, List.filter_nil, beq_iff_eq, show ¬(h - 2 ≤ 1) by omega, show ¬(h - 2 = 2) by omega, show ¬(h - 2 = 3) by omega, show ¬(h - 2 = 4) by omega, show ¬(h - 2 = 1) by omega, show ¬(h ≤ 1) by omega, show ¬(h = 2) by omega, show ¬(h = 3) by omega, show ¬(h = 4) by omega, show ¬(h = 1) by omega, ite_false, ite_true, List.length_cons, List.length_nil, Nat.zero_add, Int.ofNat_one, Nat.le_refl]; have hsub : (0 : Int) + (((h - 2 : Nat) : Int) - 5 + 0) - ((h : Int) - 5) + (1 - 0) = -1 := (by omega); rw [hsub]; decide)
                    (by simp only [rawC, spec_055_031, beq_iff_eq, show ¬(1 = 3) by decide, show ¬(1 = 4) by decide, show ¬(h = 3) by omega, show ¬(h = 4) by omega, ite_false]; omega)
                  unfold RWin; rw [hp, hpm]; simp_all; try omega
              · cases hpm : par spec_055_031 (pre ++ h :: post)
                · by_cases hh7 : h = 7
                  · subst hh7
                    refine ⟨pre ++ [1, 4] ++ post, Move.mk pre post 7 [1, 4] (l_055_split2 7 (by omega)), ?_⟩
                    have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post 7 [1, 4] (-1) false 2
                      (by simp [W, spec_055_031, w55])
                      (by simp [W, ones, spec_055_031, w55])
                      (by simp [rawC, spec_055_031])
                    unfold RWin; rw [hp, hpm]; simp_all; try omega
                  · have hge8 : h ≥ 8 := by omega
                    refine ⟨pre ++ [1, h - 3] ++ post, Move.mk pre post h [1, h - 3] (l_055_split2 h hge7), ?_⟩
                    have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post h [1, h - 3] (-3) false (spec_055_031.cwt (h - 3) : Int)
                      (by simp [W, spec_055_031, w55]; omega)
                      (by simp only [W, ones, spec_055_031, w55, List.filter_cons, List.filter_nil, beq_iff_eq, show ¬(h - 3 ≤ 1) by omega, show ¬(h - 3 = 2) by omega, show ¬(h - 3 = 3) by omega, show ¬(h - 3 = 4) by omega, show ¬(h - 3 = 1) by omega, show ¬(h ≤ 1) by omega, show ¬(h = 2) by omega, show ¬(h = 3) by omega, show ¬(h = 4) by omega, show ¬(h = 1) by omega, ite_false, ite_true, List.length_cons, List.length_nil, Nat.zero_add, Int.ofNat_one, Nat.le_refl]; have hsub : (0 : Int) + (((h - 3 : Nat) : Int) - 5 + 0) - ((h : Int) - 5) + (1 - 0) = -2 := (by omega); rw [hsub]; decide)
                      (by simp only [rawC, spec_055_031, beq_iff_eq, show ¬(1 = 3) by decide, show ¬(1 = 4) by decide, show ¬(h = 3) by omega, show ¬(h = 4) by omega, ite_false]; omega)
                    unfold RWin; rw [hp, hpm]; simp_all; try omega
                · refine ⟨pre ++ [1, h - 2] ++ post, Move.mk pre post h [1, h - 2] (l_055_split1 h hge7), ?_⟩
                  have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post h [1, h - 2] (-2) true (spec_055_031.cwt (h - 2) : Int)
                    (by simp [W, spec_055_031, w55]; omega)
                    (by simp only [W, ones, spec_055_031, w55, List.filter_cons, List.filter_nil, beq_iff_eq, show ¬(h - 2 ≤ 1) by omega, show ¬(h - 2 = 2) by omega, show ¬(h - 2 = 3) by omega, show ¬(h - 2 = 4) by omega, show ¬(h - 2 = 1) by omega, show ¬(h ≤ 1) by omega, show ¬(h = 2) by omega, show ¬(h = 3) by omega, show ¬(h = 4) by omega, show ¬(h = 1) by omega, ite_false, ite_true, List.length_cons, List.length_nil, Nat.zero_add, Int.ofNat_one, Nat.le_refl]; have hsub : (0 : Int) + (((h - 2 : Nat) : Int) - 5 + 0) - ((h : Int) - 5) + (1 - 0) = -1 := (by omega); rw [hsub]; decide)
                    (by simp only [rawC, spec_055_031, beq_iff_eq, show ¬(1 = 3) by decide, show ¬(1 = 4) by decide, show ¬(h = 3) by omega, show ¬(h = 4) by omega, ite_false]; omega)
                  unfold RWin; rw [hp, hpm]; simp_all; try omega
          · by_cases h4m : 4 ∈ M
            · rcases exists_split_of_mem h4m with ⟨pre, post, hEq⟩
              subst hEq
              refine ⟨pre ++ [1, 1] ++ post, Move.mk pre post 4 [1, 1] l_055_4_11, ?_⟩
              have ⟨hw, _, hrc⟩ := replace_state spec_055_031 pre post 4 [1, 1] (-1) true (-2)
                (by simp [W, spec_055_031, w55])
                (by simp [W, ones, spec_055_031, w55])
                (by simp [rawC, spec_055_031])
              unfold RWin cVal; simp_all; omega
            · rcases exists_mem_of_rawC_pos spec_055_031 (M := M) (by omega) with ⟨h, hh, hch⟩
              have hh3 : h = 3 := by
                have : h = 3 ∨ h = 4 := by dsimp [spec_055_031] at hch; simp only [beq_iff_eq] at hch; by_cases h3 : h = 3; exact Or.inl h3; by_cases h4 : h = 4; exact Or.inr h4; simp [h3, h4] at hch
                rcases this with rfl | rfl
                · rfl
                · exact absurd hh h4m
              subst hh3
              rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
              subst hEq
              refine ⟨pre ++ [1, 1] ++ post, Move.mk pre post 3 [1, 1] l_055_3_11, ?_⟩
              have ⟨hw, _, _⟩ := replace_state spec_055_031 pre post 3 [1, 1] 0 false (-1)
                (by simp [W, spec_055_031, w55])
                (by simp [W, ones, spec_055_031, w55])
                (by simp [rawC, spec_055_031])
              unfold RWin; omega

private theorem lLoss_step_055 (M : List Nat) (_hpos : AllPos M) (hnlw : ¬ LWin spec_055_031 M)
    (M' : List Nat) (hm : MoveL game_055_031 M M') : RWin spec_055_031 M' := by
  unfold LWin at hnlw
  cases hm with
  | mk pre post h nh hmv =>
    by_cases h2 : h = 2
    · subst h2
      have hnh := l_delta_055_two hmv; subst hnh
      have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post 2 [] 1 true 0
        (by simp [W, spec_055_031, w55])
        (by simp [W, ones, spec_055_031, w55])
        (by simp [rawC, spec_055_031])
      unfold RWin; rw [hp]
      unfold cVal at *; cases hpm : par spec_055_031 (pre ++ 2 :: post) <;> simp_all <;> omega
    · have hd := l_delta_055_le_zero_of_ne_two hmv h2
      have hw := W_replace spec_055_031 pre post h nh
      by_cases hWneg : W spec_055_031 (pre ++ h :: post) ≤ -1
      · unfold RWin; omega
      · have hW0 : W spec_055_031 (pre ++ h :: post) = 0 := by omega
        have hp0 : par spec_055_031 (pre ++ h :: post) = false := by
          cases hpm : par spec_055_031 (pre ++ h :: post) <;> simp_all
        have hc0 : cVal spec_055_031 (pre ++ h :: post) = 0 := by omega
        have hne3 : h ≠ 3 := by
          intro h3; subst h3; unfold cVal at hc0
          simp [rawC_append, rawC_cons, spec_055_031] at hc0
        have hne4 : h ≠ 4 := by
          intro h4; subst h4; unfold cVal at hc0
          simp [rawC_append, rawC_cons, spec_055_031] at hc0
        by_cases h1 : h = 1
        · subst h1
          have hnh := l_delta_055_one hmv; subst hnh
          have ⟨hw', hp', _⟩ := replace_state spec_055_031 pre post 1 [] 0 true 0
            (by simp [W, spec_055_031, w55])
            (by simp [W, ones, spec_055_031, w55])
            (by simp [rawC, spec_055_031])
          unfold RWin; rw [hp', hp0]; simp_all; try omega
        · have hge5 : h ≥ 5 := by have := octalMove_src_pos hmv; omega
          by_cases h56 : h = 5 ∨ h = 6
          · rcases h56 with rfl | rfl
            · cases hmv with
              | take1_1 _ hb _ => simp [game_055_031, OctalRules.bit1] at hb
              | take1_2 _ a b _ ha hb hab =>
                have : (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by omega
                rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have ⟨hw', hp', _⟩ := replace_state spec_055_031 pre post 5 [1, 3] 0 true 1
                    (by simp [W, spec_055_031, w55]) (by simp [W, ones, spec_055_031, w55]) (by simp [rawC, spec_055_031])
                  unfold RWin; rw [hp', hp0]; simp_all; try omega
                · have ⟨hw', hp', _⟩ := replace_state spec_055_031 pre post 5 [3, 1] 0 true 1
                    (by simp [W, spec_055_031, w55]) (by simp [W, ones, spec_055_031, w55]) (by simp [rawC, spec_055_031])
                  unfold RWin; rw [hp', hp0]; simp_all; try omega
                · have ⟨hw', _, _⟩ := replace_state spec_055_031 pre post 5 [2, 2] (-2) false 0
                    (by simp [W, spec_055_031, w55]) (by simp [W, ones, spec_055_031, w55]) (by simp [rawC, spec_055_031])
                  unfold RWin; omega
              | take2_1 _ hb _ => simp [game_055_031, OctalRules.bit1] at hb
              | take2_2 _ a b _ ha hb hab =>
                have : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
                rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have ⟨hw', _, _⟩ := replace_state spec_055_031 pre post 5 [1, 2] (-1) false 0
                    (by simp [W, spec_055_031, w55]) (by simp [W, ones, spec_055_031, w55]) (by simp [rawC, spec_055_031])
                  unfold RWin; omega
                · have ⟨hw', _, _⟩ := replace_state spec_055_031 pre post 5 [2, 1] (-1) false 0
                    (by simp [W, spec_055_031, w55]) (by simp [W, ones, spec_055_031, w55]) (by simp [rawC, spec_055_031])
                  unfold RWin; omega
            · cases hmv with
              | take1_1 _ hb _ => simp [game_055_031, OctalRules.bit1] at hb
              | take1_2 _ a b _ ha hb hab =>
                have : (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by omega
                rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have ⟨hw', hp', _⟩ := replace_state spec_055_031 pre post 6 [1, 4] 0 true 2
                    (by simp [W, spec_055_031, w55]) (by simp [W, ones, spec_055_031, w55]) (by simp [rawC, spec_055_031])
                  unfold RWin; rw [hp', hp0]; simp_all; try omega
                · have ⟨hw', hp', _⟩ := replace_state spec_055_031 pre post 6 [4, 1] 0 true 2
                    (by simp [W, spec_055_031, w55]) (by simp [W, ones, spec_055_031, w55]) (by simp [rawC, spec_055_031])
                  unfold RWin; rw [hp', hp0]; simp_all; try omega
                · have ⟨hw', _, _⟩ := replace_state spec_055_031 pre post 6 [2, 3] (-2) false 1
                    (by simp [W, spec_055_031, w55]) (by simp [W, ones, spec_055_031, w55]) (by simp [rawC, spec_055_031])
                  unfold RWin; omega
                · have ⟨hw', _, _⟩ := replace_state spec_055_031 pre post 6 [3, 2] (-2) false 1
                    (by simp [W, spec_055_031, w55]) (by simp [W, ones, spec_055_031, w55]) (by simp [rawC, spec_055_031])
                  unfold RWin; omega
              | take2_1 _ hb _ => simp [game_055_031, OctalRules.bit1] at hb
              | take2_2 _ a b _ ha hb hab =>
                have : (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by omega
                rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have ⟨hw', _, _⟩ := replace_state spec_055_031 pre post 6 [1, 3] (-1) false 1
                    (by simp [W, spec_055_031, w55]) (by simp [W, ones, spec_055_031, w55]) (by simp [rawC, spec_055_031])
                  unfold RWin; omega
                · have ⟨hw', _, _⟩ := replace_state spec_055_031 pre post 6 [3, 1] (-1) false 1
                    (by simp [W, spec_055_031, w55]) (by simp [W, ones, spec_055_031, w55]) (by simp [rawC, spec_055_031])
                  unfold RWin; omega
                · have ⟨hw', _, _⟩ := replace_state spec_055_031 pre post 6 [2, 2] (-3) true 0
                    (by simp [W, spec_055_031, w55]) (by simp [W, ones, spec_055_031, w55]) (by simp [rawC, spec_055_031])
                  unfold RWin; omega
          · have hge7 : h ≥ 7 := by omega
            have hd_neg := l_delta_055_le_neg1_of_ge7 hmv hge7
            unfold RWin; omega

private theorem rWin_step_055 (M : List Nat) (hpos : AllPos M) (hrw : RWin spec_055_031 M) :
    ∃ M', MoveR game_055_031 M M' ∧ ¬ LWin spec_055_031 M' := by
  unfold RWin at hrw
  by_cases hW1 : W spec_055_031 M = 1 ∧ par spec_055_031 M = true ∧ cVal spec_055_031 M ≤ 1
  · by_cases hc1 : rawC spec_055_031 M > 0
    · rcases exists_mem_of_rawC_pos spec_055_031 hc1 with ⟨h, hh, hch⟩
      have hh3 : h = 3 := by
        have : h = 3 ∨ h = 4 := by dsimp [spec_055_031] at hch; simp only [beq_iff_eq] at hch; by_cases h3 : h = 3; exact Or.inl h3; by_cases h4 : h = 4; exact Or.inr h4; simp [h3, h4] at hch
        rcases this with rfl | rfl
        · rfl
        · rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
          have : rawC spec_055_031 M ≥ 2 := by
            rw [hEq, rawC_append, rawC_cons]; simp [spec_055_031]; omega
          unfold cVal at hW1; omega
      subst hh3
      rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
      subst hEq
      refine ⟨pre ++ [2] ++ post, Move.mk pre post 3 [2] r_055_3_2, ?_⟩
      have ⟨hw, hp, hrc⟩ := replace_state spec_055_031 pre post 3 [2] (-1) true (-1)
        (by simp [W, spec_055_031, w55])
        (by simp [W, ones, spec_055_031, w55])
        (by simp [rawC, spec_055_031])
      unfold LWin cVal at *; rw [hp, hW1.2.1]; simp_all; try omega
    · rcases exists_mem_of_W_pos spec_055_031 (M := M) (by have := hW1.1; omega) with ⟨h, hh, hwh⟩
      have hge6 : h ≥ 6 := by
        by_cases h4 : h = 4
        · subst h4
          rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
          have : rawC spec_055_031 M ≥ 2 := by
            rw [hEq, rawC_append, rawC_cons]; simp [spec_055_031]; omega
          omega
        · dsimp [spec_055_031, w55] at hwh; omega
      rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
      subst hEq
      refine ⟨pre ++ [h - 1] ++ post, Move.mk pre post h [h - 1] (r_055_sub1 h hge6), ?_⟩
      have ⟨hw, hp, hrc⟩ := replace_state spec_055_031 pre post h [h - 1] (-1) true 0
        (by simp [W, spec_055_031, w55]; omega)
        (by simp only [W, ones, spec_055_031, w55, List.filter_cons, List.filter_nil, beq_iff_eq, show ¬(h - 1 ≤ 1) by omega, show ¬(h - 1 = 2) by omega, show ¬(h - 1 = 3) by omega, show ¬(h - 1 = 4) by omega, show ¬(h - 1 = 1) by omega, show ¬(h ≤ 1) by omega, show ¬(h = 2) by omega, show ¬(h = 3) by omega, show ¬(h = 4) by omega, show ¬(h = 1) by omega, ite_false, List.length_nil, Int.ofNat_zero]; have hsub : ((h - 1 : Nat) : Int) - 5 + 0 - ((h : Int) - 5) + (0 - 0) = -1 := (by omega); rw [hsub]; decide)
        (by simp only [rawC, spec_055_031, beq_iff_eq, show ¬(h - 1 = 3) by omega, show ¬(h - 1 = 4) by omega, show ¬(h = 3) by omega, show ¬(h = 4) by omega, ite_false]; omega)
      unfold LWin cVal at *; rw [hp, hW1.2.1]; simp_all; try omega
  · by_cases hW0 : W spec_055_031 M = 0 ∧ par spec_055_031 M = true
    · by_cases hc1 : rawC spec_055_031 M > 0
      · rcases exists_mem_of_rawC_pos spec_055_031 hc1 with ⟨h, hh, hch⟩
        have hh34 : h = 3 ∨ h = 4 := by dsimp [spec_055_031] at hch; simp only [beq_iff_eq] at hch; by_cases h3 : h = 3; exact Or.inl h3; by_cases h4 : h = 4; exact Or.inr h4; simp [h3, h4] at hch
        rcases hh34 with rfl | rfl
        · rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
          subst hEq
          refine ⟨pre ++ [2] ++ post, Move.mk pre post 3 [2] r_055_3_2, ?_⟩
          have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post 3 [2] (-1) true (-1)
            (by simp [W, spec_055_031, w55])
            (by simp [W, ones, spec_055_031, w55])
            (by simp [rawC, spec_055_031])
          unfold LWin; rw [hp, hW0.2]; simp_all; try omega
        · rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
          subst hEq
          refine ⟨pre ++ [3] ++ post, Move.mk pre post 4 [3] r_055_4_3, ?_⟩
          have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post 4 [3] (-1) true (-1)
            (by simp [W, spec_055_031, w55])
            (by simp [W, ones, spec_055_031, w55])
            (by simp [rawC, spec_055_031])
          unfold LWin; rw [hp, hW0.2]; simp_all; try omega
      · have ho : ones spec_055_031 M ≥ 1 := ones_pos_of_odd_W_even hW0.2 (by rw [hW0.1]; decide)
        rcases exists_mem_of_ones_pos spec_055_031 ho with ⟨h, hh, h1⟩
        have hh1 : h = 1 := by dsimp [spec_055_031] at h1; simpa using h1
        subst hh1
        rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
        subst hEq
        refine ⟨pre ++ [] ++ post, Move.mk pre post 1 [] r_055_1, ?_⟩
        have ⟨hw, hp, hrc⟩ := replace_state spec_055_031 pre post 1 [] 0 true 0
          (by simp [W, spec_055_031, w55])
          (by simp [W, ones, spec_055_031, w55])
          (by simp [rawC, spec_055_031])
        unfold LWin cVal; rw [hp, hW0.2]; simp_all; try omega
    · have hWneg : W spec_055_031 M ≤ -1 := by
        rcases hrw with h | h | h
        · exact h
        · exact absurd h hW0
        · exact absurd h hW1
      rcases exists_mem_of_W_neg spec_055_031 (M := M) (by omega) with ⟨h, hh, hwh⟩
      have hh2 : h = 2 := by dsimp [spec_055_031, w55] at hwh; omega
      subst hh2
      by_cases hW_le3 : W spec_055_031 M ≤ -3
      · rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
        subst hEq
        refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] r_055_2, ?_⟩
        have ⟨hw, _, _⟩ := replace_state spec_055_031 pre post 2 [] 1 true 0
          (by simp [W, spec_055_031, w55])
          (by simp [W, ones, spec_055_031, w55])
          (by simp [rawC, spec_055_031])
        unfold LWin; omega
      · by_cases hW_eq2 : W spec_055_031 M = -2
        · rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
          subst hEq
          cases hpm : par spec_055_031 (pre ++ 2 :: post)
          · refine ⟨pre ++ [1] ++ post, Move.mk pre post 2 [1] r_055_2_1, ?_⟩
            have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post 2 [1] 1 false 0
              (by simp [W, spec_055_031, w55])
              (by simp [W, ones, spec_055_031, w55])
              (by simp [rawC, spec_055_031])
            unfold LWin; rw [hp, hpm]; simp_all; try omega
          · refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] r_055_2, ?_⟩
            have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post 2 [] 1 true 0
              (by simp [W, spec_055_031, w55])
              (by simp [W, ones, spec_055_031, w55])
              (by simp [rawC, spec_055_031])
            unfold LWin; rw [hp, hpm]; simp_all; try omega
        · by_cases hc1 : rawC spec_055_031 M > 0
          · rcases exists_mem_of_rawC_pos spec_055_031 hc1 with ⟨h3, hh3m, hch3⟩
            have hh34 : h3 = 3 ∨ h3 = 4 := by dsimp [spec_055_031] at hch3; simp only [beq_iff_eq] at hch3; by_cases hh3a : h3 = 3; exact Or.inl hh3a; by_cases hh3b : h3 = 4; exact Or.inr hh3b; simp [hh3a, hh3b] at hch3
            rcases hh34 with rfl | rfl
            · rcases exists_split_of_mem hh3m with ⟨pre, post, hEq⟩
              subst hEq
              refine ⟨pre ++ [2] ++ post, Move.mk pre post 3 [2] r_055_3_2, ?_⟩
              have ⟨hw, _, _⟩ := replace_state spec_055_031 pre post 3 [2] (-1) true (-1)
                (by simp [W, spec_055_031, w55])
                (by simp [W, ones, spec_055_031, w55])
                (by simp [rawC, spec_055_031])
              unfold LWin; omega
            · rcases exists_split_of_mem hh3m with ⟨pre, post, hEq⟩
              subst hEq
              refine ⟨pre ++ [3] ++ post, Move.mk pre post 4 [3] r_055_4_3, ?_⟩
              have ⟨hw, _, _⟩ := replace_state spec_055_031 pre post 4 [3] (-1) true (-1)
                (by simp [W, spec_055_031, w55])
                (by simp [W, ones, spec_055_031, w55])
                (by simp [rawC, spec_055_031])
              unfold LWin; omega
          · rcases exists_split_of_mem hh with ⟨pre, post, hEq⟩
            subst hEq
            cases hpm : par spec_055_031 (pre ++ 2 :: post)
            · refine ⟨pre ++ [1] ++ post, Move.mk pre post 2 [1] r_055_2_1, ?_⟩
              have ⟨hw, hp, hrc⟩ := replace_state spec_055_031 pre post 2 [1] 1 false 0
                (by simp [W, spec_055_031, w55])
                (by simp [W, ones, spec_055_031, w55])
                (by simp [rawC, spec_055_031])
              unfold LWin cVal; rw [hp, hpm]; simp_all; try omega
            · refine ⟨pre ++ [] ++ post, Move.mk pre post 2 [] r_055_2, ?_⟩
              have ⟨hw, hp, hrc⟩ := replace_state spec_055_031 pre post 2 [] 1 true 0
                (by simp [W, spec_055_031, w55])
                (by simp [W, ones, spec_055_031, w55])
                (by simp [rawC, spec_055_031])
              unfold LWin cVal; rw [hp, hpm]; simp_all; try omega

private theorem rLoss_step_055 (M : List Nat) (_hpos : AllPos M) (hnrw : ¬ RWin spec_055_031 M)
    (M' : List Nat) (hm : MoveR game_055_031 M M') : LWin spec_055_031 M' := by
  unfold RWin at hnrw
  cases hm with
  | mk pre post h nh hmv =>
    by_cases h2 : h = 2
    · subst h2
      rcases r_delta_055_two hmv with hnh | hnh <;> subst hnh
      · have ⟨hw, _, _⟩ := replace_state spec_055_031 pre post 2 [] 1 true 0
          (by simp [W, spec_055_031, w55])
          (by simp [W, ones, spec_055_031, w55])
          (by simp [rawC, spec_055_031])
        unfold LWin; omega
      · have ⟨hw, _, _⟩ := replace_state spec_055_031 pre post 2 [1] 1 false 0
          (by simp [W, spec_055_031, w55])
          (by simp [W, ones, spec_055_031, w55])
          (by simp [rawC, spec_055_031])
        unfold LWin; omega
    · by_cases h5 : h = 5
      · subst h5
        cases hmv with
        | take1_1 _ _ _ =>
          have ⟨hw, _, _⟩ := replace_state spec_055_031 pre post 5 [4] 1 true 2
            (by simp [W, spec_055_031, w55])
            (by simp [W, ones, spec_055_031, w55])
            (by simp [rawC, spec_055_031])
          have hval : (5 - 1 : Nat) = 4 := rfl
          rw [hval]; unfold LWin; omega
        | take1_2 _ _ _ hb _ _ _ => simp [game_055_031, OctalRules.bit2] at hb
        | take2_1 _ hb _ => simp [game_055_031, OctalRules.bit1] at hb
        | take2_2 _ _ _ hb _ _ _ => simp [game_055_031, OctalRules.bit2] at hb
      · by_cases hWge2 : W spec_055_031 (pre ++ h :: post) ≥ 2
        · have hd_ge := r_delta_055_ge_neg1 hmv
          have hw := W_replace spec_055_031 pre post h nh
          unfold LWin; omega
        · by_cases hW1 : W spec_055_031 (pre ++ h :: post) = 1
          · cases hmv with
            | take1_0 _ =>
              have ⟨hw, _, _⟩ := replace_state spec_055_031 pre post 1 [] 0 true 0
                (by simp [W, spec_055_031, w55])
                (by simp [W, ones, spec_055_031, w55])
                (by simp [rawC, spec_055_031])
              unfold LWin; omega
            | take1_1 h _ hh =>
              by_cases hh3 : h = 3
              · subst hh3
                have ⟨hw, hp, hrc⟩ := replace_state spec_055_031 pre post 3 [2] (-1) true (-1)
                  (by simp [W, spec_055_031, w55])
                  (by simp [W, ones, spec_055_031, w55])
                  (by simp [rawC, spec_055_031])
                have hval : (3 - 1 : Nat) = 2 := rfl
                rw [hval]
                unfold LWin cVal at *
                cases hpm : par spec_055_031 (pre ++ 3 :: post) <;> rw [hp, hpm] <;> simp_all <;> omega
              · by_cases hh4 : h = 4
                · subst hh4
                  have ⟨hw, hp, hrc⟩ := replace_state spec_055_031 pre post 4 [3] (-1) true (-1)
                    (by simp [W, spec_055_031, w55])
                    (by simp [W, ones, spec_055_031, w55])
                    (by simp [rawC, spec_055_031])
                  have hval : (4 - 1 : Nat) = 3 := rfl
                  rw [hval]
                  unfold LWin cVal at *
                  cases hpm : par spec_055_031 (pre ++ 4 :: post) <;> rw [hp, hpm] <;> simp_all <;> omega
                · have hge6 : h ≥ 6 := by omega
                  have ⟨hw, hp, hrc⟩ := replace_state spec_055_031 pre post h [h - 1] (-1) true 0
                    (by simp [W, spec_055_031, w55]; omega)
                    (by simp only [W, ones, spec_055_031, w55, List.filter_cons, List.filter_nil, beq_iff_eq, show ¬(h - 1 ≤ 1) by omega, show ¬(h - 1 = 2) by omega, show ¬(h - 1 = 3) by omega, show ¬(h - 1 = 4) by omega, show ¬(h - 1 = 1) by omega, show ¬(h ≤ 1) by omega, show ¬(h = 2) by omega, show ¬(h = 3) by omega, show ¬(h = 4) by omega, show ¬(h = 1) by omega, ite_false, List.length_nil, Int.ofNat_zero]; have hsub : ((h - 1 : Nat) : Int) - 5 + 0 - ((h : Int) - 5) + (0 - 0) = -1 := (by omega); rw [hsub]; decide)
                    (by simp only [rawC, spec_055_031, beq_iff_eq, show ¬(h - 1 = 3) by omega, show ¬(h - 1 = 4) by omega, show ¬(h = 3) by omega, show ¬(h = 4) by omega, ite_false]; omega)
                  unfold LWin cVal at *
                  cases hpm : par spec_055_031 (pre ++ h :: post) <;> rw [hp, hpm] <;> simp_all <;> omega
            | take1_2 _ _ _ hb _ _ _ => simp [game_055_031, OctalRules.bit2] at hb
            | take2_0 _ => exact absurd rfl h2
            | take2_1 _ hb _ => simp [game_055_031, OctalRules.bit1] at hb
            | take2_2 _ _ _ hb _ _ _ => simp [game_055_031, OctalRules.bit2] at hb
          · have hW0 : W spec_055_031 (pre ++ h :: post) = 0 := by omega
            have hp0 : par spec_055_031 (pre ++ h :: post) = false := by
              cases hpm : par spec_055_031 (pre ++ h :: post) <;> simp_all
            cases hmv with
            | take1_0 _ =>
              have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post 1 [] 0 true 0
                (by simp [W, spec_055_031, w55])
                (by simp [W, ones, spec_055_031, w55])
                (by simp [rawC, spec_055_031])
              unfold LWin; rw [hp, hp0]; simp_all; try omega
            | take1_1 h _ hh =>
              by_cases hh3 : h = 3
              · subst hh3
                have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post 3 [2] (-1) true (-1)
                  (by simp [W, spec_055_031, w55])
                  (by simp [W, ones, spec_055_031, w55])
                  (by simp [rawC, spec_055_031])
                have hval : (3 - 1 : Nat) = 2 := rfl
                rw [hval]; unfold LWin; rw [hp, hp0]; simp_all; try omega
              · by_cases hh4 : h = 4
                · subst hh4
                  have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post 4 [3] (-1) true (-1)
                    (by simp [W, spec_055_031, w55])
                    (by simp [W, ones, spec_055_031, w55])
                    (by simp [rawC, spec_055_031])
                  have hval : (4 - 1 : Nat) = 3 := rfl
                  rw [hval]; unfold LWin; rw [hp, hp0]; simp_all; try omega
                · have hge6 : h ≥ 6 := by omega
                  have ⟨hw, hp, _⟩ := replace_state spec_055_031 pre post h [h - 1] (-1) true 0
                    (by simp [W, spec_055_031, w55]; omega)
                    (by simp only [W, ones, spec_055_031, w55, List.filter_cons, List.filter_nil, beq_iff_eq, show ¬(h - 1 ≤ 1) by omega, show ¬(h - 1 = 2) by omega, show ¬(h - 1 = 3) by omega, show ¬(h - 1 = 4) by omega, show ¬(h - 1 = 1) by omega, show ¬(h ≤ 1) by omega, show ¬(h = 2) by omega, show ¬(h = 3) by omega, show ¬(h = 4) by omega, show ¬(h = 1) by omega, ite_false, List.length_nil, Int.ofNat_zero]; have hsub : ((h - 1 : Nat) : Int) - 5 + 0 - ((h : Int) - 5) + (0 - 0) = -1 := (by omega); rw [hsub]; decide)
                    (by simp only [rawC, spec_055_031, beq_iff_eq, show ¬(h - 1 = 3) by omega, show ¬(h - 1 = 4) by omega, show ¬(h = 3) by omega, show ¬(h = 4) by omega, ite_false]; omega)
                  unfold LWin; rw [hp, hp0]; simp_all; try omega
            | take1_2 _ _ _ hb _ _ _ => simp [game_055_031, OctalRules.bit2] at hb
            | take2_0 _ => exact absurd rfl h2
            | take2_1 _ hb _ => simp [game_055_031, OctalRules.bit1] at hb
            | take2_2 _ _ _ hb _ _ _ => simp [game_055_031, OctalRules.bit2] at hb

/-- Theorem 2(b): Unconditional All-`h` Classification of `0.55:0.31`. -/
theorem thm_055_031 :
    ∀ M, AllPos M →
      (WinsL game_055_031 M ↔ LWin spec_055_031 M) ∧
      (WinsR game_055_031 M ↔ RWin spec_055_031 M) ∧
      HasOutcome game_055_031 M (upStarOutcome spec_055_031 M) :=
  upstar_soundness_and_completeness game_055_031 spec_055_031
    lWin_step_055 lLoss_step_055 rWin_step_055 rLoss_step_055

/-- Exact invisible `P`-heap corollary for `0.55:0.31`: heap `5` preserves every outcome class. -/
theorem p_heap_invisible_055_031 (M : List Nat) (hpos : AllPos M) (o : Outcome) :
    HasOutcome game_055_031 (5 :: M) o ↔ HasOutcome game_055_031 M o := by
  have hpos5 : AllPos (5 :: M) := allPos_cons.mpr ⟨by omega, hpos⟩
  have hM := (thm_055_031 M hpos).2.2
  have h5M := (thm_055_031 (5 :: M) hpos5).2.2
  have hEq : upStarOutcome spec_055_031 (5 :: M) = upStarOutcome spec_055_031 M := by
    unfold upStarOutcome par cVal
    simp [W, ones_cons, rawC, spec_055_031, w55]
  rw [hEq] at h5M
  constructor
  · intro ho; exact (hasOutcome_unique h5M ho) ▸ hM
  · intro ho; exact (hasOutcome_unique hM ho) ▸ h5M

end UpStarOctal