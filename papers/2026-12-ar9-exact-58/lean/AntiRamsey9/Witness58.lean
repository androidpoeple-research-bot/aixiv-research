import AntiRamsey9.Obstructions

/-!
# Extremal 58-Color RPF Witness Coloring on `[9]`

Pure-kernel `Init`-only formalization of the complement-symmetric 58-color
rainbow-3-partition-free coloring `f58` on proper non-empty subsets of `[9]`:
- Colors `2..57`: the `56 = C(8, 3)` 4-element subsets containing element `0`
  (i.e. `s ∈ s4StarList`, paired with their size-5 complements not containing `0`).
- Color `0`: canonical smaller-size types `(1, 0 ∉ s)`, `(3, 0 ∈ s)`, `(4, 0 ∉ s)`
  (and their complements `(8, 0 ∈ s)`, `(6, 0 ∉ s)`, `(5, 0 ∈ s)`).
- Color `1`: canonical smaller-size types `(1, 0 ∈ s)`, `(2, 0 ∉ s)`, `(2, 0 ∈ s)`, `(3, 0 ∉ s)`
  (and their complements `(8, 0 ∉ s)`, `(7, 0 ∈ s)`, `(7, 0 ∉ s)`, `(6, 0 ∈ s)`).

ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, pure `Init`.
-/

namespace AntiRamsey9

/-- Index of `x` in `xs` (returns `0` if absent). -/
def listIdxOf (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if x == y then 0 else 1 + listIdxOf x ys

/-- Explicit 58-color complement-symmetric extremal RPF coloring on `[9]`. -/
def f58 (s : Nat) : Nat :=
  let c := small9 s
  let sz := popcount9 c
  let h0 := (c &&& 1) == 1
  if sz == 4 && h0 then
    2 + listIdxOf c s4StarList
  else if (sz == 1 && !h0) || (sz == 3 && h0) || (sz == 4 && !h0) then
    0
  else
    1

/-- `f58` is complement-symmetric on all proper non-empty subsets of `[9]`. -/
theorem f58_sym : IsComplSym f58 := by
  intro s hs
  unfold f58
  dsimp only
  rw [small9_compl s (by have := hs.2; omega)]

/-- `s4StarList` is duplicate-free. -/
theorem s4StarList_nodup : s4StarList.Nodup := by
  unfold s4StarList s4List
  exact List.Pairwise.filter _ (List.Pairwise.filter _ List.nodup_range)

/-- Helper: `listIdxOf` recovers the exact index of any element in a `Nodup` list. -/
private theorem listIdxOf_getElem (xs : List Nat) (hnd : xs.Nodup) (i : Nat) (hi : i < xs.length) :
    listIdxOf xs[i] xs = i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    have hy_not_in : y ∉ ys := (List.nodup_cons.mp hnd).1
    have hnd' : ys.Nodup := (List.nodup_cons.mp hnd).2
    cases i with
    | zero => simp [listIdxOf]
    | succ j =>
      have hj : j < ys.length := by simp at hi; omega
      have hne : ys[j] ≠ y := fun heq => hy_not_in (heq ▸ List.getElem_mem hj)
      have hbeq : (ys[j] == y) = false := beq_false_of_ne hne
      simp only [List.getElem_cons_succ, listIdxOf, hbeq]
      rw [ih hnd' j hj]
      simp; omega

/-- `f58` hits every color `0..57` among proper subsets of `[9]`. -/
theorem f58_surj :
    ∀ c : Nat, c < 58 → ∃ s : Nat, IsProper9 s ∧ f58 s = c := by
  intro c hc
  by_cases hc0 : c = 0
  · subst hc0
    exact ⟨2, ⟨by omega, by omega⟩, by decide⟩
  · by_cases hc1 : c = 1
    · subst hc1
      exact ⟨1, ⟨by omega, by omega⟩, by decide⟩
    · have hj : c - 2 < s4StarList.length := by rw [star_card_56]; omega
      let s := s4StarList[c - 2]
      have hs_mem : s ∈ s4StarList := List.getElem_mem hj
      have ⟨hs_s4, hs_h0⟩ : s ∈ s4List ∧ (s &&& 1) = 1 := by
        unfold s4StarList at hs_mem
        rw [List.mem_filter] at hs_mem
        exact ⟨hs_mem.1, eq_of_beq hs_mem.2⟩
      have ⟨hs_lt512, hs_pc4⟩ : s < 512 ∧ popcount9 s = 4 := by
        unfold s4List at hs_s4
        rw [List.mem_filter] at hs_s4
        exact ⟨List.mem_range.mp hs_s4.1, eq_of_beq hs_s4.2⟩
      have hs_prop : IsProper9 s := by
        refine ⟨?_, ?_⟩
        · by_cases h0 : s = 0
          · rw [h0] at hs_pc4; simp [popcount9] at hs_pc4
          · omega
        · by_cases h511 : s = 511
          · rw [h511] at hs_pc4; simp [popcount9] at hs_pc4
          · omega
      refine ⟨s, hs_prop, ?_⟩
      unfold f58
      dsimp only
      have hsmall : small9 s = s := by
        unfold small9
        simp [hs_pc4]
      rw [hsmall, hs_pc4, hs_h0]
      have hidx : listIdxOf s s4StarList = c - 2 :=
        listIdxOf_getElem s4StarList s4StarList_nodup (c - 2) hj
      rw [hidx]
      simp; omega

/-- Helper: bit 0 of a disjoint OR is the sum of bit 0s. -/
private theorem and1_or_of_disj (a b : Nat) (h : (a &&& b) = 0) :
    ((a ||| b) &&& 1) = (a &&& 1) + (b &&& 1) := by
  rw [Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.and_one_is_mod]
  have ha0 : (a &&& b).testBit 0 = false := by rw [h]; exact Nat.zero_testBit 0
  rw [Nat.testBit_and] at ha0
  have ht : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
  have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hm2 : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by omega
  rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> rcases hm2 with hm2 | hm2 <;>
    simp [Nat.testBit_zero, ha2, hb2, hm2] at ht ha0 ⊢

/-- Helper: bit 0 is a 0/1 indicator. -/
private theorem and1_le_one (x : Nat) : (x &&& 1) ≤ 1 := by
  rw [Nat.and_one_is_mod]
  omega

/-- Helper: for any 3-partition of `[9]`, the bit-0 indicators sum to `1`. -/
private theorem three_partition_bit0_sum (a b c : Nat) (h : IsThreePartition a b c) :
    (a &&& 1) + (b &&& 1) + (c &&& 1) = 1 := by
  rcases h with ⟨_, _, _, hab, hac, hbc, hunion⟩
  have hab_c : ((a ||| b) &&& c) = 0 := by
    rw [Nat.and_or_distrib_right, hac, hbc]; simp
  have h1 := and1_or_of_disj (a ||| b) c hab_c
  have h2 := and1_or_of_disj a b hab
  rw [hunion] at h1
  have h511 : (511 &&& 1) = 1 := by decide
  omega

/-- Helper: `f58 x` depends only on `(popcount9 x, x &&& 1)` when `x` is not in the star. -/
private def isStar (x : Nat) : Bool :=
  let c := small9 x
  popcount9 c == 4 && (c &&& 1) == 1

/-- Helper: color in `{0, 1}` assigned to any non-star subset of `[9]`. -/
private def nonStarCol (sz : Nat) (b0 : Nat) : Nat :=
  let (csz, ch0) := if sz ≤ 4 then (sz, b0) else (9 - sz, 1 - b0)
  if (csz == 1 && ch0 == 0) || (csz == 3 && ch0 == 1) || (csz == 4 && ch0 == 0) then 0 else 1

private theorem f58_eq_nonStarCol (x : Nat) (hx : IsProper9 x) (hns : isStar x = false) :
    f58 x = nonStarCol (popcount9 x) (x &&& 1) := by
  have hx_lt : x < 512 := by have := hx.2; omega
  have hcompl_bit0 : ((511 - x) &&& 1) = 1 - (x &&& 1) := by
    have hd : (x &&& (511 - x)) = 0 := and_compl_eq_zero x hx_lt
    have ho := and1_or_of_disj x (511 - x) hd
    have hsum : (x ||| (511 - x)) = 511 := by
      rw [or_eq_add_of_and_zero x (511 - x) hd]; omega
    rw [hsum] at ho
    have h511 : (511 &&& 1) = 1 := by decide
    omega
  unfold f58 isStar nonStarCol at *
  dsimp only at *
  rw [hns]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hb0_le : (x &&& 1) ≤ 1 := and1_le_one x
  by_cases hle : popcount9 x ≤ 4
  · have hsmall : small9 x = x := by unfold small9; simp [hle]
    simp only [hsmall, hle, ↓reduceIte]
    have hbeq : ((x &&& 1) == 1) = !((x &&& 1) == 0) := by
      have : (x &&& 1) = 0 ∨ (x &&& 1) = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [hbeq]
    simp only [Bool.not_not]
  · have hsmall : small9 x = 511 - x := by unfold small9; simp [hle]
    simp only [hsmall, hle, ↓reduceIte, popcount9_compl x hx_lt, hcompl_bit0]
    have hbeq : ((1 - (x &&& 1)) == 1) = !((1 - (x &&& 1)) == 0) := by
      have : (x &&& 1) = 0 ∨ (x &&& 1) = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [hbeq]
    simp only [Bool.not_not]

/-- Finite check of `nonStarCol` avoiding rainbow triples for all 3-partitions of `(9, 1)`. -/
private theorem nonStarCol_no_rainbow :
    (List.range 8).all (fun i =>
      let sa := i + 1
      (List.range 8).all (fun j =>
        let sb := j + 1
        (List.range 8).all (fun k =>
          let sc := k + 1
          if sa + sb + sc != 9 then true
          else
            [(1, 0, 0), (0, 1, 0), (0, 0, 1)].all (fun (ha, hb, hc) =>
              nonStarCol sa ha == nonStarCol sb hb ||
              nonStarCol sa ha == nonStarCol sc hc ||
              nonStarCol sb hb == nonStarCol sc hc)))) = true := by
  decide

/-- Pure-kernel proof that `f58` is rainbow-3-partition-free on `[9]`. -/
theorem f58_is_rpf : IsRPF f58 := by
  refine ⟨f58_sym, ?_⟩
  intro a b c hpart
  have ⟨hsum, hp_sum⟩ := three_partition_sum a b c hpart
  have hb0_sum := three_partition_bit0_sum a b c hpart
  have ⟨ha0, hb0, hc0, _⟩ := hpart
  have ha_prop : IsProper9 a := ⟨ha0, by omega⟩
  have hb_prop : IsProper9 b := ⟨hb0, by omega⟩
  have hc_prop : IsProper9 c := ⟨hc0, by omega⟩
  have ha_bd := popcount9_bounds_of_proper a ha_prop
  have hb_bd := popcount9_bounds_of_proper b hb_prop
  have hc_bd := popcount9_bounds_of_proper c hc_prop
  -- Helper: any element of the star has `popcount9 ∈ {4, 5}` and `bit0 = 0` iff `popcount9 = 5`.
  have hstar_spec : ∀ x, IsProper9 x → isStar x = true →
      (popcount9 x = 4 ∧ (x &&& 1) = 1) ∨ (popcount9 x = 5 ∧ (x &&& 1) = 0) := by
    intro x hx hs
    unfold isStar small9 at hs
    dsimp only at hs
    by_cases hle : popcount9 x ≤ 4
    · simp only [hle, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hs
      exact Or.inl hs
    · simp only [hle, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hs
      have hx_lt : x < 512 := by have := hx.2; omega
      have hpc := popcount9_compl x hx_lt
      have hd : (x &&& (511 - x)) = 0 := and_compl_eq_zero x hx_lt
      have ho := and1_or_of_disj x (511 - x) hd
      have hsum' : (x ||| (511 - x)) = 511 := by
        rw [or_eq_add_of_and_zero x (511 - x) hd]; omega
      rw [hsum'] at ho
      have h511 : (511 &&& 1) = 1 := by decide
      right
      exact ⟨by omega, by omega⟩
  -- Key lookup lemma from `nonStarCol_no_rainbow`.
  have hlookup : ∀ sa sb sc ha hb hc,
      1 ≤ sa → sa ≤ 8 → 1 ≤ sb → sb ≤ 8 → 1 ≤ sc → sc ≤ 8 →
      sa + sb + sc = 9 →
      (ha = 1 ∧ hb = 0 ∧ hc = 0) ∨ (ha = 0 ∧ hb = 1 ∧ hc = 0) ∨ (ha = 0 ∧ hb = 0 ∧ hc = 1) →
      nonStarCol sa ha = nonStarCol sb hb ∨
      nonStarCol sa ha = nonStarCol sc hc ∨
      nonStarCol sb hb = nonStarCol sc hc := by
    intro sa sb sc ha hb hc ha1 ha8 hb1 hb8 hc1 hc8 hss hbit
    have h1 := List.all_eq_true.mp nonStarCol_no_rainbow (sa - 1) (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 (sb - 1) (List.mem_range.mpr (by omega))
    have h3 := List.all_eq_true.mp h2 (sc - 1) (List.mem_range.mpr (by omega))
    simp only [show sa - 1 + 1 = sa by omega, show sb - 1 + 1 = sb by omega,
               show sc - 1 + 1 = sc by omega, hss, bne_self_eq_false,
               Bool.false_eq_true, ↓reduceIte] at h3
    have hmem : (ha, hb, hc) ∈ [(1, 0, 0), (0, 1, 0), (0, 0, 1)] := by
      rcases hbit with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    have h4 := List.all_eq_true.mp h3 (ha, hb, hc) hmem
    simp only [Bool.or_eq_true, beq_iff_eq] at h4
    rcases h4 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  -- At most one of `a, b, c` can be in the star; in every case `nonStarCol_no_rainbow` closes it.
  have hbits :
      ((a &&& 1) = 1 ∧ (b &&& 1) = 0 ∧ (c &&& 1) = 0) ∨
      ((a &&& 1) = 0 ∧ (b &&& 1) = 1 ∧ (c &&& 1) = 0) ∨
      ((a &&& 1) = 0 ∧ (b &&& 1) = 0 ∧ (c &&& 1) = 1) := by
    have := and1_le_one a; have := and1_le_one b; have := and1_le_one c; omega
  cases hsa : isStar a
  · cases hsb : isStar b
    · cases hsc : isStar c
      · rw [f58_eq_nonStarCol a ha_prop hsa, f58_eq_nonStarCol b hb_prop hsb,
            f58_eq_nonStarCol c hc_prop hsc]
        exact hlookup (popcount9 a) (popcount9 b) (popcount9 c) (a &&& 1) (b &&& 1) (c &&& 1)
          ha_bd.1 ha_bd.2 hb_bd.1 hb_bd.2 hc_bd.1 hc_bd.2 hp_sum hbits
      · have hspec_c := hstar_spec c hc_prop hsc
        left
        rw [f58_eq_nonStarCol a ha_prop hsa, f58_eq_nonStarCol b hb_prop hsb]
        rcases hspec_c with ⟨hpc4, hc1⟩ | ⟨hpc5, hc0'⟩
        · have : (a &&& 1) = 0 := by omega
          have : (b &&& 1) = 0 := by omega
          have hcase : popcount9 a = 1 ∨ popcount9 a = 2 ∨ popcount9 a = 3 ∨ popcount9 a = 4 := by omega
          rcases hcase with h | h | h | h <;>
            (have : popcount9 b = 5 - popcount9 a := by omega) <;>
            simp [nonStarCol, h, this, ‹(a &&& 1) = 0›, ‹(b &&& 1) = 0›]
        · have hcase : popcount9 a = 1 ∨ popcount9 a = 2 ∨ popcount9 a = 3 := by omega
          have hab : ((a &&& 1) = 1 ∧ (b &&& 1) = 0) ∨ ((a &&& 1) = 0 ∧ (b &&& 1) = 1) := by omega
          rcases hcase with h | h | h <;> rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (have : popcount9 b = 4 - popcount9 a := by omega) <;>
            simp [nonStarCol, h, this, h1, h2]
    · have hspec_b := hstar_spec b hb_prop hsb
      cases hsc : isStar c
      · right; left
        rw [f58_eq_nonStarCol a ha_prop hsa, f58_eq_nonStarCol c hc_prop hsc]
        rcases hspec_b with ⟨hpb4, hb1⟩ | ⟨hpb5, hb0'⟩
        · have : (a &&& 1) = 0 := by omega
          have : (c &&& 1) = 0 := by omega
          have hcase : popcount9 a = 1 ∨ popcount9 a = 2 ∨ popcount9 a = 3 ∨ popcount9 a = 4 := by omega
          rcases hcase with h | h | h | h <;>
            (have : popcount9 c = 5 - popcount9 a := by omega) <;>
            simp [nonStarCol, h, this, ‹(a &&& 1) = 0›, ‹(c &&& 1) = 0›]
        · have hcase : popcount9 a = 1 ∨ popcount9 a = 2 ∨ popcount9 a = 3 := by omega
          have hac : ((a &&& 1) = 1 ∧ (c &&& 1) = 0) ∨ ((a &&& 1) = 0 ∧ (c &&& 1) = 1) := by omega
          rcases hcase with h | h | h <;> rcases hac with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (have : popcount9 c = 4 - popcount9 a := by omega) <;>
            simp [nonStarCol, h, this, h1, h2]
      · have hspec_c := hstar_spec c hc_prop hsc
        rcases hspec_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hspec_c with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · have hspec_a := hstar_spec a ha_prop hsa
    cases hsb : isStar b
    · cases hsc : isStar c
      · right; right
        rw [f58_eq_nonStarCol b hb_prop hsb, f58_eq_nonStarCol c hc_prop hsc]
        rcases hspec_a with ⟨hpa4, ha1⟩ | ⟨hpa5, ha0'⟩
        · have : (b &&& 1) = 0 := by omega
          have : (c &&& 1) = 0 := by omega
          have hcase : popcount9 b = 1 ∨ popcount9 b = 2 ∨ popcount9 b = 3 ∨ popcount9 b = 4 := by omega
          rcases hcase with h | h | h | h <;>
            (have : popcount9 c = 5 - popcount9 b := by omega) <;>
            simp [nonStarCol, h, this, ‹(b &&& 1) = 0›, ‹(c &&& 1) = 0›]
        · have hcase : popcount9 b = 1 ∨ popcount9 b = 2 ∨ popcount9 b = 3 := by omega
          have hbc : ((b &&& 1) = 1 ∧ (c &&& 1) = 0) ∨ ((b &&& 1) = 0 ∧ (c &&& 1) = 1) := by omega
          rcases hcase with h | h | h <;> rcases hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (have : popcount9 c = 4 - popcount9 b := by omega) <;>
            simp [nonStarCol, h, this, h1, h2]
      · have hspec_c := hstar_spec c hc_prop hsc
        rcases hspec_a with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hspec_c with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hspec_b := hstar_spec b hb_prop hsb
      rcases hspec_a with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hspec_b with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

end AntiRamsey9
