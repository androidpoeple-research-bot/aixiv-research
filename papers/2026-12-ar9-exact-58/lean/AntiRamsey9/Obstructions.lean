import AntiRamsey9.Basic

/-!
# Structural Obstructions and Incidence Bounds for `ar*(9)`

Pure-kernel `Init`-only proofs for rainbow-3-partition-free (RPF) colorings on `[9]`:
1. `r4_intersecting`: Any two distinct-color size-4 min-reps `b₁, b₂ ∈ R₄` intersect.
2. `r3_r4_forbid_law`: Any `a ∈ R₃` and `b ∈ R₄` satisfy `(a &&& b) ≠ 0 ∧ (a &&& b) ≠ a`.
3. `r3_m3_free`: No three pairwise disjoint sets in `R₃` (with pairwise distinct colors)
   partition `[9]`.
4. `unique_complementary_pair_law`: For every 3-subset `c ⊂ [9]`, `R₃` cannot contain
   two distinct-color disjoint pairs `(a₁, b₁)` and `(a₂, b₂)` with pairwise distinct
   colors such that `a₁ ⊔ b₁ = a₂ ⊔ b₂ = [9] \ c`.
5. Exact pure-kernel `decide` incidence counts on `[9]`:
   `card_s3` (84), `card_s4` (126), `r3_forbids_21_r4`, `r4_forbidden_by_14_r3`,
   `star_card_56`, `star_forbids_6_if_in`, `star_forbids_11_if_not_in`.
6. `allowed_set_propagation_sound`: Soundness of allowed-set propagation on `[9]`.
-/

namespace AntiRamsey9

/-- **R4 Intersecting Law**: Any two distinct-color size-4 min-reps `b₁, b₂ ∈ R₄`
    must intersect (`(b₁ &&& b₂) ≠ 0`). -/
theorem r4_intersecting (f : Nat → Nat) (hf : IsRPF f) (b1 b2 : Nat)
    (h1 : IsMinRep f b1) (hp1 : popcount9 b1 = 4)
    (h2 : IsMinRep f b2) (hp2 : popcount9 b2 = 4)
    (hneq : f b1 ≠ f b2) :
    (b1 &&& b2) ≠ 0 := by
  intro hdisj
  have hor_pc : popcount9 (b1 ||| b2) = 8 := by
    rw [popcount9_or_of_disj b1 b2 hdisj, hp1, hp2]
  have hor_eq : (b1 ||| b2) = b1 + b2 := or_eq_add_of_and_zero b1 b2 hdisj
  have hor_lt : (b1 ||| b2) < 511 := by
    have hlt512 : (b1 ||| b2) < 2 ^ 9 :=
      Nat.or_lt_two_pow (n := 9) (by have := h1.1.2; omega) (by have := h2.1.2; omega)
    apply Nat.lt_of_le_of_ne (by omega)
    intro heq
    have : popcount9 511 = 9 := by decide
    rw [heq] at hor_pc
    omega
  let c := 511 - b1 - b2
  have hpart : IsThreePartition b1 b2 c :=
    three_partition_of_disj b1 b2 h1.1 h2.1 hdisj (by omega)
  have ⟨_, hpc_sum⟩ := three_partition_sum b1 b2 c hpart
  have hpc_c : popcount9 c = 1 := by omega
  have hc_prop : IsProper9 c := ⟨hpart.2.2.1, by have := h1.1.1; have := h2.1.1; omega⟩
  rcases hf.no_rainbow_3 b1 b2 c hpart with h | h | h
  · exact hneq h
  · have := h1.2 c hc_prop h.symm; omega
  · have := h2.2 c hc_prop h.symm; omega

/-- Helper: a size-3 min-rep `a` and size-4 min-rep `b` cannot be disjoint. -/
private theorem r3_r4_not_disj (f : Nat → Nat) (hf : IsRPF f) (a b : Nat)
    (ha : IsMinRep f a) (hpa : popcount9 a = 3)
    (hb : IsMinRep f b) (hpb : popcount9 b = 4) :
    (a &&& b) ≠ 0 := by
  intro hab
  have hor_pc : popcount9 (a ||| b) = 7 := by
    rw [popcount9_or_of_disj a b hab, hpa, hpb]
  have hor_eq : (a ||| b) = a + b := or_eq_add_of_and_zero a b hab
  have hor_lt : (a ||| b) < 511 := by
    have hlt512 : (a ||| b) < 2 ^ 9 :=
      Nat.or_lt_two_pow (n := 9) (by have := ha.1.2; omega) (by have := hb.1.2; omega)
    apply Nat.lt_of_le_of_ne (by omega)
    intro heq
    have : popcount9 511 = 9 := by decide
    rw [heq] at hor_pc
    omega
  let x := 511 - a - b
  have hpart : IsThreePartition a b x :=
    three_partition_of_disj a b ha.1 hb.1 hab (by omega)
  have ⟨_, hpc_sum⟩ := three_partition_sum a b x hpart
  have hpx : popcount9 x = 2 := by omega
  have hx_prop : IsProper9 x := ⟨hpart.2.2.1, by have := ha.1.1; have := hb.1.1; omega⟩
  have hne_ab : f a ≠ f b := by
    intro heq
    have := hb.2 a ha.1 heq
    omega
  have hne_ax : f a ≠ f x := by
    intro heq
    have := ha.2 x hx_prop heq.symm
    omega
  have hne_bx : f b ≠ f x := by
    intro heq
    have := hb.2 x hx_prop heq.symm
    omega
  rcases hf.no_rainbow_3 a b x hpart with h | h | h
  · exact hne_ab h
  · exact hne_ax h
  · exact hne_bx h

/-- Helper: if `(a &&& b) = a`, then `a` and `511 - b` are bitwise disjoint for `a, b < 512`. -/
private theorem and_compl_eq_zero_of_subset (a b : Nat) (_ha : a < 512) (hb : b < 512)
    (hsub : (a &&& b) = a) : (a &&& (511 - b)) = 0 := by
  have hb_disj : (b &&& (511 - b)) = 0 := and_compl_eq_zero b hb
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit, Nat.testBit_and]
  by_cases hai : a.testBit i = true
  · have hbi : b.testBit i = true := by
      have ht : (a &&& b).testBit i = true := by rw [hsub]; exact hai
      rw [Nat.testBit_and, Bool.and_eq_true] at ht
      exact ht.2
    have hci : (511 - b).testBit i = false := by
      have ht : (b &&& (511 - b)).testBit i = false := by rw [hb_disj]; exact Nat.zero_testBit i
      rw [Nat.testBit_and, hbi, Bool.true_and] at ht
      exact ht
    simp [hai, hci]
  · simp [Bool.eq_false_iff.mpr hai]

/-- **R3–R4 Forbid Law**: For any RPF coloring `f` on `[9]`, every size-3 min-rep `a`
    and every size-4 min-rep `b` satisfy `(a &&& b) ≠ 0 ∧ (a &&& b) ≠ a`
    (i.e. `A ∩ B ≠ ∅` and `A ⊄ B`). -/
theorem r3_r4_forbid_law (f : Nat → Nat) (hf : IsRPF f) (a b : Nat)
    (ha : IsMinRep f a) (hpa : popcount9 a = 3)
    (hb : IsMinRep f b) (hpb : popcount9 b = 4) :
    (a &&& b) ≠ 0 ∧ (a &&& b) ≠ a := by
  refine ⟨r3_r4_not_disj f hf a b ha hpa hb hpb, ?_⟩
  intro hsub
  have ha_lt : a < 512 := by have := ha.1.2; omega
  have hb_lt : b < 512 := by have := hb.1.2; omega
  let bc := 511 - b
  have hbc_prop : IsProper9 bc := by
    have ⟨hb1, hb2⟩ := hb.1
    exact ⟨by omega, by omega⟩
  have hbc_disj : (a &&& bc) = 0 := and_compl_eq_zero_of_subset a b ha_lt hb_lt hsub
  have hbc_pc : popcount9 bc = 5 := by
    rw [popcount9_compl b hb_lt, hpb]
  have hor_pc : popcount9 (a ||| bc) = 8 := by
    rw [popcount9_or_of_disj a bc hbc_disj, hpa, hbc_pc]
  have hor_eq : (a ||| bc) = a + bc := or_eq_add_of_and_zero a bc hbc_disj
  have hor_lt : (a ||| bc) < 511 := by
    have hlt512 : (a ||| bc) < 2 ^ 9 :=
      Nat.or_lt_two_pow (n := 9) ha_lt (by have := hbc_prop.2; omega)
    apply Nat.lt_of_le_of_ne (by omega)
    intro heq
    have : popcount9 511 = 9 := by decide
    rw [heq] at hor_pc
    omega
  let x := 511 - a - bc
  have hpart : IsThreePartition a bc x :=
    three_partition_of_disj a bc ha.1 hbc_prop hbc_disj (by omega)
  have ⟨_, hpc_sum⟩ := three_partition_sum a bc x hpart
  have hpx : popcount9 x = 1 := by omega
  have hx_prop : IsProper9 x := ⟨hpart.2.2.1, by have := ha.1.1; have := hbc_prop.1; omega⟩
  have hbc_col : f bc = f b := hf.compl_eq b hb.1
  have hne_abc : f a ≠ f bc := by
    rw [hbc_col]
    intro heq
    have := hb.2 a ha.1 heq
    omega
  have hne_ax : f a ≠ f x := by
    intro heq
    have := ha.2 x hx_prop heq.symm
    omega
  have hne_bcx : f bc ≠ f x := by
    rw [hbc_col]
    intro heq
    have := hb.2 x hx_prop heq.symm
    omega
  rcases hf.no_rainbow_3 a bc x hpart with h | h | h
  · exact hne_abc h
  · exact hne_ax h
  · exact hne_bcx h

/-- **R3 `M₃`-Free Law**: No three pairwise disjoint min-size-3 representatives
    with pairwise distinct colors can partition `[9]`. -/
theorem r3_m3_free (f : Nat → Nat) (hf : IsRPF f) (a b c : Nat)
    (_ha : IsMinRep f a) (_hpa : popcount9 a = 3)
    (_hb : IsMinRep f b) (_hpb : popcount9 b = 3)
    (_hc : IsMinRep f c) (_hpc : popcount9 c = 3)
    (hpart : IsThreePartition a b c)
    (hab : f a ≠ f b) (hac : f a ≠ f c) (hbc : f b ≠ f c) : False := by
  rcases hf.no_rainbow_3 a b c hpart with h | h | h
  · exact hab h
  · exact hac h
  · exact hbc h

/-- **Unique Complementary Pair Law**: For every 3-subset `c ⊂ [9]`, `R₃` cannot contain
    two disjoint pairs `(a₁, b₁)` and `(a₂, b₂)` with pairwise distinct colors such that
    both `(a₁, b₁, c)` and `(a₂, b₂, c)` are 3-partitions of `[9]`. -/
theorem unique_complementary_pair_law (f : Nat → Nat) (hf : IsRPF f) (c a1 b1 a2 b2 : Nat)
    (hpart1 : IsThreePartition a1 b1 c)
    (hpart2 : IsThreePartition a2 b2 c)
    (h1 : f a1 ≠ f b1) (h2 : f a2 ≠ f b2)
    (h12a : f a1 ≠ f a2) (h12b : f a1 ≠ f b2)
    (h21a : f b1 ≠ f a2) (h21b : f b1 ≠ f b2) : False := by
  have hc1 : f c = f a1 ∨ f c = f b1 := by
    rcases hf.no_rainbow_3 a1 b1 c hpart1 with h | h | h
    · exact absurd h h1
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hc2 : f c = f a2 ∨ f c = f b2 := by
    rcases hf.no_rainbow_3 a2 b2 c hpart2 with h | h | h
    · exact absurd h h2
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  rcases hc1 with hc1 | hc1 <;> rcases hc2 with hc2 | hc2
  · exact h12a (hc1.symm.trans hc2)
  · exact h12b (hc1.symm.trans hc2)
  · exact h21a (hc1.symm.trans hc2)
  · exact h21b (hc1.symm.trans hc2)

/-- Exact incidence predicate: 3-set `a` forbids 4-set `b` (`a ∩ b = ∅` or `a ⊂ b`). -/
def forbids34 (a b : Nat) : Bool :=
  (a &&& b) == 0 || (a &&& b) == a

/-- Balanced power-of-2 range builder `[lo, lo + 2^d)` (recursion depth `d`). -/
private def rangePow2 : Nat → Nat → List Nat
  | 0, lo => [lo]
  | d + 1, lo => rangePow2 d lo ++ rangePow2 d (lo + 2 ^ d)

/-- Balanced power-of-2 filter count over `[lo, lo + 2^d)`. -/
private def countPow2 : Nat → Nat → (Nat → Bool) → Nat
  | 0, lo, p => if p lo then 1 else 0
  | d + 1, lo, p => countPow2 d lo p + countPow2 d (lo + 2 ^ d) p

/-- Balanced power-of-2 universal check over `[lo, lo + 2^d)`. -/
private def allPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, p => p lo
  | d + 1, lo, p => allPow2 d lo p && allPow2 d (lo + 2 ^ d) p

private theorem length_filter_rangePow2 (d lo : Nat) (p : Nat → Bool) :
    ((rangePow2 d lo).filter p).length = countPow2 d lo p := by
  induction d generalizing lo with
  | zero => simp [rangePow2, countPow2]; cases h : p lo <;> simp [h]
  | succ d ih =>
    simp only [rangePow2, countPow2, List.filter_append, List.length_append, ih]

private theorem all_rangePow2 (d lo : Nat) (p : Nat → Bool) :
    (rangePow2 d lo).all p = allPow2 d lo p := by
  induction d generalizing lo with
  | zero => simp [rangePow2, allPow2]
  | succ d ih =>
    simp only [rangePow2, allPow2, List.all_append, ih]

private theorem rangePow2_eq_map (d lo : Nat) :
    rangePow2 d lo = (List.range (2 ^ d)).map (fun i => lo + i) := by
  induction d generalizing lo with
  | zero => simp [rangePow2]
  | succ d ih =>
    have hsplit : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    rw [rangePow2, ih lo, ih (lo + 2 ^ d), hsplit, List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp [Nat.add_assoc]

private theorem range512_eq_rangePow2 : List.range 512 = rangePow2 9 0 := by
  rw [rangePow2_eq_map 9 0]
  simp

/-- All 3-element subsets of `[9]`. -/
def s3List : List Nat :=
  (List.range 512).filter (fun s => popcount9 s == 3)

/-- All 4-element subsets of `[9]`. -/
def s4List : List Nat :=
  (List.range 512).filter (fun s => popcount9 s == 4)

/-- The star `S₄*` of all 4-element subsets of `[9]` containing element `0` (bit 0). -/
def s4StarList : List Nat :=
  s4List.filter (fun s => (s &&& 1) == 1)

/-- Exact count `|S₃| = C(9, 3) = 84`. -/
theorem card_s3 : s3List.length = 84 := by
  unfold s3List
  rw [range512_eq_rangePow2, length_filter_rangePow2]
  decide

/-- Exact count `|S₄| = C(9, 4) = 126`. -/
theorem card_s4 : s4List.length = 126 := by
  unfold s4List
  rw [range512_eq_rangePow2, length_filter_rangePow2]
  decide

/-- Exact count `|S₄*| = C(8, 3) = 56`. -/
theorem star_card_56 : s4StarList.length = 56 := by
  unfold s4StarList s4List
  rw [List.filter_filter, range512_eq_rangePow2, length_filter_rangePow2]
  decide

/-- Helper: exact count of forbidden 4-sets for a single 3-set `a`. -/
theorem r3_forbids_21_r4_of_sample :
    (s4List.filter (forbids34 7)).length = 21 := by
  unfold s4List
  rw [List.filter_filter, range512_eq_rangePow2, length_filter_rangePow2]
  decide

/-- Every `a ∈ S₃` forbids **exactly 21** 4-sets `b ∈ S₄` (15 disjoint + 6 supersets). -/
theorem r3_forbids_21_r4 :
    s3List.all (fun a => (s4List.filter (forbids34 a)).length == 21) = true := by
  unfold s3List s4List
  rw [List.all_filter, range512_eq_rangePow2, all_rangePow2]
  have hrew : ∀ a : Nat,
      ((rangePow2 9 0).filter (fun s => popcount9 s == 4) |>.filter (forbids34 a)).length =
      countPow2 9 0 (fun s => forbids34 a s && (popcount9 s == 4)) := by
    intro a
    rw [List.filter_filter, length_filter_rangePow2]
  simp only [hrew]
  decide

/-- Every `b ∈ S₄` is forbidden by **exactly 14** 3-sets `a ∈ S₃` (10 disjoint + 4 subsets). -/
theorem r4_forbidden_by_14_r3 :
    s4List.all (fun b => (s3List.filter (fun a => forbids34 a b)).length == 14) = true := by
  unfold s4List s3List
  rw [List.all_filter, range512_eq_rangePow2, all_rangePow2]
  have hrew : ∀ b : Nat,
      ((rangePow2 9 0).filter (fun s => popcount9 s == 3) |>.filter (fun a => forbids34 a b)).length =
      countPow2 9 0 (fun a => forbids34 a b && (popcount9 a == 3)) := by
    intro b
    rw [List.filter_filter, length_filter_rangePow2]
  simp only [hrew]
  decide

/-- Every `a ∈ S₃` with `0 ∈ a` forbids **exactly 6** 4-sets in `S₄*` (0 disjoint + 6 supersets). -/
theorem star_forbids_6_if_in :
    (s3List.filter (fun a => (a &&& 1) == 1)).all
      (fun a => (s4StarList.filter (forbids34 a)).length == 6) = true := by
  unfold s3List s4StarList s4List
  rw [List.filter_filter, List.all_filter, range512_eq_rangePow2, all_rangePow2]
  have hrew : ∀ a : Nat,
      (((rangePow2 9 0).filter (fun s => popcount9 s == 4) |>.filter (fun s => (s &&& 1) == 1)).filter (forbids34 a)).length =
      countPow2 9 0 (fun s => forbids34 a s && (s &&& 1) == 1 && (popcount9 s == 4)) := by
    intro a
    rw [List.filter_filter, List.filter_filter, length_filter_rangePow2]
  simp only [hrew]
  decide

/-- Every `a ∈ S₃` with `0 ∉ a` forbids **exactly 11** 4-sets in `S₄*` (10 disjoint + 1 superset). -/
theorem star_forbids_11_if_not_in :
    (s3List.filter (fun a => (a &&& 1) == 0)).all
      (fun a => (s4StarList.filter (forbids34 a)).length == 11) = true := by
  unfold s3List s4StarList s4List
  rw [List.filter_filter, List.all_filter, range512_eq_rangePow2, all_rangePow2]
  have hrew : ∀ a : Nat,
      (((rangePow2 9 0).filter (fun s => popcount9 s == 4) |>.filter (fun s => (s &&& 1) == 1)).filter (forbids34 a)).length =
      countPow2 9 0 (fun s => forbids34 a s && (s &&& 1) == 1 && (popcount9 s == 4)) := by
    intro a
    rw [List.filter_filter, List.filter_filter, length_filter_rangePow2]
  simp only [hrew]
  decide

/-- **Allowed-Set Propagation Soundness**:
    If `ca ∈ ma`, `cb ∈ mb`, `mc cc`, `ma ∩ mb = ∅`, and `{ca, cb, cc}` is not rainbow,
    then `cc ∈ mc ∩ (ma ∪ mb)`. -/
theorem allowed_set_propagation_sound (ma mb mc : Nat → Prop) (ca cb cc : Nat)
    (ha : ma ca) (hb : mb cb) (hc : mc cc)
    (hdisj : ∀ x, ¬ (ma x ∧ mb x))
    (hnot_rainbow : ca = cb ∨ ca = cc ∨ cb = cc) :
    mc cc ∧ (ma cc ∨ mb cc) := by
  refine ⟨hc, ?_⟩
  rcases hnot_rainbow with hab | hac | hbc
  · exact False.elim (hdisj cb ⟨hab ▸ ha, hb⟩)
  · exact Or.inl (hac ▸ ha)
  · exact Or.inr (hbc ▸ hb)

/-- **Allowed-Set Propagation Contradiction Soundness**:
    If no color satisfies `mc x ∧ (ma x ∨ mb x)`, then no valid coloring realizes `(ca, cb, cc)`. -/
theorem allowed_set_propagation_contradiction (ma mb mc : Nat → Prop) (ca cb cc : Nat)
    (ha : ma ca) (hb : mb cb) (hc : mc cc)
    (hdisj : ∀ x, ¬ (ma x ∧ mb x))
    (hnot_rainbow : ca = cb ∨ ca = cc ∨ cb = cc)
    (hempty : ∀ x, ¬ (mc x ∧ (ma x ∨ mb x))) : False :=
  hempty cc (allowed_set_propagation_sound ma mb mc ca cb cc ha hb hc hdisj hnot_rainbow)

end AntiRamsey9
