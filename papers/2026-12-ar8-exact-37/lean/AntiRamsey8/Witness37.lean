import AntiRamsey8.Obstructions

/-!
# Extremal 37-Color RPF Witness Coloring on `[8]`

Matches `witness_coloring_r8()` in `/tmp/probe_ar8_v2/solve_ar8.rs` (Janjić–Kamčev–Tukara
construction for even `r = 8`, `m = 4`):
- Color `0`: all subsets of size `1, 3, 5, 7` (i.e. `popcount8 s % 4 = 1` or `3`)
- Color `1`: all subsets of size `2, 6` (i.e. `popcount8 s % 4 = 2`)
- Colors `2..36`: the `35 = C(8, 4)/2` complementary pairs of 4-element subsets of `[8]`.

All proofs are pure-kernel `Init`-only (ZERO `sorry`, ZERO `native_decide`).
-/

namespace AntiRamsey8

/-- Index of `x` in `xs` (returns `0` if absent). -/
def listIdxOf (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if x == y then 0 else 1 + listIdxOf x ys

/-- Explicit 37-color extremal RPF coloring on `[8]`. -/
def f37 (s : Nat) : Nat :=
  let sz := popcount8 s
  if sz == 4 then
    2 + listIdxOf (canon8 s) s4CanonList
  else if sz % 4 == 2 then
    1
  else
    0

/-- `f37` is complement-symmetric on all proper non-empty subsets of `[8]`. -/
theorem f37_sym : IsComplSym f37 := by
  intro s hs
  unfold f37
  dsimp only
  have hpc := popcount8_compl s (by have := hs.2; omega)
  have hcan := canon8_compl s hs
  rw [hpc, hcan]
  have hbd := popcount8_bounds_of_proper s hs
  have h1 : (8 - popcount8 s == 4) = (popcount8 s == 4) := by
    by_cases h : popcount8 s = 4
    · simp [h]
    · have h' : 8 - popcount8 s ≠ 4 := by omega
      have hb1 : (8 - popcount8 s == 4) = false := beq_false_of_ne h'
      have hb2 : (popcount8 s == 4) = false := beq_false_of_ne h
      rw [hb1, hb2]
  have h2 : ((8 - popcount8 s) % 4 == 2) = (popcount8 s % 4 == 2) := by
    by_cases h : popcount8 s % 4 = 2
    · have h' : (8 - popcount8 s) % 4 = 2 := by omega
      simp [h, h']
    · have h' : (8 - popcount8 s) % 4 ≠ 2 := by omega
      have hb1 : ((8 - popcount8 s) % 4 == 2) = false := beq_false_of_ne h'
      have hb2 : (popcount8 s % 4 == 2) = false := beq_false_of_ne h
      rw [hb1, hb2]
  rw [h1, h2]

/-- Boolean check of complement symmetry across all 254 proper subsets of `[8]`. -/
theorem f37_sym_bool :
    (List.range 254).all (fun i => let s := i + 1; f37 (255 - s) == f37 s) = true := by
  rw [List.all_eq_true]
  intro i hi
  have hlt : i < 254 := List.mem_range.mp hi
  have hs : IsProper8 (i + 1) := ⟨by omega, by omega⟩
  exact beq_iff_eq.mpr (f37_sym (i + 1) hs)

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

/-- `s4CanonList` is duplicate-free. -/
theorem s4CanonList_nodup : s4CanonList.Nodup := by
  unfold s4CanonList
  exact List.Pairwise.filter _ List.nodup_range

/-- `f37` achieves every color in `0..36` (exact surjectivity onto 37 colors). -/
theorem f37_surj :
    (List.range 37).all (fun c => (List.range 127).any (fun i => f37 (i + 1) == c)) = true := by
  rw [List.all_eq_true]
  intro c hc
  have hlt : c < 37 := List.mem_range.mp hc
  rw [List.any_eq_true]
  by_cases hc0 : c = 0
  · subst hc0
    exact ⟨0, List.mem_range.mpr (by omega), by decide⟩
  · by_cases hc1 : c = 1
    · subst hc1
      exact ⟨2, List.mem_range.mpr (by omega), by decide⟩
    · have hj : c - 2 < s4CanonList.length := by rw [card_s4_canon]; omega
      let s := s4CanonList[c - 2]
      have hs_mem : s ∈ s4CanonList := List.getElem_mem hj
      have ⟨hs_lt128, hs_pc4⟩ : s < 128 ∧ popcount8 s = 4 := by
        unfold s4CanonList at hs_mem
        rw [List.mem_filter] at hs_mem
        exact ⟨List.mem_range.mp hs_mem.1, eq_of_beq hs_mem.2⟩
      have hs_pos : 1 ≤ s := by
        by_cases h0 : s = 0
        · rw [h0] at hs_pc4; simp [popcount8] at hs_pc4
        · omega
      refine ⟨s - 1, List.mem_range.mpr (by omega), ?_⟩
      have hs_eq : s - 1 + 1 = s := by omega
      rw [hs_eq]
      apply beq_iff_eq.mpr
      unfold f37
      dsimp only
      have hcan : canon8 s = s := by unfold canon8; simp [hs_lt128]
      rw [hs_pc4, hcan]
      have hidx : listIdxOf s s4CanonList = c - 2 :=
        listIdxOf_getElem s4CanonList s4CanonList_nodup (c - 2) hj
      rw [hidx]
      simp; omega

/-- Pure-kernel algebraic proof that `f37` is rainbow-3-partition-free on `[8]`:
    any 3-partition has `popcount8` summing to `8`, so at most one part has size `4`;
    in every remaining case (`(1, 2, 5)`, `(1, 3, 4)`, `(2, 2, 4)`, `(2, 3, 3)`, `(1, 1, 6)`),
    two parts share the same color in `{0, 1}`. -/
theorem f37_is_rpf : IsRPF f37 := by
  refine ⟨f37_sym, ?_⟩
  intro a b c hpart
  have ⟨hsum, hp_sum⟩ := three_partition_sum a b c hpart
  have ⟨ha0, hb0, hc0, _⟩ := hpart
  have ha_pos : 1 ≤ popcount8 a := (popcount8_bounds_of_proper a ⟨ha0, by omega⟩).1
  have hb_pos : 1 ≤ popcount8 b := (popcount8_bounds_of_proper b ⟨hb0, by omega⟩).1
  have hc_pos : 1 ≤ popcount8 c := (popcount8_bounds_of_proper c ⟨hc0, by omega⟩).1
  have hf_val : ∀ x, popcount8 x ≠ 4 → f37 x = if popcount8 x % 4 = 2 then 1 else 0 := by
    intro x hx
    unfold f37
    dsimp only
    simp [hx]
  by_cases ha4 : popcount8 a = 4
  · have hb4 : popcount8 b ≠ 4 := by omega
    have hc4 : popcount8 c ≠ 4 := by omega
    right; right
    rw [hf_val b hb4, hf_val c hc4]
    by_cases h1 : popcount8 b % 4 = 2 <;> by_cases h2 : popcount8 c % 4 = 2 <;> simp [h1, h2] <;> omega
  · by_cases hb4 : popcount8 b = 4
    · have hc4 : popcount8 c ≠ 4 := by omega
      right; left
      rw [hf_val a ha4, hf_val c hc4]
      by_cases h1 : popcount8 a % 4 = 2 <;> by_cases h2 : popcount8 c % 4 = 2 <;> simp [h1, h2] <;> omega
    · by_cases hc4 : popcount8 c = 4
      · left
        rw [hf_val a ha4, hf_val b hb4]
        by_cases h1 : popcount8 a % 4 = 2 <;> by_cases h2 : popcount8 b % 4 = 2 <;> simp [h1, h2] <;> omega
      · -- None of `a, b, c` has size 4; parity forces at least two of `a, b, c` to have odd size (color 0).
        have hodd_case :
            (popcount8 a % 4 ≠ 2 ∧ popcount8 b % 4 ≠ 2) ∨
            (popcount8 a % 4 ≠ 2 ∧ popcount8 c % 4 ≠ 2) ∨
            (popcount8 b % 4 ≠ 2 ∧ popcount8 c % 4 ≠ 2) := by
          omega
        rcases hodd_case with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; rw [hf_val a ha4, hf_val b hb4]; simp [h1, h2]
        · right; left; rw [hf_val a ha4, hf_val c hc4]; simp [h1, h2]
        · right; right; rw [hf_val b hb4, hf_val c hc4]; simp [h1, h2]

end AntiRamsey8
