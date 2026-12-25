/-!
# Core Definitions for Rainbow-3-Partition-Free Colorings of `P([9])`

Pure-kernel `Init`-only Lean 4 formalization of complement-symmetric,
rainbow-3-partition-free (RPF) colorings on proper non-empty subsets of `[9]`,
represented both as `Nat` bitmasks `0 < s < 511` (for fast kernel proofs)
and via `Subset9 := Fin 512`.

Also includes a pure-kernel proof of `c5_eq_two` (no complement-symmetric
3-color rainbow-zero-sum-free coloring of `ℤ₅ˣ = {1,2,3,4}` hits all 3 colors),
together with the explicit 2-color witness `{1,4} ↦ 0, {2,3} ↦ 1`.
-/

namespace AntiRamsey9

/-- A subset of `[9]` encoded as a 9-bit bitmask in `Fin 512`. -/
abbrev Subset9 := Fin 512

/-- Complement of a 9-bit bitmask inside `[9]` (`511 = 2^9 - 1`). -/
def compl9 (s : Subset9) : Subset9 :=
  ⟨511 - s.val, by omega⟩

/-- Bitmask popcount on 9-bit subsets of `[9]`. -/
def popcount9 (n : Nat) : Nat :=
  (n % 2) + ((n / 2) % 2) + ((n / 4) % 2) + ((n / 8) % 2) +
  ((n / 16) % 2) + ((n / 32) % 2) + ((n / 64) % 2) + ((n / 128) % 2) +
  ((n / 256) % 2)

/-- Recursive `k`-bit popcount helper for clean inductive proofs. -/
def popcountK : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (n % 2) + popcountK k (n / 2)

/-- Exact equivalence between `popcount9` and `popcountK 9`. -/
theorem popcount9_eq_popcountK (n : Nat) : popcount9 n = popcountK 9 n := by
  unfold popcount9
  simp only [popcountK, Nat.div_div_eq_div_mul, Nat.add_zero, Nat.add_assoc]

/-- Proper non-empty subset of `[9]` (`0 < s < 511`). -/
def IsProper9 (s : Nat) : Prop :=
  0 < s ∧ s < 511

/-- Smaller-size canonical representative of a complementary pair `{s, 511 - s}`. -/
def small9 (s : Nat) : Nat :=
  if popcount9 s ≤ 4 then s else 511 - s

/-- Complement-invariant size `min(|s|, 9 - |s|)`. -/
def minSize (s : Nat) : Nat :=
  min (popcount9 s) (9 - popcount9 s)

/-- Ordered 3-partition of `[9]` into three non-empty pairwise-disjoint subsets. -/
def IsThreePartition (a b c : Nat) : Prop :=
  a > 0 ∧ b > 0 ∧ c > 0 ∧
  (a &&& b) = 0 ∧ (a &&& c) = 0 ∧ (b &&& c) = 0 ∧
  (a ||| b ||| c) = 511

/-- Complement symmetry on proper non-empty subsets of `[9]`. -/
def IsComplSym (f : Nat → Nat) : Prop :=
  ∀ s, IsProper9 s → f (511 - s) = f s

/-- Complement-symmetric rainbow-3-partition-free (RPF) coloring on `[9]`
    (per JKT Lemma 4.4). -/
structure IsRPF (f : Nat → Nat) : Prop where
  compl_eq : IsComplSym f
  no_rainbow_3 : ∀ a b c,
    IsThreePartition a b c → f a = f b ∨ f a = f c ∨ f b = f c

/-- Lowercase alias for `IsRPF`. -/
abbrev isRPF (f : Nat → Nat) : Prop := IsRPF f

/-- Minimum-size representative `s` of its color class `f s` among proper subsets. -/
def IsMinRep (f : Nat → Nat) (s : Nat) : Prop :=
  IsProper9 s ∧ ∀ t, IsProper9 t → f t = f s → popcount9 s ≤ popcount9 t

/-- Lowercase alias for `IsMinRep`. -/
abbrev isMinRep (f : Nat → Nat) (s : Nat) : Prop := IsMinRep f s

/-- Complement is an involution on `Subset9`. -/
theorem compl9_involutive (s : Subset9) : compl9 (compl9 s) = s := by
  apply Fin.ext
  simp only [compl9]
  omega

private theorem popcountK_le (k n : Nat) : popcountK k n ≤ k := by
  induction k generalizing n with
  | zero => simp [popcountK]
  | succ k ih =>
    simp only [popcountK]
    have := ih (n / 2)
    omega

private theorem popcountK_pos (k n : Nat) (h1 : 0 < n) (h2 : n < 2 ^ k) :
    1 ≤ popcountK k n := by
  induction k generalizing n with
  | zero => simp at h2; omega
  | succ k ih =>
    simp only [popcountK]
    by_cases hmod : n % 2 = 1
    · omega
    · have hdiv_pos : 0 < n / 2 := by omega
      have hdiv_lt : n / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at h2; omega
      have := ih (n / 2) hdiv_pos hdiv_lt
      omega

private theorem popcountK_compl (k n : Nat) (hn : n < 2 ^ k) :
    popcountK k (2 ^ k - 1 - n) = k - popcountK k n := by
  induction k generalizing n with
  | zero => simp [popcountK]
  | succ k ih =>
    simp only [popcountK]
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hdiv_lt : n / 2 < 2 ^ k := by omega
    have hdiv_eq : (2 ^ (k + 1) - 1 - n) / 2 = 2 ^ k - 1 - n / 2 := by omega
    have hmod_eq : (2 ^ (k + 1) - 1 - n) % 2 = 1 - n % 2 := by omega
    rw [hdiv_eq, hmod_eq, ih (n / 2) hdiv_lt]
    have hle := popcountK_le k (n / 2)
    omega

/-- Complement inverts `popcount9` on `[9]`. -/
theorem popcount9_compl (s : Nat) (hs : s < 512) :
    popcount9 (511 - s) = 9 - popcount9 s := by
  rw [popcount9_eq_popcountK, popcount9_eq_popcountK]
  exact popcountK_compl 9 s hs

/-- Complement preserves `small9`. -/
theorem small9_compl (s : Nat) (hs : s < 512) :
    small9 (511 - s) = small9 s := by
  unfold small9
  rw [popcount9_compl s hs]
  have hle : popcount9 s ≤ 9 := by
    rw [popcount9_eq_popcountK]
    exact popcountK_le 9 s
  by_cases h : popcount9 s ≤ 4
  · have h' : ¬ (9 - popcount9 s ≤ 4) := by omega
    simp [h, h']
    omega
  · have h' : 9 - popcount9 s ≤ 4 := by omega
    simp [h, h']

/-- Complement preserves `minSize`. -/
theorem minSize_compl (s : Nat) (hs : s < 512) :
    minSize (511 - s) = minSize s := by
  unfold minSize
  rw [popcount9_compl s hs]
  omega

/-- Every proper subset of `[9]` has `1 ≤ popcount9 s ≤ 8`. -/
theorem popcount9_bounds_of_proper (s : Nat) (hs : IsProper9 s) :
    1 ≤ popcount9 s ∧ popcount9 s ≤ 8 := by
  refine ⟨?_, ?_⟩
  · rw [popcount9_eq_popcountK]
    exact popcountK_pos 9 s hs.1 (by have := hs.2; omega)
  · have hc : popcount9 (511 - s) ≥ 1 := by
      rw [popcount9_eq_popcountK]
      exact popcountK_pos 9 (511 - s) (by have := hs.2; omega) (by have := hs.1; omega)
    rw [popcount9_compl s (by have := hs.2; omega)] at hc
    omega

/-- Disjoint bitwise OR equals arithmetic addition on `Nat`. -/
theorem or_eq_add_of_and_zero (a b : Nat) (h : (a &&& b) = 0) :
    (a ||| b) = a + b := by
  have haux : ∀ k : Nat, ∀ a b : Nat, a < 2 ^ k → b < 2 ^ k → (a &&& b) = 0 → (a ||| b) = a + b := by
    intro k
    induction k with
    | zero =>
      intro a b ha hb _
      have : a = 0 := by omega
      have : b = 0 := by omega
      subst_vars; simp
    | succ k ih =>
      intro a b ha hb h
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have hdiv_and : ((a / 2) &&& (b / 2)) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have hi : (a &&& b).testBit (i + 1) = false := by rw [h]; exact Nat.zero_testBit _
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
        rw [Nat.zero_testBit, Nat.testBit_and]
        exact hi
      have hmod_and : (a % 2) &&& (b % 2) = 0 := by
        have hi : (a &&& b).testBit 0 = false := by rw [h]; exact Nat.zero_testBit 0
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at hi
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2] at hi ⊢
      have hdiv_eq : ((a / 2) ||| (b / 2)) = a / 2 + b / 2 :=
        ih (a / 2) (b / 2) (by omega) (by omega) hdiv_and
      have hdiv_or : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, Nat.testBit_or, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ]
      have hmod_or : (a ||| b) % 2 = a % 2 + b % 2 := by
        have ht : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        have hm2 : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by omega
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> rcases hm2 with hm2 | hm2 <;>
          simp [Nat.testBit_zero, ha2, hb2, hm2] at ht hmod_and ⊢
      rw [hdiv_eq] at hdiv_or
      omega
  have hlt : max a b < 2 ^ (max a b + 1) := by
    have : ∀ n : Nat, n < 2 ^ (n + 1) := by
      intro n
      induction n with
      | zero => omega
      | succ n ih => rw [Nat.pow_succ]; omega
    exact this (max a b)
  exact haux (max a b + 1) a b (by omega) (by omega) h

private theorem div2_or (a b : Nat) : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [← Nat.testBit_succ, Nat.testBit_or, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ]

private theorem div2_and_zero (a b : Nat) (h : (a &&& b) = 0) : (a / 2) &&& (b / 2) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi : (a &&& b).testBit (i + 1) = false := by rw [h]; exact Nat.zero_testBit _
  rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
  rw [Nat.zero_testBit, Nat.testBit_and]
  exact hi

private theorem mod2_or_of_and_zero (a b : Nat) (h : (a &&& b) = 0) :
    (a ||| b) % 2 = a % 2 + b % 2 := by
  have ht : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
  have ha0 : (a &&& b).testBit 0 = false := by rw [h]; exact Nat.zero_testBit 0
  rw [Nat.testBit_and] at ha0
  have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hm2 : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by omega
  rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> rcases hm2 with hm2 | hm2 <;>
    simp [Nat.testBit_zero, ha2, hb2, hm2] at ht ha0 ⊢

private theorem popcountK_or_of_disj (k a b : Nat) (h : (a &&& b) = 0) :
    popcountK k (a ||| b) = popcountK k a + popcountK k b := by
  induction k generalizing a b with
  | zero => simp [popcountK]
  | succ k ih =>
    simp only [popcountK]
    rw [div2_or a b, mod2_or_of_and_zero a b h, ih (a / 2) (b / 2) (div2_and_zero a b h)]
    omega

/-- Disjoint bitmasks satisfy `popcount9 (a ||| b) = popcount9 a + popcount9 b`. -/
theorem popcount9_or_of_disj (a b : Nat) (h : (a &&& b) = 0) :
    popcount9 (a ||| b) = popcount9 a + popcount9 b := by
  rw [popcount9_eq_popcountK, popcount9_eq_popcountK, popcount9_eq_popcountK]
  exact popcountK_or_of_disj 9 a b h

/-- Every 3-partition of `[9]` sums to `511` in arithmetic and to `9` in `popcount9`. -/
theorem three_partition_sum (a b c : Nat) (h : IsThreePartition a b c) :
    a + b + c = 511 ∧ popcount9 a + popcount9 b + popcount9 c = 9 := by
  rcases h with ⟨ha, hb, hc, hab, hac, hbc, hunion⟩
  have hab_or : (a ||| b) = a + b := or_eq_add_of_and_zero a b hab
  have hab_c : ((a ||| b) &&& c) = 0 := by
    rw [Nat.and_or_distrib_right, hac, hbc]; simp
  have habc_or : ((a ||| b) ||| c) = (a ||| b) + c := or_eq_add_of_and_zero (a ||| b) c hab_c
  have hsum : a + b + c = 511 := by
    rw [hunion] at habc_or
    rw [hab_or] at habc_or
    omega
  have hp_ab : popcount9 (a ||| b) = popcount9 a + popcount9 b := popcount9_or_of_disj a b hab
  have hp_abc : popcount9 ((a ||| b) ||| c) = popcount9 (a ||| b) + popcount9 c :=
    popcount9_or_of_disj (a ||| b) c hab_c
  have hp_511 : popcount9 511 = 9 := by decide
  refine ⟨hsum, ?_⟩
  rw [hunion, hp_511, hp_ab] at hp_abc
  omega

/-- For every `n < 2 ^ k`, `n` and `2 ^ k - 1 - n` are bitwise disjoint. -/
private theorem and_compl_eq_zero_k (k n : Nat) (hn : n < 2 ^ k) :
    (n &&& (2 ^ k - 1 - n)) = 0 := by
  induction k generalizing n with
  | zero =>
    simp at hn
    subst hn
    simp
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hdiv_lt : n / 2 < 2 ^ k := by omega
    have hdiv_eq : (2 ^ (k + 1) - 1 - n) / 2 = 2 ^ k - 1 - n / 2 := by omega
    have hmod_eq : (2 ^ (k + 1) - 1 - n) % 2 = 1 - n % 2 := by omega
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit, Nat.testBit_and]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, hmod_eq]
      by_cases hm : n % 2 = 0 <;> simp [hm]
      have : n % 2 = 1 := by omega
      simp [this]
    | succ j =>
      have hi : ((n / 2) &&& ((2 ^ (k + 1) - 1 - n) / 2)).testBit j = false := by
        rw [hdiv_eq, ih (n / 2) hdiv_lt, Nat.zero_testBit]
      rw [Nat.testBit_and] at hi
      simpa [Nat.testBit_succ] using hi

/-- For every `x < 512`, `x` and `511 - x` are bitwise disjoint (`511 = 2^9 - 1`). -/
theorem and_compl_eq_zero (x : Nat) (hx : x < 512) : (x &&& (511 - x)) = 0 :=
  and_compl_eq_zero_k 9 x hx

/-- Disjointness of `a` with `511 - a - b` when `a, b < 512` and `(a &&& b) = 0`. -/
theorem and_compl_union_eq_zero (a b : Nat) (ha : a < 512) (hb : b < 512) (hab : (a &&& b) = 0) :
    (a &&& (511 - a - b)) = 0 := by
  have hor := or_eq_add_of_and_zero a b hab
  have hlt : a + b < 512 := by
    have : (a ||| b) < 2 ^ 9 := Nat.or_lt_two_pow (n := 9) ha hb
    omega
  have hdisj : ((a ||| b) &&& (511 - (a ||| b))) = 0 :=
    and_compl_eq_zero (a ||| b) (by omega)
  rw [Nat.and_or_distrib_right, hor] at hdisj
  have hsub : 511 - (a + b) = 511 - a - b := by omega
  rw [hsub] at hdisj
  apply Nat.eq_of_testBit_eq
  intro i
  have hi : ((a &&& (511 - a - b)) ||| (b &&& (511 - a - b))).testBit i = false := by
    rw [hdisj]; exact Nat.zero_testBit i
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at hi
  rw [Nat.zero_testBit]
  exact hi.1

/-- For disjoint proper `a, b` with `a + b < 511`, `(a, b, 511 - a - b)` is a 3-partition of `[9]`. -/
theorem three_partition_of_disj (a b : Nat) (ha : IsProper9 a) (hb : IsProper9 b)
    (hab : (a &&& b) = 0) (hlt : a + b < 511) :
    IsThreePartition a b (511 - a - b) := by
  refine ⟨ha.1, hb.1, by omega, hab, ?_, ?_, ?_⟩
  · exact and_compl_union_eq_zero a b (by have := ha.2; omega) (by have := hb.2; omega) hab
  · have hba : (b &&& a) = 0 := by rw [Nat.and_comm]; exact hab
    have := and_compl_union_eq_zero b a (by have := hb.2; omega) (by have := ha.2; omega) hba
    have : 511 - b - a = 511 - a - b := by omega
    rwa [← this]
  · have hac := and_compl_union_eq_zero a b (by have := ha.2; omega) (by have := hb.2; omega) hab
    have hba : (b &&& a) = 0 := by rw [Nat.and_comm]; exact hab
    have hbc := and_compl_union_eq_zero b a (by have := hb.2; omega) (by have := ha.2; omega) hba
    have hbc' : (b &&& (511 - a - b)) = 0 := by rwa [show 511 - b - a = 511 - a - b by omega] at hbc
    have hab_c : ((a ||| b) &&& (511 - a - b)) = 0 := by
      rw [Nat.and_or_distrib_right, hac, hbc']; simp
    rw [or_eq_add_of_and_zero (a ||| b) (511 - a - b) hab_c, or_eq_add_of_and_zero a b hab]
    omega

/-- Every minimum-size representative on `[9]` has `popcount9 s ≤ 4`. -/
theorem min_rep_le_four (f : Nat → Nat) (hf : IsRPF f) (s : Nat) (hs : IsMinRep f s) :
    popcount9 s ≤ 4 := by
  have hc_prop : IsProper9 (511 - s) := by
    have ⟨h1, h2⟩ := hs.1
    exact ⟨by omega, by omega⟩
  have hc_col : f (511 - s) = f s := hf.compl_eq s hs.1
  have hle : popcount9 s ≤ popcount9 (511 - s) := hs.2 (511 - s) hc_prop hc_col
  rw [popcount9_compl s (by have := hs.1.2; omega)] at hle
  omega

/-- A coloring `c` of `ℤ₅ˣ = {1,2,3,4}` (indexed by `0,1,2,3` representing `x = i + 1`)
    is rainbow-zero-sum-free if every zero-sum triple `(x + y + z) ≡ 0 (mod 5)` repeats a color. -/
def IsC5RZSF (c : Fin 4 → Fin 3) : Prop :=
  ∀ x y z : Fin 4,
    (x.val + 1 + (y.val + 1) + (z.val + 1)) % 5 = 0 →
      c x = c y ∨ c x = c z ∨ c y = c z

/-- Complement symmetry on `ℤ₅ˣ`: `c(1) = c(4)` and `c(2) = c(3)`. -/
def IsC5ComplSym (c : Fin 4 → Fin 3) : Prop :=
  c ⟨0, by omega⟩ = c ⟨3, by omega⟩ ∧ c ⟨1, by omega⟩ = c ⟨2, by omega⟩

/-- Explicit 2-color rainbow-zero-sum-free coloring of `ℤ₅ˣ`: `{1, 4} ↦ 0`, `{2, 3} ↦ 1`. -/
def c5Witness : Fin 4 → Fin 3
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨3, _⟩ => ⟨0, by omega⟩

/-- `c5Witness` is complement-symmetric, uses exactly 2 colors, and is rainbow-zero-sum-free. -/
theorem c5_two_color_witness :
    IsC5ComplSym c5Witness ∧ IsC5RZSF c5Witness ∧
    (∃ x : Fin 4, c5Witness x = ⟨0, by omega⟩) ∧
    (∃ y : Fin 4, c5Witness y = ⟨1, by omega⟩) ∧
    (∀ z : Fin 4, c5Witness z ≠ ⟨2, by omega⟩) := by
  refine ⟨⟨rfl, rfl⟩, ?_, ⟨⟨0, by omega⟩, rfl⟩, ⟨⟨1, by omega⟩, rfl⟩, ?_⟩
  · intro x y z h
    decide +revert
  · intro z
    decide +revert

/-- Exhaustive pure-kernel proof of `c₅ = 2` (complement-symmetric form):
    no complement-symmetric 3-coloring of `ℤ₅ˣ = {1,2,3,4}` is surjective onto all 3 colors
    (a fortiori, no complement-symmetric rainbow-zero-sum-free 3-coloring exists). -/
theorem c5_eq_two (c : Fin 4 → Fin 3) (hsym : IsC5ComplSym c) (_hrzsf : IsC5RZSF c) :
    ¬ (∀ k : Fin 3, ∃ x : Fin 4, c x = k) := by
  intro hsurj
  rcases hsym with ⟨h03, h12⟩
  obtain ⟨x0, hx0⟩ := hsurj ⟨0, by omega⟩
  obtain ⟨x1, hx1⟩ := hsurj ⟨1, by omega⟩
  obtain ⟨x2, hx2⟩ := hsurj ⟨2, by omega⟩
  have hval : ∀ x : Fin 4, c x = c ⟨0, by omega⟩ ∨ c x = c ⟨1, by omega⟩ := by
    intro x
    match x with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
    | ⟨2, _⟩ => exact Or.inr h12.symm
    | ⟨3, _⟩ => exact Or.inl h03.symm
  rcases hval x0 with h0 | h0 <;>
  rcases hval x1 with h1 | h1 <;>
  rcases hval x2 with h2 | h2 <;>
  · rw [hx0] at h0; rw [hx1] at h1; rw [hx2] at h2
    have v0 := congrArg Fin.val h0
    have v1 := congrArg Fin.val h1
    have v2 := congrArg Fin.val h2
    simp only at v0 v1 v2
    omega

end AntiRamsey9
