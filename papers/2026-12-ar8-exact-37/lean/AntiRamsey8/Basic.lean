/-!
# Core Definitions for Rainbow-3-Partition-Free Colorings of `P([8])`

Pure-kernel `Init`-only Lean 4 formalization of complement-symmetric,
rainbow-3-partition-free (RPF) colorings on proper non-empty subsets of `[8]`,
represented as bitmasks `s : Nat` with `0 < s < 255`.
-/

namespace AntiRamsey8

/-- Bitmask popcount on 8-bit subsets of `[8]`. -/
def popcount8 (n : Nat) : Nat :=
  (n % 2) + ((n / 2) % 2) + ((n / 4) % 2) + ((n / 8) % 2) +
  ((n / 16) % 2) + ((n / 32) % 2) + ((n / 64) % 2) + ((n / 128) % 2)

/-- Recursive `k`-bit popcount helper for fast, recursion-free inductive proofs. -/
def popcountK : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (n % 2) + popcountK k (n / 2)

/-- Exact equivalence between `popcount8` and `popcountK 8`. -/
theorem popcount8_eq_popcountK (n : Nat) : popcount8 n = popcountK 8 n := by
  simp only [popcount8, popcountK, Nat.div_div_eq_div_mul]
  omega

/-- Proper non-empty subset of `[8]` (`0 < s < 255`). -/
def IsProper8 (s : Nat) : Prop :=
  0 < s ∧ s < 255

/-- Canonical representative of a complementary pair (`0 < s < 128`, bit 7 clear). -/
def IsCanon8 (s : Nat) : Prop :=
  0 < s ∧ s < 128

/-- Canonical representative mapping `s ↦ min(s, 255 - s)`. -/
def canon8 (s : Nat) : Nat :=
  if s < 128 then s else 255 - s

/-- Complement-invariant size `min(|s|, 8 - |s|)`. -/
def canonSize8 (s : Nat) : Nat :=
  min (popcount8 s) (8 - popcount8 s)

/-- Ordered 3-partition of `[8]` into three non-empty pairwise-disjoint subsets. -/
def IsThreePartition (a b c : Nat) : Prop :=
  a > 0 ∧ b > 0 ∧ c > 0 ∧
  (a &&& b) = 0 ∧ (a &&& c) = 0 ∧ (b &&& c) = 0 ∧
  (a ||| b ||| c) = 255

/-- Complement symmetry on proper non-empty subsets of `[8]`. -/
def IsComplSym (f : Nat → Nat) : Prop :=
  ∀ s, IsProper8 s → f (255 - s) = f s

/-- Complement-symmetric rainbow-3-partition-free (RPF) coloring on `[8]`. -/
structure IsRPF (f : Nat → Nat) : Prop where
  compl_eq : IsComplSym f
  no_rainbow_3 : ∀ a b c,
    IsThreePartition a b c → f a = f b ∨ f a = f c ∨ f b = f c

/-- Minimum-size representative `s` of its color class `f s` among proper subsets. -/
def IsMinRep (f : Nat → Nat) (s : Nat) : Prop :=
  IsProper8 s ∧ ∀ t, IsProper8 t → f t = f s → popcount8 s ≤ popcount8 t

/-- Complement preserves `canon8`. -/
theorem canon8_compl (s : Nat) (hs : IsProper8 s) :
    canon8 (255 - s) = canon8 s := by
  unfold canon8 IsProper8 at *
  split <;> split <;> omega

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

/-- Complement inverts `popcount8` on `[8]`. -/
theorem popcount8_compl (s : Nat) (hs : s < 256) :
    popcount8 (255 - s) = 8 - popcount8 s := by
  rw [popcount8_eq_popcountK, popcount8_eq_popcountK]
  exact popcountK_compl 8 s hs

/-- Every proper subset has `1 ≤ popcount8 s ≤ 7`. -/
theorem popcount8_bounds_of_proper (s : Nat) (hs : IsProper8 s) :
    1 ≤ popcount8 s ∧ popcount8 s ≤ 7 := by
  refine ⟨?_, ?_⟩
  · rw [popcount8_eq_popcountK]
    exact popcountK_pos 8 s hs.1 (by have := hs.2; omega)
  · have hc : popcount8 (255 - s) ≥ 1 := by
      rw [popcount8_eq_popcountK]
      exact popcountK_pos 8 (255 - s) (by have := hs.2; omega) (by have := hs.1; omega)
    rw [popcount8_compl s (by have := hs.2; omega)] at hc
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

/-- Disjoint bitmasks satisfy `popcount8 (a ||| b) = popcount8 a + popcount8 b`. -/
theorem popcount8_or_of_disj (a b : Nat) (h : (a &&& b) = 0) :
    popcount8 (a ||| b) = popcount8 a + popcount8 b := by
  rw [popcount8_eq_popcountK, popcount8_eq_popcountK, popcount8_eq_popcountK]
  exact popcountK_or_of_disj 8 a b h

/-- Every 3-partition of `[8]` sums to 255 in arithmetic and to 8 in `popcount8`. -/
theorem three_partition_sum (a b c : Nat) (h : IsThreePartition a b c) :
    a + b + c = 255 ∧ popcount8 a + popcount8 b + popcount8 c = 8 := by
  rcases h with ⟨ha, hb, hc, hab, hac, hbc, hunion⟩
  have hab_or : (a ||| b) = a + b := or_eq_add_of_and_zero a b hab
  have hab_c : ((a ||| b) &&& c) = 0 := by
    rw [Nat.and_or_distrib_right, hac, hbc]; simp
  have habc_or : ((a ||| b) ||| c) = (a ||| b) + c := or_eq_add_of_and_zero (a ||| b) c hab_c
  have hsum : a + b + c = 255 := by
    rw [hunion] at habc_or
    rw [hab_or] at habc_or
    omega
  have hp_ab : popcount8 (a ||| b) = popcount8 a + popcount8 b := popcount8_or_of_disj a b hab
  have hp_abc : popcount8 ((a ||| b) ||| c) = popcount8 (a ||| b) + popcount8 c :=
    popcount8_or_of_disj (a ||| b) c hab_c
  have hp_255 : popcount8 255 = 8 := by decide
  refine ⟨hsum, ?_⟩
  rw [hunion, hp_255, hp_ab] at hp_abc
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

/-- For every `x < 256`, `x` and `255 - x` are bitwise disjoint (`255 = 2^8 - 1`). -/
theorem and_compl_eq_zero (x : Nat) (hx : x < 256) : (x &&& (255 - x)) = 0 :=
  and_compl_eq_zero_k 8 x hx

/-- Disjointness of `a` with `255 - a - b` when `a, b < 256` and `(a &&& b) = 0`. -/
theorem and_compl_union_eq_zero (a b : Nat) (ha : a < 256) (hb : b < 256) (hab : (a &&& b) = 0) :
    (a &&& (255 - a - b)) = 0 := by
  have hor := or_eq_add_of_and_zero a b hab
  have hlt : a + b < 256 := by
    have : (a ||| b) < 2 ^ 8 := Nat.or_lt_two_pow (n := 8) ha hb
    omega
  have hdisj : ((a ||| b) &&& (255 - (a ||| b))) = 0 :=
    and_compl_eq_zero (a ||| b) (by omega)
  rw [Nat.and_or_distrib_right, hor] at hdisj
  have hsub : 255 - (a + b) = 255 - a - b := by omega
  rw [hsub] at hdisj
  apply Nat.eq_of_testBit_eq
  intro i
  have hi : ((a &&& (255 - a - b)) ||| (b &&& (255 - a - b))).testBit i = false := by
    rw [hdisj]; exact Nat.zero_testBit i
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at hi
  rw [Nat.zero_testBit]
  exact hi.1

/-- For disjoint proper `a, b` with `a + b < 255`, `(a, b, 255 - a - b)` is a 3-partition of `[8]`. -/
theorem three_partition_of_disj (a b : Nat) (ha : IsProper8 a) (hb : IsProper8 b)
    (hab : (a &&& b) = 0) (hlt : a + b < 255) :
    IsThreePartition a b (255 - a - b) := by
  refine ⟨ha.1, hb.1, by omega, hab, ?_, ?_, ?_⟩
  · exact and_compl_union_eq_zero a b (by have := ha.2; omega) (by have := hb.2; omega) hab
  · have hba : (b &&& a) = 0 := by rw [Nat.and_comm]; exact hab
    have := and_compl_union_eq_zero b a (by have := hb.2; omega) (by have := ha.2; omega) hba
    have : 255 - b - a = 255 - a - b := by omega
    rwa [← this]
  · have hac := and_compl_union_eq_zero a b (by have := ha.2; omega) (by have := hb.2; omega) hab
    have hba : (b &&& a) = 0 := by rw [Nat.and_comm]; exact hab
    have hbc := and_compl_union_eq_zero b a (by have := hb.2; omega) (by have := ha.2; omega) hba
    have hbc' : (b &&& (255 - a - b)) = 0 := by rwa [show 255 - b - a = 255 - a - b by omega] at hbc
    have hab_c : ((a ||| b) &&& (255 - a - b)) = 0 := by
      rw [Nat.and_or_distrib_right, hac, hbc']; simp
    rw [or_eq_add_of_and_zero (a ||| b) (255 - a - b) hab_c, or_eq_add_of_and_zero a b hab]
    omega

/-- Every minimum-size representative has `popcount8 s ≤ 4`. -/
theorem min_rep_le_four (f : Nat → Nat) (hf : IsRPF f) (s : Nat) (hs : IsMinRep f s) :
    popcount8 s ≤ 4 := by
  have hc_prop : IsProper8 (255 - s) := by
    have ⟨h1, h2⟩ := hs.1
    exact ⟨by omega, by omega⟩
  have hc_col : f (255 - s) = f s := hf.compl_eq s hs.1
  have hle : popcount8 s ≤ popcount8 (255 - s) := hs.2 (255 - s) hc_prop hc_col
  rw [popcount8_compl s (by have := hs.1.2; omega)] at hle
  omega

end AntiRamsey8
