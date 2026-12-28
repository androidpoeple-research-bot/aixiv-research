/-
  RigidityTower.lean
  Proofs of Theorem 2 (Sharp Mod-8 Universal Rigidity & Mod-16 Parity Dichotomy),
  Theorem 3 (Exact c3-Invariance & Iterated 2^(4m-1)-Adic / 2^(4m)-Adic Rigidity Tower
  with all-m sharpness), and explicit extremal witnesses (S4, R5, single-C3 witnesses).
  Pure-Init Lean 4.37.1, zero Mathlib, zero sorry, zero native_decide.
-/
import Statement
import FiberDecomp

namespace SkewDoublingC4

/-! ### Theorem 2: Sharp Mod-8 Universal Rigidity & Mod-16 Parity Dichotomy -/

/--
  **Theorem 2(1) (Universal Mod-8 Rigidity)**:
  For every `k : Nat` and every `k`-vertex tournament `A`,
  `c4(D(A)) ≡ C(k + 1, 3) (mod 8)`.
-/
theorem c4_skewDouble_mod8 {k : Nat} (A : Tour k) :
    c4 (skewDouble A) % 8 = binom (k + 1) 3 % 8 := by
  have h := c4_skewDouble_exact A
  have hp := binom_pascal k
  have hassoc : 8 * ((k : Int) - 3) * (c3 A : Int) = 8 * (((k : Int) - 3) * (c3 A : Int)) := by
    rw [Int.mul_assoc]
  omega

/--
  **Theorem 2(2a) (Mod-16 Invariance for Odd `k`)**:
  For every odd `k` and every `k`-vertex tournament `A`,
  `c4(D(A)) ≡ c4(D(U_k)) (mod 16)`.
-/
theorem c4_skewDouble_mod16_odd {k : Nat} (hk : k % 2 = 1) (A : Tour k) :
    c4 (skewDouble A) % 16 = c4 (skewDouble (transitiveTour k)) % 16 := by
  have h1 := c4_skewDouble_exact A
  have h2 := c4_skewDouble_transitive k
  have heven : ∃ q : Int, (k : Int) - 3 = 2 * q := ⟨((k : Int) - 3) / 2, by omega⟩
  rcases heven with ⟨q, hq⟩
  rw [hq] at h1
  have hm : 8 * (2 * q) * (c3 A : Int) = 16 * (q * (c3 A : Int)) := by
    rw [← Int.mul_assoc 8 2 q]
    have : (8 : Int) * 2 = 16 := rfl
    rw [this, Int.mul_assoc]
  omega

/--
  **Theorem 2(2b) (Mod-16 Parity Law for Even `k`)**:
  For every even `k` and every `k`-vertex tournament `A`,
  `c4(D(A)) ≡ c4(D(U_k)) + 8 * (c3(A) mod 2) (mod 16)`.
-/
theorem c4_skewDouble_mod16_even {k : Nat} (hk : k % 2 = 0) (A : Tour k) :
    c4 (skewDouble A) % 16 = (c4 (skewDouble (transitiveTour k)) + 8 * (c3 A % 2)) % 16 := by
  have h1 := c4_skewDouble_exact A
  have h2 := c4_skewDouble_transitive k
  have hodd : ∃ q : Int, (k : Int) - 3 = 2 * q + 1 := ⟨((k : Int) - 4) / 2, by omega⟩
  rcases hodd with ⟨q, hq⟩
  rw [hq] at h1
  have hdecomp : 8 * (2 * q + 1) * (c3 A : Int) = 16 * (q * (c3 A : Int)) + 8 * (c3 A : Int) := by
    rw [Int.mul_add, Int.mul_one, Int.add_mul]
    have h82 : (8 : Int) * (2 * q) * (c3 A : Int) = 16 * (q * (c3 A : Int)) := by
      rw [← Int.mul_assoc 8 2 q]
      have : (8 : Int) * 2 = 16 := rfl
      rw [this, Int.mul_assoc]
    rw [h82]
  have hc3p : ∃ r : Int, (c3 A : Int) = 2 * r + ((c3 A % 2 : Nat) : Int) := ⟨(c3 A : Int) / 2, by omega⟩
  rcases hc3p with ⟨r, hr⟩
  have h8c : 8 * (c3 A : Int) = 16 * r + 8 * ((c3 A % 2 : Nat) : Int) := by
    rw [hr, Int.mul_add]
    have : (8 : Int) * (2 * r) = 16 * r := by rw [← Int.mul_assoc]; rfl
    rw [this]
  omega

/-! ### Theorem 3: Exact `c3`-Invariance & Iterated `2^(4m-1)`-Adic Rigidity Tower -/

/--
  **Theorem 3(1) (Exact `c3`-Invariance for All `m ≥ 1`)**:
  For every `m ≥ 1`, `k : Nat`, and `A : Tour k`,
  `c3(D^(m)(A)) = 2 * C(2^(m-1) * k + 1, 3)`.
-/
theorem c3_iterSkewDouble_exact {k : Nat} (m : Nat) (hm : 1 ≤ m) (A : Tour k) :
    c3 (iterSkewDouble m A) = 2 * binom (2 ^ (m - 1) * k + 1) 3 := by
  cases m with
  | zero => omega
  | succ m' =>
    change c3 (skewDouble (iterSkewDouble m' A)) = 2 * binom (2 ^ m' * k + 1) 3
    rw [c3_skewDouble_exact (iterSkewDouble m' A), iterSize_eq m' k]

/--
  **Theorem 3(2) (Exact Iterated `c4`-Difference Identity)**:
  For every `m ≥ 1`, `k : Nat`, and `A : Tour k`,
  `c4(D^(m)(A)) - c4(D^(m)(U_k)) = 2^(4m - 1) * (-(k - 3) * c3(A) + 2 * c4(A))`.
-/
theorem c4_iterSkewDouble_diff {k : Nat} (m : Nat) (hm : 1 ≤ m) (A : Tour k) :
    (c4 (iterSkewDouble m A) : Int) - (c4 (iterSkewDouble m (transitiveTour k)) : Int) =
    ((2 ^ (4 * m - 1) : Nat) : Int) * (-(((k : Int) - 3) * (c3 A : Int)) + 2 * (c4 A : Int)) := by
  induction m with
  | zero => omega
  | succ m' ih =>
    cases m' with
    | zero =>
      change (c4 (skewDouble A) : Int) - (c4 (skewDouble (transitiveTour k)) : Int) =
             ((2 ^ 3 : Nat) : Int) * (-(((k : Int) - 3) * (c3 A : Int)) + 2 * (c4 A : Int))
      have h1 := c4_skewDouble_exact A
      have h2 := c4_skewDouble_transitive k
      have h8 : ((2 ^ 3 : Nat) : Int) = 8 := rfl
      rw [h8, Int.mul_add, Int.mul_neg, ← Int.mul_assoc 8 ((k : Int) - 3) (c3 A : Int),
          ← Int.mul_assoc 8 2 (c4 A : Int)]
      have h16 : (8 : Int) * 2 = 16 := rfl
      rw [h16]
      omega
    | succ m'' =>
      have hm' : 1 ≤ m'' + 1 := by omega
      have hih := ih hm'
      change (c4 (skewDouble (iterSkewDouble (m'' + 1) A)) : Int) -
             (c4 (skewDouble (iterSkewDouble (m'' + 1) (transitiveTour k))) : Int) = _
      have hA := c4_skewDouble_exact (iterSkewDouble (m'' + 1) A)
      have hU := c4_skewDouble_exact (iterSkewDouble (m'' + 1) (transitiveTour k))
      have hc3A := c3_iterSkewDouble_exact (m'' + 1) hm' A
      have hc3U := c3_iterSkewDouble_exact (m'' + 1) hm' (transitiveTour k)
      have hc3_eq : c3 (iterSkewDouble (m'' + 1) A) = c3 (iterSkewDouble (m'' + 1) (transitiveTour k)) := by
        rw [hc3A, hc3U]
      have hstep :
          (c4 (skewDouble (iterSkewDouble (m'' + 1) A)) : Int) -
          (c4 (skewDouble (iterSkewDouble (m'' + 1) (transitiveTour k))) : Int) =
          16 * ((c4 (iterSkewDouble (m'' + 1) A) : Int) -
                (c4 (iterSkewDouble (m'' + 1) (transitiveTour k)) : Int)) := by
        rw [hA, hU, hc3_eq]
        omega
      rw [hstep, hih, ← Int.mul_assoc]
      have hpow : (16 : Int) * ((2 ^ (4 * (m'' + 1) - 1) : Nat) : Int) =
                  ((2 ^ (4 * (m'' + 2) - 1) : Nat) : Int) := by
        have hnat : 16 * 2 ^ (4 * (m'' + 1) - 1) = 2 ^ (4 * (m'' + 2) - 1) := by
          have hexp : 4 * (m'' + 2) - 1 = (4 * (m'' + 1) - 1) + 4 := by omega
          rw [hexp, Nat.pow_add]
          have h24 : 2 ^ 4 = 16 := rfl
          rw [h24, Nat.mul_comm]
        exact_mod_cast hnat
      rw [hpow]

/-- Helper: integer divisibility by positive `d : Nat` implies equal `Nat` remainders mod `d`. -/
private theorem nat_mod_eq_of_int_sub_eq_mul (a b d : Nat) (q : Int)
    (h : (a : Int) - (b : Int) = (d : Int) * q) : a % d = b % d := by
  have hd : (a : Int) % (d : Int) = (b : Int) % (d : Int) := by
    have ha : (a : Int) = (b : Int) + (d : Int) * q := by omega
    rw [ha, Int.add_mul_emod_self_left]
  exact_mod_cast hd

/--
  **Theorem 3(3a) (Universal `2^(4m-1)`-Adic Rigidity Tower)**:
  For every `m ≥ 1`, `k : Nat`, and `A : Tour k`,
  `c4(D^(m)(A)) ≡ c4(D^(m)(U_k)) (mod 2^(4m-1))`.
-/
theorem c4_iterSkewDouble_mod_tower_all {k : Nat} (m : Nat) (hm : 1 ≤ m) (A : Tour k) :
    c4 (iterSkewDouble m A) % (2 ^ (4 * m - 1)) =
    c4 (iterSkewDouble m (transitiveTour k)) % (2 ^ (4 * m - 1)) :=
  nat_mod_eq_of_int_sub_eq_mul _ _ _ _ (c4_iterSkewDouble_diff m hm A)

/--
  **Theorem 3(3b) (Odd-`k` `2^(4m)`-Adic Rigidity Tower)**:
  For every `m ≥ 1`, odd `k`, and `A : Tour k`,
  `c4(D^(m)(A)) ≡ c4(D^(m)(U_k)) (mod 2^(4m))`.
-/
theorem c4_iterSkewDouble_mod_tower_odd {k : Nat} (hk : k % 2 = 1) (m : Nat) (hm : 1 ≤ m) (A : Tour k) :
    c4 (iterSkewDouble m A) % (2 ^ (4 * m)) =
    c4 (iterSkewDouble m (transitiveTour k)) % (2 ^ (4 * m)) := by
  have hdiff := c4_iterSkewDouble_diff m hm A
  have heven : ∃ q : Int, (k : Int) - 3 = 2 * q := ⟨((k : Int) - 3) / 2, by omega⟩
  rcases heven with ⟨q, hq⟩
  have hfac : -(((k : Int) - 3) * (c3 A : Int)) + 2 * (c4 A : Int) =
              2 * (-(q * (c3 A : Int)) + (c4 A : Int)) := by
    rw [hq, Int.mul_assoc, Int.mul_add, Int.mul_neg]
  rw [hfac, ← Int.mul_assoc] at hdiff
  have hpow : ((2 ^ (4 * m - 1) : Nat) : Int) * 2 = ((2 ^ (4 * m) : Nat) : Int) := by
    have hnat : 2 ^ (4 * m - 1) * 2 = 2 ^ (4 * m) := by
      have hexp : 4 * m = (4 * m - 1) + 1 := by omega
      conv => rhs; rw [hexp, Nat.pow_succ]
    exact_mod_cast hnat
  rw [hpow] at hdiff
  exact nat_mod_eq_of_int_sub_eq_mul _ _ _ _ hdiff

/-! ### Explicit Sharpness & Extremal Equality Witnesses (`k = 4, 5`) -/

/-- Flipping the single arc `0 ↔ 2` in `U_k` creates a single 3-cycle `(0,1,2)` and no 4-cycles. -/
def tourSingleC3 (k : Nat) : Tour k where
  adj i j :=
    if i.val = 0 ∧ j.val = 2 then false
    else if i.val = 2 ∧ j.val = 0 then true
    else decide (i.val < j.val)
  irrefl i := by simp; omega
  asym i j h := by
    have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
    by_cases h02 : i.val = 0 ∧ j.val = 2
    · rcases h02 with ⟨hi, hj⟩; simp [hi, hj]
    · by_cases h20 : i.val = 2 ∧ j.val = 0
      · rcases h20 with ⟨hi, hj⟩; simp [hi, hj]
      · have h02' : ¬ (j.val = 0 ∧ i.val = 2) := fun ⟨hj, hi⟩ => h20 ⟨hi, hj⟩
        have h20' : ¬ (j.val = 2 ∧ i.val = 0) := fun ⟨hj, hi⟩ => h02 ⟨hi, hj⟩
        simp only [h02, h20, h02', h20', ↓reduceIte]
        by_cases hlt : i.val < j.val
        · have hgt : ¬ j.val < i.val := by omega
          simp [hlt, hgt]
        · have hgt : j.val < i.val := by omega
          simp [hlt, hgt]

/-- Strong 4-tournament `S_4` (reversing `0 → 3` in `U_4` to `3 → 0`): `c3 = 2, c4 = 1`. -/
def tourStrong4 : Tour 4 where
  adj i j :=
    if i.val = 0 ∧ j.val = 3 then false
    else if i.val = 3 ∧ j.val = 0 then true
    else decide (i.val < j.val)
  irrefl i := by simp; omega
  asym i j h := by
    have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
    by_cases h03 : i.val = 0 ∧ j.val = 3
    · rcases h03 with ⟨hi, hj⟩; simp [hi, hj]
    · by_cases h30 : i.val = 3 ∧ j.val = 0
      · rcases h30 with ⟨hi, hj⟩; simp [hi, hj]
      · have h03' : ¬ (j.val = 0 ∧ i.val = 3) := fun ⟨hj, hi⟩ => h30 ⟨hi, hj⟩
        have h30' : ¬ (j.val = 3 ∧ i.val = 0) := fun ⟨hj, hi⟩ => h03 ⟨hi, hj⟩
        simp only [h03, h30, h03', h30', ↓reduceIte]
        by_cases hlt : i.val < j.val
        · have hgt : ¬ j.val < i.val := by omega
          simp [hlt, hgt]
        · have hgt : j.val < i.val := by omega
          simp [hlt, hgt]

/-- Regular 5-tournament `R_5` (`i → j` iff `(j - i) mod 5 ∈ {1, 2}`): `c3 = 5, c4 = 5`. -/
def tourRegular5 : Tour 5 where
  adj i j :=
    let d := (j.val + 5 - i.val) % 5
    decide (d = 1 ∨ d = 2)
  irrefl i := by
    simp
  asym i j h := by
    have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
    have hi : i.val < 5 := i.isLt
    have hj : j.val < 5 := j.isLt
    have hd : (j.val + 5 - i.val) % 5 + (i.val + 5 - j.val) % 5 = 5 := by omega
    have hpos1 : 1 ≤ (j.val + 5 - i.val) % 5 := by omega
    have hlt1 : (j.val + 5 - i.val) % 5 < 5 := by omega
    by_cases h12 : (j.val + 5 - i.val) % 5 = 1 ∨ (j.val + 5 - i.val) % 5 = 2
    · have h34 : ¬ ((i.val + 5 - j.val) % 5 = 1 ∨ (i.val + 5 - j.val) % 5 = 2) := by omega
      simp [h12, h34]
    · have h34 : (i.val + 5 - j.val) % 5 = 1 ∨ (i.val + 5 - j.val) % 5 = 2 := by omega
      simp [h12, h34]

theorem witness_singleC3_4_counts : c3 (tourSingleC3 4) = 1 ∧ c4 (tourSingleC3 4) = 0 := by
  constructor <;> decide

theorem witness_singleC3_5_counts : c3 (tourSingleC3 5) = 1 ∧ c4 (tourSingleC3 5) = 0 := by
  constructor <;> decide

theorem witness_strong4_counts : c3 tourStrong4 = 2 ∧ c4 tourStrong4 = 1 := by
  constructor <;> decide

theorem witness_regular5_counts : c3 tourRegular5 = 5 ∧ c4 tourRegular5 = 5 := by
  constructor <;> decide

/-- Sharpness of universal mod-8 rigidity (and even-`k` mod-16 dependence) at `k = 4`: `50` vs `42`. -/
theorem sharpness_mod16_k4 :
    c4 (skewDouble (transitiveTour 4)) = 50 ∧ c4 (skewDouble (tourSingleC3 4)) = 42 := by
  have hU := c4_skewDouble_transitive 4
  have hA := c4_skewDouble_exact (tourSingleC3 4)
  have ⟨hc3, hc4⟩ := witness_singleC3_4_counts
  rw [hc3, hc4] at hA
  have hb2 : binom 4 2 = 6 := rfl
  have hb3 : binom 4 3 = 4 := rfl
  have hb4 : binom 4 4 = 1 := rfl
  rw [hb2, hb3, hb4] at hU hA
  omega

/-- Sharpness of odd-`k` mod-16 rigidity modulo `32` at `k = 5`: `140` vs `124`. -/
theorem sharpness_mod32_k5 :
    c4 (skewDouble (transitiveTour 5)) = 140 ∧ c4 (skewDouble (tourSingleC3 5)) = 124 := by
  have hU := c4_skewDouble_transitive 5
  have hA := c4_skewDouble_exact (tourSingleC3 5)
  have ⟨hc3, hc4⟩ := witness_singleC3_5_counts
  rw [hc3, hc4] at hA
  have hb2 : binom 5 2 = 10 := rfl
  have hb3 : binom 5 3 = 10 := rfl
  have hb4 : binom 5 4 = 5 := rfl
  rw [hb2, hb3, hb4] at hU hA
  omega

/-- Non-transitive extremal equality witnesses: `c4(D(S_4)) = 50 = c4(D(U_4))` and `c4(D(R_5)) = 140 = c4(D(U_5))`. -/
theorem extremal_equality_witnesses :
    c4 (skewDouble tourStrong4) = 50 ∧ c4 (skewDouble tourRegular5) = 140 := by
  have h4 := c4_skewDouble_exact tourStrong4
  have h5 := c4_skewDouble_exact tourRegular5
  have ⟨c3_4, c4_4⟩ := witness_strong4_counts
  have ⟨c3_5, c4_5⟩ := witness_regular5_counts
  rw [c3_4, c4_4] at h4
  rw [c3_5, c4_5] at h5
  have b42 : binom 4 2 = 6 := rfl
  have b43 : binom 4 3 = 4 := rfl
  have b44 : binom 4 4 = 1 := rfl
  have b52 : binom 5 2 = 10 := rfl
  have b53 : binom 5 3 = 10 := rfl
  have b54 : binom 5 4 = 5 := rfl
  rw [b42, b43, b44] at h4
  rw [b52, b53, b54] at h5
  omega

/--
  **All-`m` Sharpness of the `2^(4m-1)`-Adic Tower**:
  For every `m ≥ 1`, `c4(D^(m)(U_4)) - c4(D^(m)(tourSingleC3 4)) = 2^(4m - 1)`.
-/
theorem c4_iterSkewDouble_sharp_all (m : Nat) (hm : 1 ≤ m) :
    (c4 (iterSkewDouble m (transitiveTour 4)) : Int) -
    (c4 (iterSkewDouble m (tourSingleC3 4)) : Int) =
    ((2 ^ (4 * m - 1) : Nat) : Int) := by
  have h := c4_iterSkewDouble_diff m hm (tourSingleC3 4)
  have ⟨hc3, hc4⟩ := witness_singleC3_4_counts
  rw [hc3, hc4] at h
  omega

/--
  **All-`m` Sharpness of the Odd-`k` `2^(4m)`-Adic Tower**:
  For every `m ≥ 1`, `c4(D^(m)(U_5)) - c4(D^(m)(tourSingleC3 5)) = 2^(4m)`.
-/
theorem c4_iterSkewDouble_sharp_odd (m : Nat) (hm : 1 ≤ m) :
    (c4 (iterSkewDouble m (transitiveTour 5)) : Int) -
    (c4 (iterSkewDouble m (tourSingleC3 5)) : Int) =
    ((2 ^ (4 * m) : Nat) : Int) := by
  have h := c4_iterSkewDouble_diff m hm (tourSingleC3 5)
  have ⟨hc3, hc4⟩ := witness_singleC3_5_counts
  rw [hc3, hc4] at h
  have hpow : ((2 ^ (4 * m - 1) : Nat) : Int) * 2 = ((2 ^ (4 * m) : Nat) : Int) := by
    have hnat : 2 ^ (4 * m - 1) * 2 = 2 ^ (4 * m) := by
      have hexp : 4 * m = (4 * m - 1) + 1 := by omega
      conv => rhs; rw [hexp, Nat.pow_succ]
    exact_mod_cast hnat
  omega

end SkewDoublingC4
