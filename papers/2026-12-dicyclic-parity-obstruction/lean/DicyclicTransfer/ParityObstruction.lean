import DicyclicTransfer.BinomialBounds

/-!
# Theorems 2B, 2C, and 3: Unconditional Odd-m Obstruction & Sharp Even-m Positivity
Proves:
- `P_odd_neg_all` (Theorem 2B): for EVERY odd `m ≥ 3`, `P_val m (3 * m) 4 < 0`.
- `Z_dic_3_W11_neg`, `Z_dic_5_W21_neg`, `Z_dic_7_W21_neg`, `Z_dic_9_W21_neg`:
  explicit integer Hermitian witnesses directly on `Z_dic 2 2 m (W_GInt a b)`.
- `P_even_ge_four_u_pow` & `Z_dic_even_W_nonneg` (Theorem 3A):
  for EVERY even `m = 2 * k ≥ 2` and all `u, v : Nat` (and all `a, b : Int`),
  `P_val (2 * k) u v ≥ 4 * (u^2)^(2*k) ≥ 0`.
- `Z_dic_2_W_saturates` (Theorem 3B):
  for all `a : Int`, `Z_dic 2 2 2 (W_GInt a 0) = GInt.ofInt ((2 * (a * a)^2)^2)`.
-/

namespace DicyclicTransfer

/-- **Theorem 2B**: For EVERY odd integer `m ≥ 3`, `P_val m (3 * m) 4 < 0`,
    disproving Conjecture 4 of aiXiv:2612.09088 for every odd `m ≥ 3` via `W(√(3m), 2)`. -/
theorem P_odd_neg_all (m : Nat) (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    P_val m (3 * m) 4 < 0 := by
  by_cases h27 : 27 ≤ m
  · exact P_odd_neg_ge_27 m h27 hodd
  · have hcases : m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨
                  m = 15 ∨ m = 17 ∨ m = 19 ∨ m = 21 ∨ m = 23 ∨ m = 25 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- Explicit small-integer Hermitian witnesses directly on `Z_dic`: -/
theorem Z_dic_3_W11_neg : (Z_dic 2 2 3 (W_GInt 1 1)).re < 0 := by
  rw [Z_dic_3_W11_eq_neg2]; decide

theorem Z_dic_5_W21_neg : (Z_dic 2 2 5 (W_GInt 2 1)).re < 0 := by
  rw [Z_dic_W_eq_P_val 2 1 4]; decide

theorem Z_dic_7_W21_neg : (Z_dic 2 2 7 (W_GInt 2 1)).re < 0 := by
  rw [Z_dic_W_eq_P_val 2 1 6]; decide

theorem Z_dic_9_W21_neg : (Z_dic 2 2 9 (W_GInt 2 1)).re < 0 := by
  rw [Z_dic_W_eq_P_val 2 1 8]; decide

private theorem intSum_nonneg_of (n : Nat) (f : Nat → Int) (hf : ∀ j < n, 0 ≤ f j) :
    0 ≤ intSum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    unfold intSum
    have h1 := ih (fun j hj => hf j (by omega))
    have h2 := hf n (by omega)
    omega

private theorem intSum_ge_first (n : Nat) (f : Nat → Int) (hf : ∀ j < n + 1, 0 ≤ f j) :
    f 0 ≤ intSum (n + 1) f := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    unfold intSum
    have h1 := ih (fun j hj => hf j (by omega))
    have h2 := hf (n + 1) (by omega)
    omega

/-- **Theorem 3A**: For EVERY even `m = 2 * k` and ALL `u, v : Nat`,
    `P_val (2 * k) u v ≥ 4 * (u^2)^(2*k) ≥ 0`. -/
theorem P_even_ge_four_u_pow (k u v : Nat) :
    4 * (((u * u : Nat) : Int) ^ (2 * k)) ≤ P_val (2 * k) u v := by
  unfold P_val
  have hA := As_add_Aa_trace_nat u v (2 * k)
  have hB := Bp_sub_Bm_trace_nat u v (2 * k)
  have hpos1 : (-1 : Int) ^ (2 * k) = 1 := by
    rw [Int.pow_mul]; change (1 : Int) ^ k = 1; exact Int.one_pow
  rw [hpos1, Int.one_mul] at hB
  have h1 : 4 * (((u * u : Nat) : Int) ^ (2 * k)) ≤
      intSum (2 * k + 1) (fun j => ((choose (2 * k) j * (u * u) ^ (2 * k - j) * (SD_nat u v j).1 : Nat) : Int)) := by
    have h0 := intSum_ge_first (2 * k)
      (fun j => ((choose (2 * k) j * (u * u) ^ (2 * k - j) * (SD_nat u v j).1 : Nat) : Int))
      (fun j _ => Int.natCast_nonneg _)
    have hfirst : ((choose (2 * k) 0 * (u * u) ^ (2 * k - 0) * (SD_nat u v 0).1 : Nat) : Int) =
        4 * (((u * u : Nat) : Int) ^ (2 * k)) := by
      simp only [choose, Nat.sub_zero, SD_nat, Nat.one_mul, Int.natCast_mul, Int.natCast_pow]
      rw [Int.mul_comm]; rfl
    rw [hfirst] at h0
    exact h0
  have h2 : 0 ≤ intSum (2 * k + 1) (fun j =>
      if j % 4 = 2 then ((8 * choose (2 * k) j * (u * u) ^ (2 * k - j) * (u * v) ^ j : Nat) : Int) else 0) := by
    apply intSum_nonneg_of
    intro j _
    split
    · exact Int.natCast_nonneg _
    · exact Int.le_refl 0
  omega

/-- Corollary of Theorem 3A directly on `Z_dic`: for all `a, b : Int` and all `k ≥ 1`,
    `Z_{Dic_{2k}}(W(a, b); r, s, 1) ≥ 4 * a^(8k) ≥ 0`. -/
theorem Z_dic_even_W_nonneg (a b : Int) (k : Nat) (hk : 1 ≤ k) :
    0 ≤ (Z_dic 2 2 (2 * k) (W_GInt a b)).re := by
  have hm : 2 * k = (2 * k - 1) + 1 := by omega
  rw [hm, Z_dic_W_eq_P_val a b (2 * k - 1), ← hm]
  have ha : a * a = ((a.natAbs * a.natAbs : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natAbs_mul_self']
  have hb : b * b = ((b.natAbs * b.natAbs : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natAbs_mul_self']
  change 0 ≤ P_val (2 * k) (a * a) (b * b)
  rw [ha, hb]
  have hge := P_even_ge_four_u_pow k (a.natAbs * a.natAbs) (b.natAbs * b.natAbs)
  have hnn : 0 ≤ (((a.natAbs * a.natAbs * (a.natAbs * a.natAbs) : Nat) : Int) ^ (2 * k)) := by
    rw [← Int.natCast_pow]; exact Int.natCast_nonneg _
  omega

/-- **Theorem 3B (Exact Saturation at `m = 2`)**:
    `Z_{Dic_2}(W(a, 0); r, s, 1) = 4 * a^8 = (Tr(W(a, 0)^4))^2` for all `a : Int`. -/
theorem Z_dic_2_W_saturates (a : Int) :
    Z_dic 2 2 2 (W_GInt a 0) = GInt.ofInt ((2 * (a * a) ^ 2) ^ 2) := by
  rw [Z_dic_W_eq_P_val a 0 1]
  congr 1
  simp only [P_val, As, Aa, Bp, Bm, Mat2.pow, Mat2.mul, Mat2.id, Mat2.trace, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.sub_zero,
             Int.one_mul, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_neg,
             Int.pow_succ, Int.pow_zero]
  generalize a * a = u
  have h1 : (2 * (u * u)) * (2 * (u * u)) = 4 * (u * u * (u * u)) := by
    have : (2 : Int) * 2 = 4 := rfl
    rw [← this]; ac_rfl
  rw [h1]
  omega

end DicyclicTransfer
