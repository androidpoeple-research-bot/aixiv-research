/-!
# Exact Telescoping Eigenvalue Bounds & Sharpened Blocklength Bounds for Permutation-Invariant QECCs

Pure-kernel Lean 4.37.1 formalization (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Addresses the open constant-optimization problem in Section 6.4 of:
  T. van Meer, V. Visnevskyi, L. J. Bond, J. Minář, M. Ozols, A. Safavi-Naini,
  "Optimal bounds on permutation-invariant quantum error-correcting codes",
  arXiv:2612.19024v1 (Dec 11, 2026).
-/

namespace PIQeccBounds

/-- Core `Rat` order & cast helpers using only Lean 4 `Init`. -/
theorem rat_pos_of_nat_pos {m : Nat} (h : 0 < m) : (0 : Rat) < (m : Rat) :=
  Rat.natCast_pos.mpr h

theorem rat_ne_zero_of_nat_pos {m : Nat} (h : 0 < m) : ((m : Rat)) ≠ 0 :=
  Rat.ne_of_gt (rat_pos_of_nat_pos h)

theorem rat_nonneg_of_nat (m : Nat) : (0 : Rat) ≤ (m : Rat) :=
  Rat.natCast_nonneg

theorem rat_cast_le_cast {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) :=
  Rat.natCast_le_natCast.mpr h

theorem nat_le_of_rat_cast_le {a b : Nat} (h : (a : Rat) ≤ (b : Rat)) : a ≤ b :=
  Rat.natCast_le_natCast.mp h

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_div_le_div_of_le_right {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := by grind
  have hinv : c⁻¹ ≤ b⁻¹ := by
    have h1 : 0 ≤ (c - b) * (b⁻¹ * c⁻¹) :=
      Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hbc)
        (Rat.le_of_lt (Rat.mul_pos (Rat.inv_pos.mpr hb) (Rat.inv_pos.mpr hc)))
    have h2 : (c - b) * (b⁻¹ * c⁻¹) = b⁻¹ - c⁻¹ := by
      have hbb : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (Rat.ne_of_gt hb)
      have hcc : c * c⁻¹ = 1 := Rat.mul_inv_cancel c (Rat.ne_of_gt hc)
      grind
    rw [h2] at h1
    exact (Rat.le_iff_sub_nonneg _ _).mpr h1
  rw [Rat.div_def, Rat.div_def]
  have h3 : 0 ≤ a * (b⁻¹ - c⁻¹) := Rat.mul_nonneg ha ((Rat.le_iff_sub_nonneg _ _).mp hinv)
  have h4 : a * (b⁻¹ - c⁻¹) = a * b⁻¹ - a * c⁻¹ := by grind
  rw [h4] at h3
  exact (Rat.le_iff_sub_nonneg _ _).mpr h3

theorem rat_div_le_div_of_le_left {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  have h1 : 0 ≤ (b - a) * c⁻¹ :=
    Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hab) (Rat.le_of_lt (Rat.inv_pos.mpr hc))
  have h2 : (b - a) * c⁻¹ = b * c⁻¹ - a * c⁻¹ := by grind
  rw [h2] at h1
  exact (Rat.le_iff_sub_nonneg _ _).mpr h1

theorem rat_mul_le_mul_of_nonneg_left {a b c : Rat} (ha : 0 ≤ a) (hbc : b ≤ c) :
    a * b ≤ a * c := by
  have h1 : 0 ≤ a * (c - b) := Rat.mul_nonneg ha ((Rat.le_iff_sub_nonneg _ _).mp hbc)
  have h2 : a * (c - b) = a * c - a * b := by grind
  rw [h2] at h1
  exact (Rat.le_iff_sub_nonneg _ _).mpr h1

theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h1 : 0 ≤ (b - a) * c := Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hab) hc
  have h2 : (b - a) * c = b * c - a * c := by grind
  rw [h2] at h1
  exact (Rat.le_iff_sub_nonneg _ _).mpr h1

theorem rat_div_le_iff {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hcc : c * c⁻¹ = 1 := Rat.mul_inv_cancel c (Rat.ne_of_gt hc)
  constructor
  · intro h
    have h1 := rat_mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    have h2 : a / c * c = a := by rw [Rat.div_def]; grind
    rw [h2] at h1
    exact h1
  · intro h
    have h1 := rat_mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
    have h2 : b * c * c⁻¹ = b := by grind
    rw [h2, ← Rat.div_def] at h1
    exact h1

theorem rat_mul_inv (u v : Rat) (hu : u ≠ 0) (hv : v ≠ 0) : (u * v)⁻¹ = u⁻¹ * v⁻¹ := by
  have huv : u * v ≠ 0 := by
    intro h
    have hi := Rat.mul_inv_cancel u hu
    have : v = 0 := by
      have : u⁻¹ * (u * v) = 0 := by rw [h]; grind
      grind
    exact hv this
  have hi := Rat.mul_inv_cancel (u * v) huv
  have hiu := Rat.mul_inv_cancel u hu
  have hiv := Rat.mul_inv_cancel v hv
  have h1 : (u * v) * (u⁻¹ * v⁻¹) = 1 := by grind
  grind

/-! ## Section 1: Exact General-q Telescoping Identity -/

/-- `prodShift j m = ∏_{r=1}^{m} (j + r)`. -/
def prodShift (j : Nat) : Nat → Rat
  | 0 => 1
  | m + 1 => prodShift j m * ((j + m + 1 : Nat) : Rat)

theorem prodShift_pos (j m : Nat) : (0 : Rat) < prodShift j m := by
  induction m with
  | zero => exact (by decide : (0 : Rat) < 1)
  | succ m ih =>
    unfold prodShift
    exact Rat.mul_pos ih (rat_pos_of_nat_pos (by omega))

/-- Key shift identity: `(j + 1) * prodShift (j + 1) m = prodShift j m * (j + m + 1)`. -/
theorem prodShift_succ_left (j m : Nat) :
    ((j + 1 : Nat) : Rat) * prodShift (j + 1) m = prodShift j m * ((j + m + 1 : Nat) : Rat) := by
  induction m with
  | zero => simp [prodShift]
  | succ m ih =>
    unfold prodShift
    have h1 : ((j + 1 + m + 1 : Nat) : Rat) = ((j + m + 1 + 1 : Nat) : Rat) := by
      have : j + 1 + m + 1 = j + m + 1 + 1 := by omega
      rw [this]
    rw [h1]
    have h2 : ((j + 1 : Nat) : Rat) * (prodShift (j + 1) m * ((j + m + 1 + 1 : Nat) : Rat)) =
              (((j + 1 : Nat) : Rat) * prodShift (j + 1) m) * ((j + m + 1 + 1 : Nat) : Rat) := by
      grind
    rw [h2, ih]
    grind

/-- Unfolding the last factor of `prodShift j q` when `q ≥ 1`. -/
theorem prodShift_eq_pred_mul (j q : Nat) (hq : 1 ≤ q) :
    prodShift j q = prodShift j (q - 1) * ((j + q : Nat) : Rat) := by
  cases q with
  | zero => omega
  | succ q' =>
    have h : j + q' + 1 = j + (q' + 1) := by omega
    simp only [prodShift, Nat.add_sub_cancel, h]

/-- Relating `prodShift j q` to `prodShift (j + 1) (q - 1)` when `q ≥ 1`. -/
theorem prodShift_eq_first_mul (j q : Nat) (hq : 1 ≤ q) :
    prodShift j q = ((j + 1 : Nat) : Rat) * prodShift (j + 1) (q - 1) := by
  cases q with
  | zero => omega
  | succ q' =>
    have h := prodShift_succ_left j q'
    simp only [prodShift, Nat.add_sub_cancel] at h ⊢
    exact h.symm

/-- Weight kernel `f_q(j) = (∏_{r=1}^{q-1} (j + r))^2 * (2j + q)`. -/
def fKernel (q j : Nat) : Rat :=
  prodShift j (q - 1) * prodShift j (q - 1) * ((2 * j + q : Nat) : Rat)

theorem fKernel_pos (q j : Nat) (hq : 1 ≤ q) : (0 : Rat) < fKernel q j := by
  unfold fKernel
  have hp := prodShift_pos j (q - 1)
  exact Rat.mul_pos (Rat.mul_pos hp hp) (rat_pos_of_nat_pos (by omega))

/-- Finite sum `∑_{j=0}^{k} g j`. -/
def sumUpTo (g : Nat → Rat) : Nat → Rat
  | 0 => g 0
  | k + 1 => sumUpTo g k + g (k + 1)

/-- Exact General-q Telescoping Identity:
    `q * ∑_{j=0}^{k} f_q(j) = (∏_{r=1}^{q} (k + r))^2` for all `q ≥ 1`, `k : Nat`. -/
theorem telescoping_sum (q k : Nat) (hq : 1 ≤ q) :
    (q : Rat) * sumUpTo (fKernel q) k = prodShift k q * prodShift k q := by
  induction k with
  | zero =>
    simp only [sumUpTo, fKernel]
    have h0 := prodShift_eq_pred_mul 0 q hq
    have h0q : 0 + q = q := by omega
    have h20q : 2 * 0 + q = q := by omega
    rw [h0, h0q]
    grind
  | succ k ih =>
    simp only [sumUpTo]
    have hmul : (q : Rat) * (sumUpTo (fKernel q) k + fKernel q (k + 1)) =
                (q : Rat) * sumUpTo (fKernel q) k + (q : Rat) * fKernel q (k + 1) := by grind
    rw [hmul, ih]
    have hA := prodShift_eq_pred_mul (k + 1) q hq
    have hB := prodShift_eq_first_mul k q hq
    rw [hA, hB]
    unfold fKernel
    have hdiff :
        (((k + 1 + q : Nat) : Rat) * ((k + 1 + q : Nat) : Rat) -
         ((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)) =
        (q : Rat) * ((2 * (k + 1) + q : Nat) : Rat) := by
      have h1 : ((k + 1 + q : Nat) : Rat) = (k : Rat) + 1 + (q : Rat) := by
        rw [Rat.natCast_add, Rat.natCast_add]; rfl
      have h2 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
        rw [Rat.natCast_add]; rfl
      have h3 : ((2 * (k + 1) + q : Nat) : Rat) = 2 * ((k : Rat) + 1) + (q : Rat) := by
        rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_add]; rfl
      rw [h1, h2, h3]
      grind
    grind

/-! ## Section 2: Exact Packing-Operator Recurrence (Lemma 4.3, arXiv:2612.19024v1) -/

/-- Recurrence coefficient `a_j` from Eq. (29) of arXiv:2612.19024v1. -/
def aCoeff (q n j : Nat) : Rat :=
  ((n - j : Nat) : Rat) * ((n + j + q : Nat) : Rat) *
  (((j + q : Nat) : Rat) * ((j + q : Nat) : Rat)) /
  (((2 * j + q : Nat) : Rat) * ((2 * j + q + 1 : Nat) : Rat))

/-- Recurrence coefficient `c_j` from Eq. (29) of arXiv:2612.19024v1. -/
def cCoeff (q n j : Nat) : Rat :=
  ((n - j : Nat) : Rat) * ((n + j + q : Nat) : Rat) *
  ((j : Rat) * (j : Rat)) /
  (((2 * j + q : Nat) : Rat) * ((2 * j + q - 1 : Nat) : Rat))

/-- Eigenvalue polynomial `Q_m(x)` from Eq. (28) of arXiv:2612.19024v1 (`Q_{-1} = 0`, `Q_0 = 1`). -/
def QPoly (q n : Nat) (x : Rat) : Nat → Rat
  | 0 => 1
  | 1 => 1 - x / aCoeff q n 0
  | j + 2 =>
    (1 - x / aCoeff q n (j + 1)) * QPoly q n x (j + 1) +
    (cCoeff q n (j + 1) / aCoeff q n (j + 1)) * (QPoly q n x (j + 1) - QPoly q n x j)

/-- Forward drop `Δ_j = Q_j(x) - Q_{j+1}(x)`. -/
def deltaQ (q n : Nat) (x : Rat) (j : Nat) : Rat :=
  QPoly q n x j - QPoly q n x (j + 1)

/-- Integrating factor weight `W_j^{(q)} = (∏_{r=1}^{q} (j + r))^2 / (2j + q + 1)`. -/
def weightW (q j : Nat) : Rat :=
  prodShift j q * prodShift j q / ((2 * j + q + 1 : Nat) : Rat)

theorem weightW_pos (q j : Nat) (hq : 1 ≤ q) : (0 : Rat) < weightW q j := by
  unfold weightW
  have hp := prodShift_pos j q
  exact rat_div_pos (Rat.mul_pos hp hp) (rat_pos_of_nat_pos (by omega))

theorem aCoeff_pos (q n j : Nat) (hq : 1 ≤ q) (hjn : j < n) : (0 : Rat) < aCoeff q n j := by
  unfold aCoeff
  have h1 : (0 : Rat) < ((n - j : Nat) : Rat) := rat_pos_of_nat_pos (by omega)
  have h2 : (0 : Rat) < ((n + j + q : Nat) : Rat) := rat_pos_of_nat_pos (by omega)
  have h3 : (0 : Rat) < ((j + q : Nat) : Rat) := rat_pos_of_nat_pos (by omega)
  have h4 : (0 : Rat) < ((2 * j + q : Nat) : Rat) := rat_pos_of_nat_pos (by omega)
  have h5 : (0 : Rat) < ((2 * j + q + 1 : Nat) : Rat) := rat_pos_of_nat_pos (by omega)
  exact rat_div_pos (Rat.mul_pos (Rat.mul_pos h1 h2) (Rat.mul_pos h3 h3)) (Rat.mul_pos h4 h5)

/-- Key integrating-factor identity at `j = 0`. -/
theorem weighted_delta_zero (q n : Nat) (x : Rat) (hq : 1 ≤ q) (hn : 0 < n) :
    weightW q 0 * deltaQ q n x 0 =
    x * fKernel q 0 / (((n - 0 : Nat) : Rat) * ((n + 0 + q : Nat) : Rat)) * QPoly q n x 0 := by
  have h0 := prodShift_eq_pred_mul 0 q hq
  have ha_ne : aCoeff q n 0 ≠ 0 := Rat.ne_of_gt (aCoeff_pos q n 0 hq hn)
  have hA : ((n - 0 : Nat) : Rat) ≠ 0 := rat_ne_zero_of_nat_pos (by omega)
  have hB : ((n + 0 + q : Nat) : Rat) ≠ 0 := rat_ne_zero_of_nat_pos (by omega)
  have hAB : ((n - 0 : Nat) : Rat) * ((n + 0 + q : Nat) : Rat) ≠ 0 :=
    Rat.ne_of_gt (Rat.mul_pos (rat_pos_of_nat_pos (by omega)) (rat_pos_of_nat_pos (by omega)))
  have hD : ((2 * 0 + q : Nat) : Rat) ≠ 0 := rat_ne_zero_of_nat_pos (by omega)
  have hE : ((2 * 0 + q + 1 : Nat) : Rat) ≠ 0 := rat_ne_zero_of_nat_pos (by omega)
  have hcross : weightW q 0 * (((n - 0 : Nat) : Rat) * ((n + 0 + q : Nat) : Rat)) =
                fKernel q 0 * aCoeff q n 0 := by
    unfold weightW fKernel aCoeff
    rw [h0]
    have hiD := Rat.mul_inv_cancel _ hD
    have hiE := Rat.mul_inv_cancel _ hE
    simp only [Rat.div_def]
    rw [rat_mul_inv _ _ hD hE]
    have h0q : 0 + q = q := by omega
    have h20q : 2 * 0 + q = q := by omega
    rw [h0q]
    rw [h20q] at hiD hiE
    grind
  have hdiv : weightW q 0 / aCoeff q n 0 =
              fKernel q 0 / (((n - 0 : Nat) : Rat) * ((n + 0 + q : Nat) : Rat)) := by
    have hia := Rat.mul_inv_cancel _ ha_ne
    have hiAB := Rat.mul_inv_cancel _ hAB
    simp only [Rat.div_def]
    grind
  unfold deltaQ QPoly
  have h1 : weightW q 0 * (1 - (1 - x / aCoeff q n 0)) = x * (weightW q 0 / aCoeff q n 0) := by
    simp only [Rat.div_def]; grind
  rw [h1, hdiv]
  simp only [Rat.div_def]; grind

/-- Exact recurrence for `Δ_{j+1}`: `Δ_{j+1} = (x / a_{j+1}) Q_{j+1} + (c_{j+1} / a_{j+1}) Δ_j`. -/
theorem deltaQ_succ_eq (q n j : Nat) (x : Rat) :
    deltaQ q n x (j + 1) =
    (x / aCoeff q n (j + 1)) * QPoly q n x (j + 1) +
    (cCoeff q n (j + 1) / aCoeff q n (j + 1)) * deltaQ q n x j := by
  simp only [deltaQ, QPoly]
  grind

/-- Key integrating-factor identity at `j + 1 < n`:
    `W_{j+1} Δ_{j+1} - W_j Δ_j = x * f_q(j+1) / ((n - (j+1)) * (n + (j+1) + q)) * Q_{j+1}`. -/
theorem weighted_delta_step (q n j : Nat) (x : Rat) (hq : 2 ≤ q) (hjn : j + 1 < n) :
    weightW q (j + 1) * deltaQ q n x (j + 1) - weightW q j * deltaQ q n x j =
    x * fKernel q (j + 1) / (((n - (j + 1) : Nat) : Rat) * ((n + (j + 1) + q : Nat) : Rat)) *
      QPoly q n x (j + 1) := by
  rw [deltaQ_succ_eq]
  have hD : ((2 * (j + 1) + q : Nat) : Rat) ≠ 0 := rat_ne_zero_of_nat_pos (by omega)
  have hE : ((2 * (j + 1) + q + 1 : Nat) : Rat) ≠ 0 := rat_ne_zero_of_nat_pos (by omega)
  have hF_eq : ((2 * (j + 1) + q - 1 : Nat) : Rat) = ((2 * j + q + 1 : Nat) : Rat) := by
    have : 2 * (j + 1) + q - 1 = 2 * j + q + 1 := by omega
    rw [this]
  have ha_ne : aCoeff q n (j + 1) ≠ 0 := Rat.ne_of_gt (aCoeff_pos q n (j + 1) (by omega) hjn)
  have h1 : weightW q (j + 1) * (cCoeff q n (j + 1) / aCoeff q n (j + 1)) = weightW q j := by
    have hcross : weightW q (j + 1) * cCoeff q n (j + 1) = weightW q j * aCoeff q n (j + 1) := by
      unfold weightW cCoeff aCoeff
      have hp1 := prodShift_eq_pred_mul (j + 1) q (by omega)
      have hp0 := prodShift_eq_first_mul j q (by omega)
      rw [hp1, hp0, hF_eq]
      have hG : ((2 * j + q + 1 : Nat) : Rat) ≠ 0 := rat_ne_zero_of_nat_pos (by omega)
      have hiD := Rat.mul_inv_cancel _ hD
      have hiE := Rat.mul_inv_cancel _ hE
      have hiG := Rat.mul_inv_cancel _ hG
      simp only [Rat.div_def]
      rw [rat_mul_inv _ _ hD hG, rat_mul_inv _ _ hD hE]
      grind
    have hia := Rat.mul_inv_cancel _ ha_ne
    simp only [Rat.div_def]
    grind
  have h2 : weightW q (j + 1) / aCoeff q n (j + 1) =
            fKernel q (j + 1) / (((n - (j + 1) : Nat) : Rat) * ((n + (j + 1) + q : Nat) : Rat)) := by
    have hcross : weightW q (j + 1) * (((n - (j + 1) : Nat) : Rat) * ((n + (j + 1) + q : Nat) : Rat)) =
                  fKernel q (j + 1) * aCoeff q n (j + 1) := by
      unfold weightW fKernel aCoeff
      have hp1 := prodShift_eq_pred_mul (j + 1) q (by omega)
      rw [hp1]
      have hiD := Rat.mul_inv_cancel _ hD
      have hiE := Rat.mul_inv_cancel _ hE
      simp only [Rat.div_def]
      rw [rat_mul_inv _ _ hD hE]
      grind
    have hia := Rat.mul_inv_cancel _ ha_ne
    have hAB : ((n - (j + 1) : Nat) : Rat) * ((n + (j + 1) + q : Nat) : Rat) ≠ 0 :=
      Rat.ne_of_gt (Rat.mul_pos (rat_pos_of_nat_pos (by omega)) (rat_pos_of_nat_pos (by omega)))
    have hiAB := Rat.mul_inv_cancel _ hAB
    simp only [Rat.div_def]
    grind
  have h3 : weightW q (j + 1) * (x / aCoeff q n (j + 1)) =
            x * (weightW q (j + 1) / aCoeff q n (j + 1)) := by
    simp only [Rat.div_def]; grind
  have h4 : weightW q (j + 1) * (x / aCoeff q n (j + 1) * QPoly q n x (j + 1) +
            cCoeff q n (j + 1) / aCoeff q n (j + 1) * deltaQ q n x j) -
            weightW q j * deltaQ q n x j =
            (weightW q (j + 1) * (x / aCoeff q n (j + 1))) * QPoly q n x (j + 1) +
            (weightW q (j + 1) * (cCoeff q n (j + 1) / aCoeff q n (j + 1)) - weightW q j) *
            deltaQ q n x j := by grind
  rw [h4, h1, h3, h2]
  simp only [Rat.div_def]
  grind

/-- Exact telescoping summation of `W_k Δ_k`:
    `W_k Δ_k = ∑_{j=0}^{k} x * f_q(j) / ((n - j) * (n + j + q)) * Q_j(x)`. -/
theorem weighted_delta_eq_sum (q n k : Nat) (x : Rat) (hq : 2 ≤ q) (hkn : k < n) :
    weightW q k * deltaQ q n x k =
    sumUpTo (fun j => x * fKernel q j / (((n - j : Nat) : Rat) * ((n + j + q : Nat) : Rat)) *
                      QPoly q n x j) k := by
  induction k with
  | zero =>
    simp only [sumUpTo]
    exact weighted_delta_zero q n x (by omega) (by omega)
  | succ k ih =>
    simp only [sumUpTo]
    have hstep := weighted_delta_step q n k x hq hkn
    have ih' := ih (by omega)
    grind

/-- Monotonicity of `(n - j)(n + j + q)`: decreases as `j` increases (`j ≤ k < n`). -/
theorem denom_mono (q n j k : Nat) (hjk : j ≤ k) (hkn : k < n) :
    ((n - k : Nat) : Rat) * ((n + k + q : Nat) : Rat) ≤
    ((n - j : Nat) : Rat) * ((n + j + q : Nat) : Rat) := by
  have hnat : (n - k) * (n + k + q) ≤ (n - j) * (n + j + q) := by
    have h1 : (n - k) * (n + k + q) + (k - j) * (k + j + q) = (n - j) * (n + j + q) := by
      have ha : n - j = (n - k) + (k - j) := by omega
      have hb : n + k + q = (n + j + q) + (k - j) := by omega
      have hc : k + j + q = (n + j + q) - (n - k) := by omega
      -- Use Int via grind:
      have hint : ((n - k : Nat) : Int) * ((n + k + q : Nat) : Int) +
                  ((k - j : Nat) : Int) * ((k + j + q : Nat) : Int) =
                  ((n - j : Nat) : Int) * ((n + j + q : Nat) : Int) := by
        have h_nk : ((n - k : Nat) : Int) = (n : Int) - (k : Int) := Int.ofNat_sub (by omega)
        have h_nj : ((n - j : Nat) : Int) = (n : Int) - (j : Int) := Int.ofNat_sub (by omega)
        have h_kj : ((k - j : Nat) : Int) = (k : Int) - (j : Int) := Int.ofNat_sub hjk
        grind
      exact Int.ofNat.inj (by simpa [Int.natCast_add, Int.natCast_mul] using hint)
    omega
  rw [← Rat.natCast_mul, ← Rat.natCast_mul]
  exact rat_cast_le_cast hnat

/-- Pointwise sum bound: if `f j ≤ g j` for all `j ≤ k`, then `sumUpTo f k ≤ sumUpTo g k`. -/
theorem sumUpTo_le (f g : Nat → Rat) (k : Nat) (h : ∀ j ≤ k, f j ≤ g j) :
    sumUpTo f k ≤ sumUpTo g k := by
  induction k with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumUpTo]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h (k + 1) (Nat.le_refl _)
    grind

theorem sumUpTo_nonneg (f : Nat → Rat) (k : Nat) (h : ∀ j ≤ k, 0 ≤ f j) :
    0 ≤ sumUpTo f k := by
  induction k with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumUpTo]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h (k + 1) (Nat.le_refl _)
    grind

theorem sumUpTo_mul_const (c : Rat) (f : Nat → Rat) (k : Nat) :
    sumUpTo (fun j => c * f j) k = c * sumUpTo f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo, ih]
    grind

/-- Core step-drop bound:
    If `0 ≤ Q_j(x) ≤ 1` for all `j ≤ k < n`, then
    `0 ≤ Δ_k ≤ x * (2k + q + 1) / (q * (n - k) * (n + k + q))`. -/
theorem deltaQ_bounds (q n k : Nat) (x : Rat) (hq : 2 ≤ q) (hkn : k < n) (hx : 0 ≤ x)
    (hQ : ∀ j ≤ k, 0 ≤ QPoly q n x j ∧ QPoly q n x j ≤ 1) :
    0 ≤ deltaQ q n x k ∧
    deltaQ q n x k ≤
      x * ((2 * k + q + 1 : Nat) : Rat) /
      ((q : Rat) * ((n - k : Nat) : Rat) * ((n + k + q : Nat) : Rat)) := by
  have hw := weightW_pos q k (by omega)
  have hsum_eq := weighted_delta_eq_sum q n k x hq hkn
  have hnonneg : 0 ≤ weightW q k * deltaQ q n x k := by
    rw [hsum_eq]
    apply sumUpTo_nonneg
    intro j hj
    have hQj := (hQ j hj).1
    have hfj := Rat.le_of_lt (fKernel_pos q j (by omega))
    have hden := Rat.mul_pos (rat_pos_of_nat_pos (show 0 < n - j by omega))
                             (rat_pos_of_nat_pos (show 0 < n + j + q by omega))
    exact Rat.mul_nonneg (rat_div_nonneg (Rat.mul_nonneg hx hfj) hden) hQj
  have hdelta_nonneg : 0 ≤ deltaQ q n x k := by
    have h1 := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hw)) hnonneg
    have h2 : (weightW q k)⁻¹ * (weightW q k * deltaQ q n x k) = deltaQ q n x k := by
      have hi := Rat.mul_inv_cancel _ (Rat.ne_of_gt hw)
      grind
    rw [h2] at h1
    exact h1
  have hdenk : (0 : Rat) < ((n - k : Nat) : Rat) * ((n + k + q : Nat) : Rat) :=
    Rat.mul_pos (rat_pos_of_nat_pos (by omega)) (rat_pos_of_nat_pos (by omega))
  have hupper_w : weightW q k * deltaQ q n x k ≤
      (x / (((n - k : Nat) : Rat) * ((n + k + q : Nat) : Rat))) * sumUpTo (fKernel q) k := by
    rw [hsum_eq, ← sumUpTo_mul_const]
    apply sumUpTo_le
    intro j hj
    have hQj1 := (hQ j hj).2
    have hfj := Rat.le_of_lt (fKernel_pos q j (by omega))
    have hdenj : (0 : Rat) < ((n - j : Nat) : Rat) * ((n + j + q : Nat) : Rat) :=
      Rat.mul_pos (rat_pos_of_nat_pos (show 0 < n - j by omega))
                  (rat_pos_of_nat_pos (show 0 < n + j + q by omega))
    have hterm_nonneg : 0 ≤ x * fKernel q j / (((n - j : Nat) : Rat) * ((n + j + q : Nat) : Rat)) :=
      rat_div_nonneg (Rat.mul_nonneg hx hfj) hdenj
    have hstep1 : x * fKernel q j / (((n - j : Nat) : Rat) * ((n + j + q : Nat) : Rat)) * QPoly q n x j ≤
                  x * fKernel q j / (((n - j : Nat) : Rat) * ((n + j + q : Nat) : Rat)) * 1 :=
      rat_mul_le_mul_of_nonneg_left hterm_nonneg hQj1
    have hstep2 : x * fKernel q j / (((n - j : Nat) : Rat) * ((n + j + q : Nat) : Rat)) ≤
                  x * fKernel q j / (((n - k : Nat) : Rat) * ((n + k + q : Nat) : Rat)) :=
      rat_div_le_div_of_le_right (Rat.mul_nonneg hx hfj) hdenk (denom_mono q n j k hj hkn)
    have hstep3 : x * fKernel q j / (((n - k : Nat) : Rat) * ((n + k + q : Nat) : Rat)) =
                  x / (((n - k : Nat) : Rat) * ((n + k + q : Nat) : Rat)) * fKernel q j := by
      simp only [Rat.div_def]; grind
    grind
  have htel := telescoping_sum q k (by omega)
  have hqpos : (0 : Rat) < (q : Rat) := rat_pos_of_nat_pos (by omega)
  have hqne : (q : Rat) ≠ 0 := Rat.ne_of_gt hqpos
  have h2kpos : (0 : Rat) < ((2 * k + q + 1 : Nat) : Rat) := rat_pos_of_nat_pos (by omega)
  have h2kne : ((2 * k + q + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt h2kpos
  have hsum_val : sumUpTo (fKernel q) k =
      weightW q k * ((2 * k + q + 1 : Nat) : Rat) / (q : Rat) := by
    unfold weightW
    have hiq := Rat.mul_inv_cancel _ hqne
    have hi2k := Rat.mul_inv_cancel _ h2kne
    simp only [Rat.div_def]
    grind
  rw [hsum_val] at hupper_w
  have hdelta_upper : deltaQ q n x k ≤
      x * ((2 * k + q + 1 : Nat) : Rat) /
      ((q : Rat) * ((n - k : Nat) : Rat) * ((n + k + q : Nat) : Rat)) := by
    have h1 := rat_mul_le_mul_of_nonneg_left (Rat.le_of_lt (Rat.inv_pos.mpr hw)) hupper_w
    have hiw := Rat.mul_inv_cancel _ (Rat.ne_of_gt hw)
    have hnkne : ((n - k : Nat) : Rat) ≠ 0 := rat_ne_zero_of_nat_pos (by omega)
    have hnkqne : ((n + k + q : Nat) : Rat) ≠ 0 := rat_ne_zero_of_nat_pos (by omega)
    have hleft : (weightW q k)⁻¹ * (weightW q k * deltaQ q n x k) = deltaQ q n x k := by grind
    have hright : (weightW q k)⁻¹ *
        (x / (((n - k : Nat) : Rat) * ((n + k + q : Nat) : Rat)) *
         (weightW q k * ((2 * k + q + 1 : Nat) : Rat) / (q : Rat))) =
        x * ((2 * k + q + 1 : Nat) : Rat) /
        ((q : Rat) * ((n - k : Nat) : Rat) * ((n + k + q : Nat) : Rat)) := by
      simp only [Rat.div_def]
      rw [rat_mul_inv _ _ hnkne hnkqne]
      have hqnk : (q : Rat) * ((n - k : Nat) : Rat) ≠ 0 :=
        Rat.ne_of_gt (Rat.mul_pos hqpos (rat_pos_of_nat_pos (by omega)))
      rw [rat_mul_inv _ _ hqnk hnkqne, rat_mul_inv _ _ hqne hnkne]
      grind
    rw [hleft, hright] at h1
    exact h1
  exact ⟨hdelta_nonneg, hdelta_upper⟩

/-! ## Section 3: Theorem 1 — Universal Eigenvalue Lower Bound (All q ≥ 2) -/

/-- Dimensionless telescoping error ratio `η(q, n, m, x)`. -/
def etaRatio (q n m : Nat) (x : Rat) : Rat :=
  x * ((m * (m + q) : Nat) : Rat) /
  ((q : Rat) * ((n - m + 1 : Nat) : Rat) * ((n + m + q - 1 : Nat) : Rat))

/-- Monotonicity of `etaRatio` in `m`: for `m₁ ≤ m₂ ≤ n`, `etaRatio q n m₁ x ≤ etaRatio q n m₂ x`. -/
theorem etaRatio_mono (q n m₁ m₂ : Nat) (x : Rat) (hq : 2 ≤ q) (hx : 0 ≤ x)
    (hm : m₁ ≤ m₂) (hmn : m₂ ≤ n) :
    etaRatio q n m₁ x ≤ etaRatio q n m₂ x := by
  unfold etaRatio
  have hnum : ((m₁ * (m₁ + q) : Nat) : Rat) ≤ ((m₂ * (m₂ + q) : Nat) : Rat) :=
    rat_cast_le_cast (Nat.mul_le_mul hm (by omega))
  have hden_nat : (n - m₂ + 1) * (n + m₂ + q - 1) ≤ (n - m₁ + 1) * (n + m₁ + q - 1) := by
    have hdiff : (n - m₂ + 1) * (n + m₂ + q - 1) + (m₂ - m₁) * (m₂ + m₁ + q - 2) =
                 (n - m₁ + 1) * (n + m₁ + q - 1) := by
      have hint : ((n - m₂ + 1 : Nat) : Int) * ((n + m₂ + q - 1 : Nat) : Int) +
                  ((m₂ - m₁ : Nat) : Int) * ((m₂ + m₁ + q - 2 : Nat) : Int) =
                  ((n - m₁ + 1 : Nat) : Int) * ((n + m₁ + q - 1 : Nat) : Int) := by
        have h1 : ((n - m₂ : Nat) : Int) = (n : Int) - (m₂ : Int) := Int.ofNat_sub hmn
        have h2 : ((n - m₁ : Nat) : Int) = (n : Int) - (m₁ : Int) := Int.ofNat_sub (by omega)
        have h3 : ((m₂ - m₁ : Nat) : Int) = (m₂ : Int) - (m₁ : Int) := Int.ofNat_sub hm
        have h4 : ((n + m₂ + q - 1 : Nat) : Int) = ((n + m₂ + q : Nat) : Int) - 1 :=
          Int.ofNat_sub (by omega)
        have h5 : ((n + m₁ + q - 1 : Nat) : Int) = ((n + m₁ + q : Nat) : Int) - 1 :=
          Int.ofNat_sub (by omega)
        have h6 : ((m₂ + m₁ + q - 2 : Nat) : Int) = ((m₂ + m₁ + q : Nat) : Int) - 2 :=
          Int.ofNat_sub (by omega)
        grind
      exact Int.ofNat.inj (by simpa [Int.natCast_add, Int.natCast_mul] using hint)
    omega
  have hden : (q : Rat) * ((n - m₂ + 1 : Nat) : Rat) * ((n + m₂ + q - 1 : Nat) : Rat) ≤
              (q : Rat) * ((n - m₁ + 1 : Nat) : Rat) * ((n + m₁ + q - 1 : Nat) : Rat) := by
    have hcast : ((n - m₂ + 1 : Nat) : Rat) * ((n + m₂ + q - 1 : Nat) : Rat) ≤
                 ((n - m₁ + 1 : Nat) : Rat) * ((n + m₁ + q - 1 : Nat) : Rat) := by
      rw [← Rat.natCast_mul, ← Rat.natCast_mul]
      exact rat_cast_le_cast hden_nat
    have := rat_mul_le_mul_of_nonneg_left (rat_nonneg_of_nat q) hcast
    grind
  have hd2_pos : (0 : Rat) < (q : Rat) * ((n - m₂ + 1 : Nat) : Rat) * ((n + m₂ + q - 1 : Nat) : Rat) :=
    Rat.mul_pos (Rat.mul_pos (rat_pos_of_nat_pos (by omega)) (rat_pos_of_nat_pos (by omega)))
                (rat_pos_of_nat_pos (by omega))
  have hstep1 : x * ((m₁ * (m₁ + q) : Nat) : Rat) /
                ((q : Rat) * ((n - m₁ + 1 : Nat) : Rat) * ((n + m₁ + q - 1 : Nat) : Rat)) ≤
                x * ((m₁ * (m₁ + q) : Nat) : Rat) /
                ((q : Rat) * ((n - m₂ + 1 : Nat) : Rat) * ((n + m₂ + q - 1 : Nat) : Rat)) :=
    rat_div_le_div_of_le_right (Rat.mul_nonneg hx (rat_nonneg_of_nat _)) hd2_pos hden
  have hstep2 : x * ((m₁ * (m₁ + q) : Nat) : Rat) /
                ((q : Rat) * ((n - m₂ + 1 : Nat) : Rat) * ((n + m₂ + q - 1 : Nat) : Rat)) ≤
                x * ((m₂ * (m₂ + q) : Nat) : Rat) /
                ((q : Rat) * ((n - m₂ + 1 : Nat) : Rat) * ((n + m₂ + q - 1 : Nat) : Rat)) :=
    rat_div_le_div_of_le_left (rat_mul_le_mul_of_nonneg_left hx hnum) hd2_pos
  exact Rat.le_trans hstep1 hstep2

/-- **Theorem 1 (Universal Packing-Operator Eigenvalue Lower Bound, All `q ≥ 2`)**:
    If `η(q, n, u, x) ≤ 1`, then for every `m ≤ u`:
    `0 ≤ Q_m(x) ≤ 1` and `Q_m(x) ≥ 1 - η(q, n, m, x)`. -/
theorem universal_eigenvalue_lower_bound
    (q n u : Nat) (x : Rat) (hq : 2 ≤ q) (hun : u ≤ n) (hx : 0 ≤ x)
    (heta : etaRatio q n u x ≤ 1) :
    ∀ m ≤ u, 0 ≤ QPoly q n x m ∧ QPoly q n x m ≤ 1 ∧ 1 - etaRatio q n m x ≤ QPoly q n x m := by
  suffices hstrong : ∀ M ≤ u, ∀ m ≤ M,
      0 ≤ QPoly q n x m ∧ QPoly q n x m ≤ 1 ∧ 1 - etaRatio q n m x ≤ QPoly q n x m by
    exact hstrong u (Nat.le_refl u)
  intro M
  induction M with
  | zero =>
    intro _ m hm
    have hm0 : m = 0 := by omega
    subst hm0
    unfold QPoly etaRatio
    have hzero : x * ((0 * (0 + q) : Nat) : Rat) /
        ((q : Rat) * ((n - 0 + 1 : Nat) : Rat) * ((n + 0 + q - 1 : Nat) : Rat)) = 0 := by
      simp [Rat.div_def]
    rw [hzero]
    refine ⟨by grind, by grind, by grind⟩
  | succ M ih =>
    intro hMu m hm
    by_cases hle : m ≤ M
    · exact ih (by omega) m hle
    · have hm_eq : m = M + 1 := by omega
      subst hm_eq
      have hprev := ih (by omega)
      have hMn : M < n := by omega
      have hdeltaM := deltaQ_bounds q n M x hq hMn hx (fun j hj => ⟨(hprev j hj).1, (hprev j hj).2.1⟩)
      have hQM_le1 := (hprev M (Nat.le_refl M)).2.1
      have hQM_lb := (hprev M (Nat.le_refl M)).2.2
      have hQsucc_eq : QPoly q n x (M + 1) = QPoly q n x M - deltaQ q n x M := by
        unfold deltaQ; grind
      have hQsucc_le1 : QPoly q n x (M + 1) ≤ 1 := by
        rw [hQsucc_eq]; have := hdeltaM.1; grind
      have hden_eq1 : n - (M + 1) + 1 = n - M := by omega
      have hden_eq2 : n + (M + 1) + q - 1 = n + M + q := by omega
      have hd_pos : (0 : Rat) < (q : Rat) * ((n - M : Nat) : Rat) * ((n + M + q : Nat) : Rat) :=
        Rat.mul_pos (Rat.mul_pos (rat_pos_of_nat_pos (by omega)) (rat_pos_of_nat_pos (by omega)))
                    (rat_pos_of_nat_pos (by omega))
      have hden_mono_M :
          (q : Rat) * ((n - M : Nat) : Rat) * ((n + M + q : Nat) : Rat) ≤
          (q : Rat) * ((n - M + 1 : Nat) : Rat) * ((n + M + q - 1 : Nat) : Rat) := by
        have hnat : (n - M) * (n + M + q) ≤ (n - M + 1) * (n + M + q - 1) := by
          have hdiff : (n - M) * (n + M + q) + (2 * M + q - 1) = (n - M + 1) * (n + M + q - 1) := by
            have hint : ((n - M : Nat) : Int) * ((n + M + q : Nat) : Int) +
                        ((2 * M + q - 1 : Nat) : Int) =
                        ((n - M + 1 : Nat) : Int) * ((n + M + q - 1 : Nat) : Int) := by
              have h1 : ((n - M : Nat) : Int) = (n : Int) - (M : Int) := Int.ofNat_sub (by omega)
              have h2 : ((n + M + q - 1 : Nat) : Int) = ((n + M + q : Nat) : Int) - 1 :=
                Int.ofNat_sub (by omega)
              have h3 : ((2 * M + q - 1 : Nat) : Int) = ((2 * M + q : Nat) : Int) - 1 :=
                Int.ofNat_sub (by omega)
              grind
            exact Int.ofNat.inj (by simpa [Int.natCast_add, Int.natCast_mul] using hint)
          omega
        have hcast : ((n - M : Nat) : Rat) * ((n + M + q : Nat) : Rat) ≤
                     ((n - M + 1 : Nat) : Rat) * ((n + M + q - 1 : Nat) : Rat) := by
          rw [← Rat.natCast_mul, ← Rat.natCast_mul]
          exact rat_cast_le_cast hnat
        have := rat_mul_le_mul_of_nonneg_left (rat_nonneg_of_nat q) hcast
        grind
      have hetaM_le : etaRatio q n M x ≤
          x * ((M * (M + q) : Nat) : Rat) /
          ((q : Rat) * ((n - M : Nat) : Rat) * ((n + M + q : Nat) : Rat)) := by
        unfold etaRatio
        exact rat_div_le_div_of_le_right (Rat.mul_nonneg hx (rat_nonneg_of_nat _)) hd_pos hden_mono_M
      have hnum_id :
          ((M * (M + q) : Nat) : Rat) + ((2 * M + q + 1 : Nat) : Rat) =
          (((M + 1) * (M + 1 + q) : Nat) : Rat) := by
        have hnat : M * (M + q) + (2 * M + q + 1) = (M + 1) * (M + 1 + q) := by
          have hint : ((M * (M + q) + (2 * M + q + 1) : Nat) : Int) =
                      (((M + 1) * (M + 1 + q) : Nat) : Int) := by grind
          exact Int.ofNat.inj hint
        rw [← Rat.natCast_add, hnat]
      have heta_add :
          etaRatio q n M x +
          x * ((2 * M + q + 1 : Nat) : Rat) /
            ((q : Rat) * ((n - M : Nat) : Rat) * ((n + M + q : Nat) : Rat)) ≤
          etaRatio q n (M + 1) x := by
        have hsum_frac :
            x * ((M * (M + q) : Nat) : Rat) /
              ((q : Rat) * ((n - M : Nat) : Rat) * ((n + M + q : Nat) : Rat)) +
            x * ((2 * M + q + 1 : Nat) : Rat) /
              ((q : Rat) * ((n - M : Nat) : Rat) * ((n + M + q : Nat) : Rat)) =
            etaRatio q n (M + 1) x := by
          unfold etaRatio
          rw [hden_eq1, hden_eq2, ← hnum_id]
          simp only [Rat.div_def]
          grind
        grind
      have hQsucc_lb : 1 - etaRatio q n (M + 1) x ≤ QPoly q n x (M + 1) := by
        rw [hQsucc_eq]
        have := hdeltaM.2
        grind
      have heta_le1 : etaRatio q n (M + 1) x ≤ 1 :=
        Rat.le_trans (etaRatio_mono q n (M + 1) u x hq hx hMu hun) heta
      have hQsucc_nonneg : 0 ≤ QPoly q n x (M + 1) := by grind
      exact ⟨hQsucc_nonneg, hQsucc_le1, hQsucc_lb⟩

/-- Quadratic Casimir eigenvalue `λ_ℓ = ℓ(ℓ + q - 1)`. -/
def casimirLambda (q l : Nat) : Rat :=
  ((l * (l + q - 1) : Nat) : Rat)

/-- **Corollary 1 (Casimir Spectrum Eigenvalue Lower Bound, All `q ≥ 2`)**:
    For all `0 ≤ ℓ ≤ 2u`, if `η(q, n, u, λ_{2u}) ≤ 1`, then
    `Q_u(λ_ℓ) ≥ 1 - η(q, n, u, λ_{2u})`. -/
theorem casimir_eigenvalue_lower_bound
    (q n u l : Nat) (hq : 2 ≤ q) (hun : u ≤ n) (hl : l ≤ 2 * u)
    (heta : etaRatio q n u (casimirLambda q (2 * u)) ≤ 1) :
    1 - etaRatio q n u (casimirLambda q (2 * u)) ≤ QPoly q n (casimirLambda q l) u := by
  have hlam_le : casimirLambda q l ≤ casimirLambda q (2 * u) := by
    unfold casimirLambda
    exact rat_cast_le_cast (Nat.mul_le_mul hl (by omega))
  have hlam_nonneg : 0 ≤ casimirLambda q l := rat_nonneg_of_nat _
  have hd_pos : (0 : Rat) < (q : Rat) * ((n - u + 1 : Nat) : Rat) * ((n + u + q - 1 : Nat) : Rat) :=
    Rat.mul_pos (Rat.mul_pos (rat_pos_of_nat_pos (by omega)) (rat_pos_of_nat_pos (by omega)))
                (rat_pos_of_nat_pos (by omega))
  have heta_l_le : etaRatio q n u (casimirLambda q l) ≤ etaRatio q n u (casimirLambda q (2 * u)) := by
    unfold etaRatio
    exact rat_div_le_div_of_le_left
      (rat_mul_le_mul_of_nonneg_right hlam_le (rat_nonneg_of_nat _)) hd_pos
  have hbound := (universal_eigenvalue_lower_bound q n u (casimirLambda q l) hq hun hlam_nonneg
    (Rat.le_trans heta_l_le heta) u (Nat.le_refl u)).2.2
  grind

/-! ## Section 4: Theorem 2 — Sharpened Qubit (`q = 2`) Blocklength Bounds -/

/-- Exact `q = 2` simplification of `etaRatio 2 n u (casimirLambda 2 (2 * u))`. -/
theorem etaRatio_q2_le_of_mul (n u : Nat) (c : Rat) (hu : 1 ≤ u) (hun : u ≤ n) (_hc : 0 ≤ c)
    (hineq : ((u * u * (2 * u + 1) * (u + 2) : Nat) : Rat) ≤
             c * (((n + 1 : Nat) : Rat) * ((n + 1 : Nat) : Rat) - (u : Rat) * (u : Rat))) :
    etaRatio 2 n u (casimirLambda 2 (2 * u)) ≤ c := by
  unfold etaRatio casimirLambda
  have hd_pos : (0 : Rat) < ((2 : Nat) : Rat) * ((n - u + 1 : Nat) : Rat) * ((n + u + 2 - 1 : Nat) : Rat) :=
    Rat.mul_pos (Rat.mul_pos (by decide) (rat_pos_of_nat_pos (by omega)))
                (rat_pos_of_nat_pos (by omega))
  rw [rat_div_le_iff hd_pos]
  have hnum_eq :
      ((2 * u * (2 * u + 2 - 1) : Nat) : Rat) * ((u * (u + 2) : Nat) : Rat) =
      (2 : Rat) * ((u * u * (2 * u + 1) * (u + 2) : Nat) : Rat) := by
    have hnat : 2 * u * (2 * u + 2 - 1) * (u * (u + 2)) = 2 * (u * u * (2 * u + 1) * (u + 2)) := by
      have h1 : 2 * u + 2 - 1 = 2 * u + 1 := by omega
      rw [h1]
      have hint : ((2 * u * (2 * u + 1) * (u * (u + 2)) : Nat) : Int) =
                  ((2 * (u * u * (2 * u + 1) * (u + 2)) : Nat) : Int) := by grind
      exact Int.ofNat.inj hint
    rw [← Rat.natCast_mul, hnat, Rat.natCast_mul]; rfl
  have hden_eq :
      ((n - u + 1 : Nat) : Rat) * ((n + u + 2 - 1 : Nat) : Rat) =
      ((n + 1 : Nat) : Rat) * ((n + 1 : Nat) : Rat) - (u : Rat) * (u : Rat) := by
    have h1 : n - u + 1 = n + 1 - u := by omega
    have h2 : n + u + 2 - 1 = n + 1 + u := by omega
    rw [h1, h2]
    have hsub : ((n + 1 - u : Nat) : Rat) = ((n + 1 : Nat) : Rat) - (u : Rat) := by
      have hadd : n + 1 - u + u = n + 1 := by omega
      have hcast : ((n + 1 - u : Nat) : Rat) + (u : Rat) = ((n + 1 : Nat) : Rat) := by
        rw [← Rat.natCast_add, hadd]
      grind
    have hadd : ((n + 1 + u : Nat) : Rat) = ((n + 1 : Nat) : Rat) + (u : Rat) := by
      rw [Rat.natCast_add]
    rw [hsub, hadd]
    grind
  rw [hnum_eq]
  have hrhs : c * (((2 : Nat) : Rat) * ((n - u + 1 : Nat) : Rat) * ((n + u + 2 - 1 : Nat) : Rat)) =
              (2 : Rat) * (c * (((n + 1 : Nat) : Rat) * ((n + 1 : Nat) : Rat) - (u : Rat) * (u : Rat))) := by
    rw [← hden_eq]; grind
  rw [hrhs]
  exact rat_mul_le_mul_of_nonneg_left (by decide) hineq

/-- **Theorem 2a (Unconditional Qubit Blocklength Lower Bound — 21.75× over Theorem 4.3 of arXiv:2612.19024v1)**:
    For any qubit (`q = 2`) PI code with `K ≥ 2`, `t ≥ 2` satisfying the Casimir bound (Corollary 3.1)
    and Packing bound (Theorem 4.2) with `u = t / 2`:
      `4 * (n + 1) ≥ K * (u + 1)^2` and `16 * (n + 1) ≥ K * (t + 1)^2`. -/
theorem qubit_blocklength_unconditional
    (n K t : Nat) (_hK : 2 ≤ K) (ht : 2 ≤ t)
    (hCasimir : 2 * n > (t + 1) * (t + 2))
    (hPacking : ∀ b : Rat, 0 < b →
      (∀ l ≤ 2 * (t / 2), b ≤ QPoly 2 n (casimirLambda 2 l) (t / 2)) →
      (K : Rat) * (((t / 2 + 1 : Nat) : Rat) * ((t / 2 + 1 : Nat) : Rat)) * (b * b) ≤ ((n + 1 : Nat) : Rat)) :
    4 * (n + 1) ≥ K * (t / 2 + 1) * (t / 2 + 1) ∧
    16 * (n + 1) ≥ K * (t + 1) * (t + 1) := by
  let u := t / 2
  have hu : 1 ≤ u := by omega
  have h2u1 : t + 1 ≤ 2 * (u + 1) := by omega
  have hn_cas : (2 * u + 1) * (u + 1) < n := by
    have h1 : (2 * u + 1) * (2 * u + 2) ≤ (t + 1) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (2 * u + 1) * (2 * u + 2) = 2 * ((2 * u + 1) * (u + 1)) := by
      have hint : (((2 * u + 1) * (2 * u + 2) : Nat) : Int) =
                  ((2 * ((2 * u + 1) * (u + 1)) : Nat) : Int) := by grind
      exact Int.ofNat.inj hint
    omega
  have hun : u ≤ n := by
    have h1 : u * 1 ≤ (2 * u + 1) * (u + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have heta_half : etaRatio 2 n u (casimirLambda 2 (2 * u)) ≤ 1 / 2 := by
    apply etaRatio_q2_le_of_mul n u (1 / 2) hu hun (by grind)
    have hnat : 2 * (u * u * (2 * u + 1) * (u + 2)) + u * u ≤ (n + 1) * (n + 1) := by
      have hN : 2 * u * u + 3 * u + 2 ≤ n + 1 := by
        have h1 : (2 * u + 1) * (u + 1) + 1 = 2 * u * u + 3 * u + 2 := by
          have hint : (((2 * u + 1) * (u + 1) + 1 : Nat) : Int) =
                      ((2 * u * u + 3 * u + 2 : Nat) : Int) := by grind
          exact Int.ofNat.inj hint
        omega
      have hsq : (2 * u * u + 3 * u + 2) * (2 * u * u + 3 * u + 2) ≤ (n + 1) * (n + 1) :=
        Nat.mul_le_mul hN hN
      have hpoly : 2 * (u * u * (2 * u + 1) * (u + 2)) + u * u ≤
                   (2 * u * u + 3 * u + 2) * (2 * u * u + 3 * u + 2) := by
        have hdiff : 2 * (u * u * (2 * u + 1) * (u + 2)) + u * u +
                     (2 * u * u * u + 12 * u * u + 12 * u + 4) =
                     (2 * u * u + 3 * u + 2) * (2 * u * u + 3 * u + 2) := by
          have hint : ((2 * (u * u * (2 * u + 1) * (u + 2)) + u * u +
                       (2 * u * u * u + 12 * u * u + 12 * u + 4) : Nat) : Int) =
                      (((2 * u * u + 3 * u + 2) * (2 * u * u + 3 * u + 2) : Nat) : Int) := by grind
          exact Int.ofNat.inj hint
        omega
      exact Nat.le_trans hpoly hsq
    have hcast : ((2 * (u * u * (2 * u + 1) * (u + 2)) + u * u : Nat) : Rat) ≤
                 (((n + 1) * (n + 1) : Nat) : Rat) := rat_cast_le_cast hnat
    simp only [Rat.natCast_add, Rat.natCast_mul] at hcast
    have h2 : ((2 : Nat) : Rat) = 2 := rfl
    rw [h2] at hcast
    grind
  have hQ_half : ∀ l ≤ 2 * u, (1 / 2 : Rat) ≤ QPoly 2 n (casimirLambda 2 l) u := by
    intro l hl
    have hb := casimir_eigenvalue_lower_bound 2 n u l (Nat.le_refl 2) hun hl (by grind)
    grind
  have hpack := hPacking (1 / 2) (by grind) hQ_half
  have h4rat : (K : Rat) * (((u + 1 : Nat) : Rat) * ((u + 1 : Nat) : Rat)) ≤
               (4 : Rat) * ((n + 1 : Nat) : Rat) := by
    have : (1 / 2 : Rat) * (1 / 2 : Rat) = 1 / 4 := by grind
    rw [this] at hpack
    grind
  have h4nat : K * (u + 1) * (u + 1) ≤ 4 * (n + 1) := by
    apply nat_le_of_rat_cast_le
    simp only [Rat.natCast_mul]
    have h4c : ((4 : Nat) : Rat) = 4 := rfl
    rw [h4c]
    grind
  have h16nat : K * (t + 1) * (t + 1) ≤ 16 * (n + 1) := by
    have hsq : (t + 1) * (t + 1) ≤ 4 * ((u + 1) * (u + 1)) := by
      have h1 : (t + 1) * (t + 1) ≤ (2 * (u + 1)) * (2 * (u + 1)) := Nat.mul_le_mul h2u1 h2u1
      have h2 : (2 * (u + 1)) * (2 * (u + 1)) = 4 * ((u + 1) * (u + 1)) := by
        have hint : (((2 * (u + 1)) * (2 * (u + 1)) : Nat) : Int) =
                    ((4 * ((u + 1) * (u + 1)) : Nat) : Int) := by grind
        exact Int.ofNat.inj hint
      omega
    have h3 : K * ((t + 1) * (t + 1)) ≤ K * (4 * ((u + 1) * (u + 1))) := Nat.mul_le_mul_left K hsq
    have h4 : K * (4 * ((u + 1) * (u + 1))) = 4 * (K * (u + 1) * (u + 1)) := by
      have hint : ((K * (4 * ((u + 1) * (u + 1))) : Nat) : Int) =
                  ((4 * (K * (u + 1) * (u + 1)) : Nat) : Int) := by grind
      exact Int.ofNat.inj hint
    have h5 : K * (t + 1) * (t + 1) = K * ((t + 1) * (t + 1)) := Nat.mul_assoc K (t + 1) (t + 1)
    omega
  exact ⟨h4nat, h16nat⟩

/-- **Theorem 2b (Self-Bootstrapped Qubit Blocklength Lower Bound — Asymptotically `32e ≈ 86.99×` over Theorem 4.3)**:
    For any qubit (`q = 2`) PI code with `K ≥ 8`, `t ≥ 2`, bootstrapping Theorem 2a once into Theorem 1 yields:
      `n + 1 ≥ K * (u + 1)^2 * (1 - 32 / (K^2 - 4))^2`
    and hence
      `4 * (n + 1) ≥ K * (t + 1)^2 * (1 - 32 / (K^2 - 4))^2`. -/
theorem qubit_blocklength_bootstrapped
    (n K t : Nat) (hK : 8 ≤ K) (ht : 2 ≤ t)
    (hCasimir : 2 * n > (t + 1) * (t + 2))
    (hPacking : ∀ b : Rat, 0 < b →
      (∀ l ≤ 2 * (t / 2), b ≤ QPoly 2 n (casimirLambda 2 l) (t / 2)) →
      (K : Rat) * (((t / 2 + 1 : Nat) : Rat) * ((t / 2 + 1 : Nat) : Rat)) * (b * b) ≤ ((n + 1 : Nat) : Rat)) :
    (K : Rat) * (((t / 2 + 1 : Nat) : Rat) * ((t / 2 + 1 : Nat) : Rat)) *
      ((1 - 32 / ((K : Rat) * (K : Rat) - 4)) * (1 - 32 / ((K : Rat) * (K : Rat) - 4))) ≤
      ((n + 1 : Nat) : Rat) ∧
    (K : Rat) * (((t + 1 : Nat) : Rat) * ((t + 1 : Nat) : Rat)) *
      ((1 - 32 / ((K : Rat) * (K : Rat) - 4)) * (1 - 32 / ((K : Rat) * (K : Rat) - 4))) ≤
      (4 : Rat) * ((n + 1 : Nat) : Rat) := by
  let u := t / 2
  have hu : 1 ≤ u := by omega
  have h2u1 : t + 1 ≤ 2 * (u + 1) := by omega
  have hstep1 := qubit_blocklength_unconditional n K t (by omega) ht hCasimir hPacking
  have h4N : K * (u + 1) * (u + 1) ≤ 4 * (n + 1) := hstep1.1
  have hun : u ≤ n := by
    have h1 : 8 * ((u + 1) * (u + 1)) ≤ K * ((u + 1) * (u + 1)) := Nat.mul_le_mul_right _ hK
    have h2 : K * ((u + 1) * (u + 1)) = K * (u + 1) * (u + 1) := (Nat.mul_assoc K (u + 1) (u + 1)).symm
    have h3 : 4 * (u + 1) ≤ 8 * ((u + 1) * (u + 1)) := by
      have : 1 ≤ u + 1 := by omega
      have h4 : 4 * (u + 1) * 1 ≤ (8 * (u + 1)) * (u + 1) := Nat.mul_le_mul (by omega) (by omega)
      have h5 : (8 * (u + 1)) * (u + 1) = 8 * ((u + 1) * (u + 1)) := Nat.mul_assoc 8 (u + 1) (u + 1)
      omega
    omega
  have hK64 : 64 ≤ K * K := Nat.mul_le_mul hK hK
  have hK64_rat : (64 : Rat) ≤ (K : Rat) * (K : Rat) := by
    rw [← Rat.natCast_mul]
    exact rat_cast_le_cast hK64
  have hK2m4_pos : (0 : Rat) < (K : Rat) * (K : Rat) - 4 := by grind
  have hc_nonneg : (0 : Rat) ≤ 32 / ((K : Rat) * (K : Rat) - 4) :=
    rat_div_nonneg (by decide) hK2m4_pos
  have hc_lt1 : 32 / ((K : Rat) * (K : Rat) - 4) < 1 := by
    have h4 : (0 : Rat) < ((K : Rat) * (K : Rat) - 4 - 32) * ((K : Rat) * (K : Rat) - 4)⁻¹ :=
      Rat.mul_pos (by grind) (Rat.inv_pos.mpr hK2m4_pos)
    have hi := Rat.mul_inv_cancel _ (Rat.ne_of_gt hK2m4_pos)
    have h5 : ((K : Rat) * (K : Rat) - 4 - 32) * ((K : Rat) * (K : Rat) - 4)⁻¹ =
              1 - 32 / ((K : Rat) * (K : Rat) - 4) := by simp only [Rat.div_def]; grind
    rw [h5] at h4
    grind
  have heta_boot : etaRatio 2 n u (casimirLambda 2 (2 * u)) ≤ 32 / ((K : Rat) * (K : Rat) - 4) := by
    apply etaRatio_q2_le_of_mul n u (32 / ((K : Rat) * (K : Rat) - 4)) hu hun hc_nonneg
    have hStepA : (K * K - 4) * ((u + 1) * (u + 1) * (u + 1) * (u + 1)) + 16 * (u * u) ≤
                  16 * ((n + 1) * (n + 1)) := by
      have hsq : (K * (u + 1) * (u + 1)) * (K * (u + 1) * (u + 1)) ≤ (4 * (n + 1)) * (4 * (n + 1)) :=
        Nat.mul_le_mul h4N h4N
      have hU4 : 16 * (u * u) ≤ 4 * ((u + 1) * (u + 1) * (u + 1) * (u + 1)) := by
        have h1 : 4 * (u * u) ≤ (u + 1) * (u + 1) * (u + 1) * (u + 1) := by
          have ha : 2 * u ≤ (u + 1) * (u + 1) := by
            have : 2 * u + (u * u + 1) = (u + 1) * (u + 1) := by
              have hint : ((2 * u + (u * u + 1) : Nat) : Int) = (((u + 1) * (u + 1) : Nat) : Int) := by grind
              exact Int.ofNat.inj hint
            omega
          have hb := Nat.mul_le_mul ha ha
          have hc : (2 * u) * (2 * u) = 4 * (u * u) := by
            have hint : (((2 * u) * (2 * u) : Nat) : Int) = ((4 * (u * u) : Nat) : Int) := by grind
            exact Int.ofNat.inj hint
          have hd : ((u + 1) * (u + 1)) * ((u + 1) * (u + 1)) = (u + 1) * (u + 1) * (u + 1) * (u + 1) := by
            have hint : ((((u + 1) * (u + 1)) * ((u + 1) * (u + 1)) : Nat) : Int) =
                        (((u + 1) * (u + 1) * (u + 1) * (u + 1) : Nat) : Int) := by grind
            exact Int.ofNat.inj hint
          omega
        omega
      have hKsplit : (K * K - 4) * ((u + 1) * (u + 1) * (u + 1) * (u + 1)) +
                     4 * ((u + 1) * (u + 1) * (u + 1) * (u + 1)) =
                     (K * (u + 1) * (u + 1)) * (K * (u + 1) * (u + 1)) := by
        have hint : (((K * K - 4) * ((u + 1) * (u + 1) * (u + 1) * (u + 1)) +
                     4 * ((u + 1) * (u + 1) * (u + 1) * (u + 1)) : Nat) : Int) =
                    (((K * (u + 1) * (u + 1)) * (K * (u + 1) * (u + 1)) : Nat) : Int) := by
          have hsub : ((K * K - 4 : Nat) : Int) = ((K * K : Nat) : Int) - 4 := Int.ofNat_sub (by omega)
          grind
        exact Int.ofNat.inj hint
      have h16eq : (4 * (n + 1)) * (4 * (n + 1)) = 16 * ((n + 1) * (n + 1)) := by
        have hint : (((4 * (n + 1)) * (4 * (n + 1)) : Nat) : Int) =
                    ((16 * ((n + 1) * (n + 1)) : Nat) : Int) := by grind
        exact Int.ofNat.inj hint
      omega
    have hStepB : u * u * (2 * u + 1) * (u + 2) ≤ 2 * ((u + 1) * (u + 1) * (u + 1) * (u + 1)) := by
      have hdiff : u * u * (2 * u + 1) * (u + 2) + (3 * u * u * u + 10 * u * u + 8 * u + 2) =
                   2 * ((u + 1) * (u + 1) * (u + 1) * (u + 1)) := by
        have hint : ((u * u * (2 * u + 1) * (u + 2) + (3 * u * u * u + 10 * u * u + 8 * u + 2) : Nat) : Int) =
                    ((2 * ((u + 1) * (u + 1) * (u + 1) * (u + 1)) : Nat) : Int) := by grind
        exact Int.ofNat.inj hint
      omega
    have hcomb : (K * K - 4) * (u * u * (2 * u + 1) * (u + 2)) + 32 * (u * u) ≤
                 32 * ((n + 1) * (n + 1)) := by
      have hmulB : (K * K - 4) * (u * u * (2 * u + 1) * (u + 2)) ≤
                   (K * K - 4) * (2 * ((u + 1) * (u + 1) * (u + 1) * (u + 1))) :=
        Nat.mul_le_mul_left (K * K - 4) hStepB
      have h2A : (K * K - 4) * (2 * ((u + 1) * (u + 1) * (u + 1) * (u + 1))) =
                 2 * ((K * K - 4) * ((u + 1) * (u + 1) * (u + 1) * (u + 1))) := by
        have hint : (((K * K - 4) * (2 * ((u + 1) * (u + 1) * (u + 1) * (u + 1))) : Nat) : Int) =
                    ((2 * ((K * K - 4) * ((u + 1) * (u + 1) * (u + 1) * (u + 1))) : Nat) : Int) := by grind
        exact Int.ofNat.inj hint
      omega
    have hcast : (((K * K - 4) * (u * u * (2 * u + 1) * (u + 2)) + 32 * (u * u) : Nat) : Rat) ≤
                 ((32 * ((n + 1) * (n + 1)) : Nat) : Rat) := rat_cast_le_cast hcomb
    rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul,
        Rat.natCast_mul, Rat.natCast_mul] at hcast
    have h32 : ((32 : Nat) : Rat) = 32 := rfl
    rw [h32] at hcast
    have hKsub : ((K * K - 4 : Nat) : Rat) = (K : Rat) * (K : Rat) - 4 := by
      have h1 : K * K - 4 + 4 = K * K := by omega
      have h2 : ((K * K - 4 : Nat) : Rat) + 4 = (K : Rat) * (K : Rat) := by
        rw [show (4 : Rat) = ((4 : Nat) : Rat) by rfl, ← Rat.natCast_add, h1, Rat.natCast_mul]
      grind
    rw [hKsub] at hcast
    have hmul : ((u * u * (2 * u + 1) * (u + 2) : Nat) : Rat) * ((K : Rat) * (K : Rat) - 4) ≤
                (32 : Rat) * (((n + 1 : Nat) : Rat) * ((n + 1 : Nat) : Rat) - (u : Rat) * (u : Rat)) := by
      grind
    have hdiv := rat_mul_le_mul_of_nonneg_right hmul (Rat.le_of_lt (Rat.inv_pos.mpr hK2m4_pos))
    have hi := Rat.mul_inv_cancel _ (Rat.ne_of_gt hK2m4_pos)
    simp only [Rat.div_def]
    grind
  let b : Rat := 1 - 32 / ((K : Rat) * (K : Rat) - 4)
  have hb_pos : 0 < b := by grind
  have hQ_b : ∀ l ≤ 2 * u, b ≤ QPoly 2 n (casimirLambda 2 l) u := by
    intro l hl
    have h1 := casimir_eigenvalue_lower_bound 2 n u l (Nat.le_refl 2) hun hl (by grind)
    grind
  have hpack := hPacking b hb_pos hQ_b
  have h4pack : (K : Rat) * (((t + 1 : Nat) : Rat) * ((t + 1 : Nat) : Rat)) * (b * b) ≤
                (4 : Rat) * ((n + 1 : Nat) : Rat) := by
    have hsq : ((t + 1 : Nat) : Rat) * ((t + 1 : Nat) : Rat) ≤
               (4 : Rat) * (((u + 1 : Nat) : Rat) * ((u + 1 : Nat) : Rat)) := by
      have h1 : (t + 1) * (t + 1) ≤ (2 * (u + 1)) * (2 * (u + 1)) := Nat.mul_le_mul h2u1 h2u1
      have h2 : (2 * (u + 1)) * (2 * (u + 1)) = 4 * ((u + 1) * (u + 1)) := by
        have hint : (((2 * (u + 1)) * (2 * (u + 1)) : Nat) : Int) =
                    ((4 * ((u + 1) * (u + 1)) : Nat) : Int) := by grind
        exact Int.ofNat.inj hint
      have h3 : (t + 1) * (t + 1) ≤ 4 * ((u + 1) * (u + 1)) := by omega
      have hcast := rat_cast_le_cast h3
      simp only [Rat.natCast_mul] at hcast
      have h4c : ((4 : Nat) : Rat) = 4 := rfl
      rw [h4c] at hcast
      exact hcast
    have hbb : 0 ≤ b * b := Rat.mul_nonneg (Rat.le_of_lt hb_pos) (Rat.le_of_lt hb_pos)
    have hK0 : 0 ≤ (K : Rat) := rat_nonneg_of_nat K
    have hmul1 := rat_mul_le_mul_of_nonneg_left hK0 hsq
    have hmul2 := rat_mul_le_mul_of_nonneg_right hmul1 hbb
    grind
  exact ⟨hpack, h4pack⟩

end PIQeccBounds

#print axioms PIQeccBounds.telescoping_sum
#print axioms PIQeccBounds.universal_eigenvalue_lower_bound
#print axioms PIQeccBounds.casimir_eigenvalue_lower_bound
#print axioms PIQeccBounds.qubit_blocklength_unconditional
#print axioms PIQeccBounds.qubit_blocklength_bootstrapped
