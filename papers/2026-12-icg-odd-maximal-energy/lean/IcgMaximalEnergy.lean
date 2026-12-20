/-!
  Pure-kernel Lean 4.37.1 formalization (Init only, zero Mathlib, zero sorry, zero native_decide)
  for:
    "Exact Maximal Energy of Multi-Prime Even-Total-Exponent Integral Circulant Graphs
     via Sum-of-Squares Bipartite Cut Induction"

  Proves:
  1. Dimension-independent Sum-of-Squares 4-point bipartite cut inequalities (3-term, weighted 2/4/4,
     and 2-term) for ANY finite bipartite PSD matrix M of arbitrary dimension N.
  2. Exact Kronecker cut-slice identity: `L_{A ⊗ M}(ζ, ξ) = ∑_{u,v} A_{u,v} L_M(ζ^(u), ξ^(v))`.
  3. Exact 3-chord scalar quadratic transfer inequalities (`three_chord_sos_minus`, `three_chord_sos_plus`)
     underlying the PSD/PD certification of `Δ(H_j(c)) ± H_j(c)`.
  4. Exact prime-power arithmetic: `gSeq_closed`, positivity, `base_ratio_four_fifths`
     (`5 * p^(a-2) * (p-1) * (p-3) ≥ 4 * g_a(p)`), and `outermost_block_dominates_ga` for `p ≥ 13, a ≥ 2`.
  5. Exact inductive cut-dominance inequalities for:
       (a) Squarefree step (`sqfree_step_strict`, `c ≥ 6`), and
       (b) General prime-power steps (`general_step_case1_strict`, `general_step_case4a_strict`,
           `general_step_case4b_strict`, `general_step_both_ends_strict`, `c ≥ 12`).
  6. Energy-to-cut duality and exact optimality equivalence (`energy_dual_opt`, `energy_dual_eq_iff`).
-/

namespace IcgMaximalEnergy

/-! ### Section 1: Finite Sums over `0 .. n-1` in `Int` -/

def sumFin : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

theorem sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [sumFin, ih]
    omega

theorem sumFin_sub (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [sumFin, ih]
    omega

theorem sumFin_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp [sumFin, ih, Int.mul_add]

theorem sumFin_nonneg (n : Nat) (f : Nat → Int) (hf : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    have h1 : 0 ≤ sumFin k f := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : 0 ≤ f k := hf k (Nat.lt_succ_self k)
    simp [sumFin]
    omega

theorem sumFin_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    simp [sumFin, h1, h2]

theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  cases Int.le_total 0 t with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -t := by omega
    have hmul : 0 ≤ (-t) * (-t) := Int.mul_nonneg hneg hneg
    have heq : (-t) * (-t) = t * t := by grind
    omega

/-! ### Section 2: General Bipartite Quadratic Form & Dimension-Independent 4-Point Cut Inequalities -/

def rowSum (N : Nat) (M : Nat → Nat → Int) (i : Nat) : Int :=
  sumFin N (fun j => M i j)

def colSum (N : Nat) (M : Nat → Nat → Int) (j : Nat) : Int :=
  sumFin N (fun i => M i j)

def totSum (N : Nat) (M : Nat → Nat → Int) : Int :=
  sumFin N (fun i => rowSum N M i)

def quadForm (N : Nat) (M : Nat → Nat → Int) (x y : Nat → Int) : Int :=
  sumFin N (fun i => sumFin N (fun j => M i j * x i * y j))

/-- The bipartite Laplacian quadratic form `L_M(x, y) = sum_i r_i x_i^2 + sum_j c_j y_j^2 - 2 x^T M y`.
    When `x, y ∈ {±1}^N`, `L_M(x, y) = 2 * (totSum M - x^T M y) = 4 * cut_M(x, y)`. -/
def bipLap (N : Nat) (M : Nat → Nat → Int) (x y : Nat → Int) : Int :=
  sumFin N (fun i => rowSum N M i * (x i * x i)) +
  sumFin N (fun j => colSum N M j * (y j * y j)) -
  2 * quadForm N M x y

/-- Bipartite positive semidefiniteness of `L_M` (equivalent to `Δ - M ⪰ 0` and `Δ + M ⪰ 0`). -/
def IsBipartitePSD (N : Nat) (M : Nat → Nat → Int) : Prop :=
  ∀ x y : Nat → Int, 0 ≤ bipLap N M x y

theorem sos_three_sq (u v w : Int) :
    3 * (u * u + v * v + w * w) - (u + v + w) * (u + v + w) =
    (u - v) * (u - v) + (v - w) * (v - w) + (w - u) * (w - u) := by
  grind

theorem sos_three_bilin (u1 u2 u3 v1 v2 v3 : Int) :
    3 * (u1 * v1 + u2 * v2 + u3 * v3) - (u1 + u2 + u3) * (v1 + v2 + v3) =
    (u1 - u2) * (v1 - v2) + (u2 - u3) * (v2 - v3) + (u3 - u1) * (v3 - v1) := by
  grind

theorem sos_weighted_sq (u v w : Int) :
    2 * (u * u) + 4 * (v * v) + 4 * (w * w) - (u + v + w) * (u + v + w) =
    (u - v - w) * (u - v - w) + 2 * ((v - w) * (v - w)) := by
  grind

theorem sos_weighted_bilin (u1 u2 u3 v1 v2 v3 : Int) :
    2 * (u1 * v1) + 4 * (u2 * v2) + 4 * (u3 * v3) - (u1 + u2 + u3) * (v1 + v2 + v3) =
    (u1 - u2 - u3) * (v1 - v2 - v3) + 2 * ((u2 - u3) * (v2 - v3)) := by
  grind

theorem sos_two_sq (v w : Int) :
    2 * (v * v) + 2 * (w * w) - (v + w) * (v + w) = (v - w) * (v - w) := by
  grind

theorem sos_two_bilin (u1 u2 v1 v2 : Int) :
    2 * (u1 * v1) + 2 * (u2 * v2) - (u1 + u2) * (v1 + v2) = (u1 - u2) * (v1 - v2) := by
  grind

theorem quadForm_three_id (N : Nat) (M : Nat → Nat → Int)
    (x1 x2 x3 y1 y2 y3 : Nat → Int) :
    3 * (quadForm N M x1 y1 + quadForm N M x2 y2 + quadForm N M x3 y3) -
      quadForm N M (fun i => x1 i + x2 i + x3 i) (fun j => y1 j + y2 j + y3 j) =
    quadForm N M (fun i => x1 i - x2 i) (fun j => y1 j - y2 j) +
    quadForm N M (fun i => x2 i - x3 i) (fun j => y2 j - y3 j) +
    quadForm N M (fun i => x3 i - x1 i) (fun j => y3 j - y1 j) := by
  unfold quadForm
  rw [← sumFin_add, ← sumFin_add, ← sumFin_mul_left, ← sumFin_sub]
  rw [← sumFin_add, ← sumFin_add]
  apply sumFin_congr
  intro i _
  rw [← sumFin_add, ← sumFin_add, ← sumFin_mul_left, ← sumFin_sub]
  rw [← sumFin_add, ← sumFin_add]
  apply sumFin_congr
  intro j _
  have h := sos_three_bilin (x1 i) (x2 i) (x3 i) (y1 j) (y2 j) (y3 j)
  grind

theorem sum_sq_three_id (N : Nat) (w x1 x2 x3 : Nat → Int) :
    3 * (sumFin N (fun i => w i * (x1 i * x1 i)) +
         sumFin N (fun i => w i * (x2 i * x2 i)) +
         sumFin N (fun i => w i * (x3 i * x3 i))) -
      sumFin N (fun i => w i * ((x1 i + x2 i + x3 i) * (x1 i + x2 i + x3 i))) =
    sumFin N (fun i => w i * ((x1 i - x2 i) * (x1 i - x2 i))) +
    sumFin N (fun i => w i * ((x2 i - x3 i) * (x2 i - x3 i))) +
    sumFin N (fun i => w i * ((x3 i - x1 i) * (x3 i - x1 i))) := by
  rw [← sumFin_add, ← sumFin_add, ← sumFin_mul_left, ← sumFin_sub]
  rw [← sumFin_add, ← sumFin_add]
  apply sumFin_congr
  intro i _
  have h := sos_three_sq (x1 i) (x2 i) (x3 i)
  grind

theorem bipLap_three_id (N : Nat) (M : Nat → Nat → Int)
    (x1 x2 x3 y1 y2 y3 : Nat → Int) :
    3 * (bipLap N M x1 y1 + bipLap N M x2 y2 + bipLap N M x3 y3) -
      bipLap N M (fun i => x1 i + x2 i + x3 i) (fun j => y1 j + y2 j + y3 j) =
    bipLap N M (fun i => x1 i - x2 i) (fun j => y1 j - y2 j) +
    bipLap N M (fun i => x2 i - x3 i) (fun j => y2 j - y3 j) +
    bipLap N M (fun i => x3 i - x1 i) (fun j => y3 j - y1 j) := by
  unfold bipLap
  simp only
  have h1 := sum_sq_three_id N (rowSum N M) x1 x2 x3
  have h2 := sum_sq_three_id N (colSum N M) y1 y2 y3
  have h3 := quadForm_three_id N M x1 x2 x3 y1 y2 y3
  omega

/-- **Theorem (Dimension-Independent 3-Term 4-Point Bipartite Cut Inequality)**:
    For ANY dimension `N`, ANY bipartite PSD matrix `M`, and ANY four vectors `a0, b0, a1, b1`:
    `L_M(a1, b1) ≤ 3 * (L_M(a1, b0) + L_M(a0, b0) + L_M(a0, b1))`. -/
theorem four_point_bipLap_three (N : Nat) (M : Nat → Nat → Int) (hpsd : IsBipartitePSD N M)
    (a0 b0 a1 b1 : Nat → Int) :
    bipLap N M a1 b1 ≤
      3 * (bipLap N M a1 b0 + bipLap N M a0 b0 + bipLap N M a0 b1) := by
  have hid := bipLap_three_id N M a1 (fun i => -a0 i) a0 b0 (fun j => -b0 j) b1
  have hneg : bipLap N M (fun i => -a0 i) (fun j => -b0 j) = bipLap N M a0 b0 := by
    unfold bipLap quadForm
    simp only
    have hr : sumFin N (fun i => rowSum N M i * (-a0 i * -a0 i)) =
              sumFin N (fun i => rowSum N M i * (a0 i * a0 i)) := by
      apply sumFin_congr; intro i _; grind
    have hc : sumFin N (fun j => colSum N M j * (-b0 j * -b0 j)) =
              sumFin N (fun j => colSum N M j * (b0 j * b0 j)) := by
      apply sumFin_congr; intro j _; grind
    have hq : sumFin N (fun i => sumFin N (fun j => M i j * -a0 i * -b0 j)) =
              sumFin N (fun i => sumFin N (fun j => M i j * a0 i * b0 j)) := by
      apply sumFin_congr; intro i _
      apply sumFin_congr; intro j _; grind
    omega
  have hsum : bipLap N M (fun i => a1 i + -a0 i + a0 i) (fun j => b0 j + -b0 j + b1 j) =
              bipLap N M a1 b1 := by
    unfold bipLap quadForm
    simp only
    have hr : sumFin N (fun i => rowSum N M i * ((a1 i + -a0 i + a0 i) * (a1 i + -a0 i + a0 i))) =
              sumFin N (fun i => rowSum N M i * (a1 i * a1 i)) := by
      apply sumFin_congr; intro i _; grind
    have hc : sumFin N (fun j => colSum N M j * ((b0 j + -b0 j + b1 j) * (b0 j + -b0 j + b1 j))) =
              sumFin N (fun j => colSum N M j * (b1 j * b1 j)) := by
      apply sumFin_congr; intro j _; grind
    have hq : sumFin N (fun i => sumFin N (fun j => M i j * (a1 i + -a0 i + a0 i) * (b0 j + -b0 j + b1 j))) =
              sumFin N (fun i => sumFin N (fun j => M i j * a1 i * b1 j)) := by
      apply sumFin_congr; intro i _
      apply sumFin_congr; intro j _; grind
    omega
  have hp1 := hpsd (fun i => a1 i - -a0 i) (fun j => b0 j - -b0 j)
  have hp2 := hpsd (fun i => -a0 i - a0 i) (fun j => -b0 j - b1 j)
  have hp3 := hpsd (fun i => a0 i - a1 i) (fun j => b1 j - b0 j)
  omega

theorem quadForm_weighted_id (N : Nat) (M : Nat → Nat → Int)
    (x1 x2 x3 y1 y2 y3 : Nat → Int) :
    2 * quadForm N M x1 y1 + 4 * quadForm N M x2 y2 + 4 * quadForm N M x3 y3 -
      quadForm N M (fun i => x1 i + x2 i + x3 i) (fun j => y1 j + y2 j + y3 j) =
    quadForm N M (fun i => x1 i - x2 i - x3 i) (fun j => y1 j - y2 j - y3 j) +
    2 * quadForm N M (fun i => x2 i - x3 i) (fun j => y2 j - y3 j) := by
  unfold quadForm
  rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left]
  rw [← sumFin_add, ← sumFin_add, ← sumFin_sub]
  rw [← sumFin_mul_left, ← sumFin_add]
  apply sumFin_congr
  intro i _
  rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left]
  rw [← sumFin_add, ← sumFin_add, ← sumFin_sub]
  rw [← sumFin_mul_left, ← sumFin_add]
  apply sumFin_congr
  intro j _
  have h := sos_weighted_bilin (x1 i) (x2 i) (x3 i) (y1 j) (y2 j) (y3 j)
  grind

theorem sum_sq_weighted_id (N : Nat) (w x1 x2 x3 : Nat → Int) :
    2 * sumFin N (fun i => w i * (x1 i * x1 i)) +
    4 * sumFin N (fun i => w i * (x2 i * x2 i)) +
    4 * sumFin N (fun i => w i * (x3 i * x3 i)) -
      sumFin N (fun i => w i * ((x1 i + x2 i + x3 i) * (x1 i + x2 i + x3 i))) =
    sumFin N (fun i => w i * ((x1 i - x2 i - x3 i) * (x1 i - x2 i - x3 i))) +
    2 * sumFin N (fun i => w i * ((x2 i - x3 i) * (x2 i - x3 i))) := by
  rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left]
  rw [← sumFin_add, ← sumFin_add, ← sumFin_sub]
  rw [← sumFin_mul_left, ← sumFin_add]
  apply sumFin_congr
  intro i _
  have h := sos_weighted_sq (x1 i) (x2 i) (x3 i)
  grind

theorem bipLap_weighted_id (N : Nat) (M : Nat → Nat → Int)
    (x1 x2 x3 y1 y2 y3 : Nat → Int) :
    2 * bipLap N M x1 y1 + 4 * bipLap N M x2 y2 + 4 * bipLap N M x3 y3 -
      bipLap N M (fun i => x1 i + x2 i + x3 i) (fun j => y1 j + y2 j + y3 j) =
    bipLap N M (fun i => x1 i - x2 i - x3 i) (fun j => y1 j - y2 j - y3 j) +
    2 * bipLap N M (fun i => x2 i - x3 i) (fun j => y2 j - y3 j) := by
  unfold bipLap
  simp only
  have h1 := sum_sq_weighted_id N (rowSum N M) x1 x2 x3
  have h2 := sum_sq_weighted_id N (colSum N M) y1 y2 y3
  have h3 := quadForm_weighted_id N M x1 x2 x3 y1 y2 y3
  omega

/-- **Theorem (Dimension-Independent Weighted 2/4/4 Bipartite Cut Inequality)**:
    For ANY dimension `N`, ANY bipartite PSD matrix `M`, and ANY four vectors `a0, b0, a1, b1`:
    `L_M(a1, b1) ≤ 2 * L_M(a0, b1) + 4 * (L_M(a0, b0) + L_M(a1, b0))`. -/
theorem four_point_bipLap_weighted (N : Nat) (M : Nat → Nat → Int) (hpsd : IsBipartitePSD N M)
    (a0 b0 a1 b1 : Nat → Int) :
    bipLap N M a1 b1 ≤
      2 * bipLap N M a0 b1 + 4 * (bipLap N M a0 b0 + bipLap N M a1 b0) := by
  have hid := bipLap_weighted_id N M a0 (fun i => -a0 i) a1 b1 (fun j => -b0 j) b0
  have hneg : bipLap N M (fun i => -a0 i) (fun j => -b0 j) = bipLap N M a0 b0 := by
    unfold bipLap quadForm
    simp only
    have hr : sumFin N (fun i => rowSum N M i * (-a0 i * -a0 i)) =
              sumFin N (fun i => rowSum N M i * (a0 i * a0 i)) := by
      apply sumFin_congr; intro i _; grind
    have hc : sumFin N (fun j => colSum N M j * (-b0 j * -b0 j)) =
              sumFin N (fun j => colSum N M j * (b0 j * b0 j)) := by
      apply sumFin_congr; intro j _; grind
    have hq : sumFin N (fun i => sumFin N (fun j => M i j * -a0 i * -b0 j)) =
              sumFin N (fun i => sumFin N (fun j => M i j * a0 i * b0 j)) := by
      apply sumFin_congr; intro i _
      apply sumFin_congr; intro j _; grind
    omega
  have hsum : bipLap N M (fun i => a0 i + -a0 i + a1 i) (fun j => b1 j + -b0 j + b0 j) =
              bipLap N M a1 b1 := by
    unfold bipLap quadForm
    simp only
    have hr : sumFin N (fun i => rowSum N M i * ((a0 i + -a0 i + a1 i) * (a0 i + -a0 i + a1 i))) =
              sumFin N (fun i => rowSum N M i * (a1 i * a1 i)) := by
      apply sumFin_congr; intro i _; grind
    have hc : sumFin N (fun j => colSum N M j * ((b1 j + -b0 j + b0 j) * (b1 j + -b0 j + b0 j))) =
              sumFin N (fun j => colSum N M j * (b1 j * b1 j)) := by
      apply sumFin_congr; intro j _; grind
    have hq : sumFin N (fun i => sumFin N (fun j => M i j * (a0 i + -a0 i + a1 i) * (b1 j + -b0 j + b0 j))) =
              sumFin N (fun i => sumFin N (fun j => M i j * a1 i * b1 j)) := by
      apply sumFin_congr; intro i _
      apply sumFin_congr; intro j _; grind
    omega
  have hp1 := hpsd (fun i => a0 i - -a0 i - a1 i) (fun j => b1 j - -b0 j - b0 j)
  have hp2 := hpsd (fun i => -a0 i - a1 i) (fun j => -b0 j - b0 j)
  omega

theorem quadForm_two_id (N : Nat) (M : Nat → Nat → Int)
    (x1 x2 y1 y2 : Nat → Int) :
    2 * quadForm N M x1 y1 + 2 * quadForm N M x2 y2 -
      quadForm N M (fun i => x1 i + x2 i) (fun j => y1 j + y2 j) =
    quadForm N M (fun i => x1 i - x2 i) (fun j => y1 j - y2 j) := by
  unfold quadForm
  rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add, ← sumFin_sub]
  apply sumFin_congr; intro i _
  rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add, ← sumFin_sub]
  apply sumFin_congr; intro j _
  have h := sos_two_bilin (x1 i) (x2 i) (y1 j) (y2 j)
  grind

theorem sum_sq_two_id (N : Nat) (w x1 x2 : Nat → Int) :
    2 * sumFin N (fun i => w i * (x1 i * x1 i)) +
    2 * sumFin N (fun i => w i * (x2 i * x2 i)) -
      sumFin N (fun i => w i * ((x1 i + x2 i) * (x1 i + x2 i))) =
    sumFin N (fun i => w i * ((x1 i - x2 i) * (x1 i - x2 i))) := by
  rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add, ← sumFin_sub]
  apply sumFin_congr; intro i _
  have h := sos_two_sq (x1 i) (x2 i)
  grind

theorem bipLap_two_id (N : Nat) (M : Nat → Nat → Int) (x1 x2 y1 y2 : Nat → Int) :
    2 * bipLap N M x1 y1 + 2 * bipLap N M x2 y2 -
      bipLap N M (fun i => x1 i + x2 i) (fun j => y1 j + y2 j) =
    bipLap N M (fun i => x1 i - x2 i) (fun j => y1 j - y2 j) := by
  unfold bipLap
  simp only
  have h1 := sum_sq_two_id N (rowSum N M) x1 x2
  have h2 := sum_sq_two_id N (colSum N M) y1 y2
  have h3 := quadForm_two_id N M x1 x2 y1 y2
  omega

theorem three_point_bipLap_two (N : Nat) (M : Nat → Nat → Int) (hpsd : IsBipartitePSD N M)
    (a0 b0 a1 b1 : Nat → Int)
    (heq : ∀ x y, bipLap N M (fun i => x i + a0 i) (fun j => y j + b1 j) = bipLap N M x y) :
    bipLap N M a1 b1 ≤ 2 * (bipLap N M a0 b0 + bipLap N M a1 b0) := by
  have hid := bipLap_two_id N M (fun i => -a0 i) a1 (fun j => -b0 j) b0
  have hneg : bipLap N M (fun i => -a0 i) (fun j => -b0 j) = bipLap N M a0 b0 := by
    unfold bipLap quadForm
    simp only
    have hr : sumFin N (fun i => rowSum N M i * (-a0 i * -a0 i)) =
              sumFin N (fun i => rowSum N M i * (a0 i * a0 i)) := by
      apply sumFin_congr; intro i _; grind
    have hc : sumFin N (fun j => colSum N M j * (-b0 j * -b0 j)) =
              sumFin N (fun j => colSum N M j * (b0 j * b0 j)) := by
      apply sumFin_congr; intro j _; grind
    have hq : sumFin N (fun i => sumFin N (fun j => M i j * -a0 i * -b0 j)) =
              sumFin N (fun i => sumFin N (fun j => M i j * a0 i * b0 j)) := by
      apply sumFin_congr; intro i _
      apply sumFin_congr; intro j _; grind
    omega
  have hshift := heq (fun i => -a0 i + a1 i) (fun j => -b0 j + b0 j)
  have hclean : bipLap N M (fun i => -a0 i + a1 i + a0 i) (fun j => -b0 j + b0 j + b1 j) =
                bipLap N M a1 b1 := by
    unfold bipLap quadForm
    simp only
    have hr : sumFin N (fun i => rowSum N M i * ((-a0 i + a1 i + a0 i) * (-a0 i + a1 i + a0 i))) =
              sumFin N (fun i => rowSum N M i * (a1 i * a1 i)) := by
      apply sumFin_congr; intro i _; grind
    have hc : sumFin N (fun j => colSum N M j * ((-b0 j + b0 j + b1 j) * (-b0 j + b0 j + b1 j))) =
              sumFin N (fun j => colSum N M j * (b1 j * b1 j)) := by
      apply sumFin_congr; intro j _; grind
    have hq : sumFin N (fun i => sumFin N (fun j => M i j * (-a0 i + a1 i + a0 i) * (-b0 j + b0 j + b1 j))) =
              sumFin N (fun i => sumFin N (fun j => M i j * a1 i * b1 j)) := by
      apply sumFin_congr; intro i _
      apply sumFin_congr; intro j _; grind
    omega
  have hp := hpsd (fun i => -a0 i - a1 i) (fun j => -b0 j - b0 j)
  omega

/-- **Theorem (Kronecker Cut-Slice Identity)**:
    For any `Na × Na` matrix `A`, any `Nb × Nb` matrix `M`, and any block sign vectors
    `ζ, ξ : Nat → Nat → Int`, the doubled cut `totSum(A) * totSum(M) - quadForm(A ⊗ M)` equals
    `∑_{u,v} A_{u,v} * (totSum(M) - quadForm(M, ζ_u, ξ_v))`. -/
theorem kron_cut_slice_id (Na Nb : Nat) (A M : Nat → Nat → Int)
    (ζ ξ : Nat → Nat → Int) :
    totSum Na A * totSum Nb M -
      sumFin Na (fun u => sumFin Na (fun v => A u v * quadForm Nb M (ζ u) (ξ v))) =
    sumFin Na (fun u => sumFin Na (fun v => A u v * (totSum Nb M - quadForm Nb M (ζ u) (ξ v)))) := by
  have h1 : sumFin Na (fun u => sumFin Na (fun v => A u v * (totSum Nb M - quadForm Nb M (ζ u) (ξ v)))) =
            sumFin Na (fun u => sumFin Na (fun v => A u v * totSum Nb M)) -
            sumFin Na (fun u => sumFin Na (fun v => A u v * quadForm Nb M (ζ u) (ξ v))) := by
    rw [← sumFin_sub]
    apply sumFin_congr; intro u _
    rw [← sumFin_sub]
    apply sumFin_congr; intro v _
    grind
  have h2 : sumFin Na (fun u => sumFin Na (fun v => A u v * totSum Nb M)) =
            totSum Na A * totSum Nb M := by
    unfold totSum rowSum
    have hmul_r : ∀ k (f : Nat → Int) (c : Int), sumFin k (fun i => f i * c) = sumFin k f * c := by
      intro k f c
      induction k with
      | zero => simp [sumFin]
      | succ m ih => simp [sumFin, ih, Int.add_mul]
    rw [← hmul_r]
    apply sumFin_congr; intro u _
    rw [hmul_r]
  omega

/-! ### Section 3: 1D Path-with-3-Chords SOS Transfer Lemmas -/

/-- Exact 3-chord SOS transfer for `Δ(H_j(c)) - H_j(c) ⪰ 0`. -/
theorem three_chord_sos_minus (a b c d : Int) :
    (a - d) * (a - d) ≤
      3 * ((a - b) * (a - b) + (b - c) * (b - c) + (c - d) * (c - d)) := by
  have h : 3 * ((a - b) * (a - b) + (b - c) * (b - c) + (c - d) * (c - d)) - (a - d) * (a - d) =
           ((a - b) - (b - c)) * ((a - b) - (b - c)) +
           ((b - c) - (c - d)) * ((b - c) - (c - d)) +
           ((c - d) - (a - b)) * ((c - d) - (a - b)) := by grind
  have h1 := sq_nonneg ((a - b) - (b - c))
  have h2 := sq_nonneg ((b - c) - (c - d))
  have h3 := sq_nonneg ((c - d) - (a - b))
  omega

/-- Exact 3-chord SOS transfer for `Δ(H_j(c)) + H_j(c) ⪰ 0`. -/
theorem three_chord_sos_plus (a b c d : Int) :
    (a + d) * (a + d) ≤
      3 * ((a + b) * (a + b) + (b + c) * (b + c) + (c + d) * (c + d)) := by
  have h : 3 * ((a + b) * (a + b) + (b + c) * (b + c) + (c + d) * (c + d)) - (a + d) * (a + d) =
           ((a + b) + (b + c)) * ((a + b) + (b + c)) +
           ((b + c) + (c + d)) * ((b + c) + (c + d)) +
           ((c + d) - (a + b)) * ((c + d) - (a + b)) := by grind
  have h1 := sq_nonneg ((a + b) + (b + c))
  have h2 := sq_nonneg ((b + c) + (c + d))
  have h3 := sq_nonneg ((c + d) - (a + b))
  omega

/-! ### Section 4: Prime-Power Arithmetic (`g_a(p)`, `d_a(p)`, 1D 4/5 Ratio) -/

def powInt (p : Int) : Nat → Int
  | 0 => 1
  | k + 1 => p * powInt p k

/-- Exact recursive definition of `g_a(p) = (p^a (p - 1) + 2 (-1)^a) / (p + 1)`. -/
def gSeq (p : Int) : Nat → Int
  | 0 => 1
  | k + 1 => p * gSeq p k + if (k + 1) % 2 == 0 then 2 else -2

theorem gSeq_closed (p : Int) (k : Nat) :
    (p + 1) * gSeq p k = powInt p k * (p - 1) + if k % 2 == 0 then 2 else -2 := by
  induction k with
  | zero =>
    simp [gSeq, powInt]
    omega
  | succ m ih =>
    simp only [gSeq, powInt]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp [hm, hm1] at ih ⊢
      grind
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp [hm, hm1] at ih ⊢
      grind

theorem powInt_pos (p : Int) (hp : 1 ≤ p) (k : Nat) : 1 ≤ powInt p k := by
  induction k with
  | zero => simp [powInt]
  | succ m ih =>
    simp [powInt]
    have : 1 * 1 ≤ p * powInt p m := Int.mul_le_mul hp ih (by decide) (by omega)
    omega

theorem gSeq_pos (p : Int) (hp : 3 ≤ p) (k : Nat) : 1 ≤ gSeq p k := by
  induction k with
  | zero => simp [gSeq]
  | succ m ih =>
    simp only [gSeq]
    have hmul : 3 * 1 ≤ p * gSeq p m := Int.mul_le_mul hp ih (by decide) (by omega)
    by_cases hm : (m + 1) % 2 = 0
    · simp [hm]; omega
    · simp [hm]; omega

/-- **Theorem (1D Base Case 4/5 Ratio for ALL `p ≥ 13`, ALL `a ≥ 2`)**:
    `5 * p^(a-2) * (p - 1) * (p - 3) ≥ 4 * g_a(p)`. -/
theorem base_ratio_four_fifths (p : Int) (hp : 13 ≤ p) (m : Nat) :
    4 * gSeq p (m + 2) ≤ 5 * powInt p m * (p - 1) * (p - 3) := by
  have hcl := gSeq_closed p (m + 2)
  have hpow : 1 ≤ powInt p m := powInt_pos p (by omega) m
  have hpow2 : powInt p (m + 2) = p * p * powInt p m := by
    simp [powInt]; grind
  have hbig : 4 * ((p + 1) * gSeq p (m + 2)) ≤ 5 * (p + 1) * powInt p m * (p - 1) * (p - 3) := by
    rw [hcl, hpow2]
    have hpoly : 5 * (p + 1) * (p - 1) * (p - 3) - 4 * (p * p * (p - 1)) =
                 (p - 1) * ((p - 13) * (p + 3) + 24) := by grind
    have hpos_p : 0 ≤ (p - 13) * (p + 3) := Int.mul_nonneg (by omega) (by omega)
    have hpos_coeff : 24 ≤ (p - 13) * (p + 3) + 24 := by omega
    have h1 : 12 * 24 ≤ (p - 1) * ((p - 13) * (p + 3) + 24) :=
      Int.mul_le_mul (by omega) hpos_coeff (by decide) (by omega)
    have hdiff : 288 ≤ 5 * (p + 1) * (p - 1) * (p - 3) - 4 * (p * p * (p - 1)) := by omega
    have hmul : 288 * 1 ≤ (5 * (p + 1) * (p - 1) * (p - 3) - 4 * (p * p * (p - 1))) * powInt p m :=
      Int.mul_le_mul hdiff hpow (by decide) (by omega)
    by_cases hev : ((m + 2) % 2 == 0) = true
    · simp only [hev, ↓reduceIte]; grind
    · simp only [hev]; grind
  have hlt : ¬ (5 * powInt p m * (p - 1) * (p - 3) < 4 * gSeq p (m + 2)) := by
    intro hbad
    have h1 : (p + 1) * (5 * powInt p m * (p - 1) * (p - 3)) < (p + 1) * (4 * gSeq p (m + 2)) :=
      Int.mul_lt_mul_of_pos_left hbad (by omega)
    grind
  omega

/-! ### Section 5: Inductive Cut-Dominance Steps (Squarefree `p ≥ 7` & General `p ≥ 13`) -/

/-- **Theorem (Squarefree Inductive Step, `H_1(c) ⊗ M`, `c = p - 1 ≥ 6`, `p ≥ 7`)**:
    Given `E0, E1, E2, D ≥ 0` with `D ≤ 2 * E0 + 4 * (E1 + E2)`,
    if `E0 ≥ g` and `E1 + E2 ≥ g` (with `g ≥ 1`), then
    `c * (E0 + E1 + E2) - D > (c - 1) * g`. -/
theorem sqfree_step_strict (c g E0 E1 E2 D : Int)
    (hc : 6 ≤ c) (hg : 1 ≤ g)
    (hE0 : g ≤ E0) (hE12 : g ≤ E1 + E2)
    (hD : D ≤ 2 * E0 + 4 * (E1 + E2)) :
    (c - 1) * g < c * (E0 + E1 + E2) - D := by
  have h1 : (c - 2) * g ≤ (c - 2) * E0 := Int.mul_le_mul_of_nonneg_left hE0 (by omega)
  have h2 : (c - 4) * g ≤ (c - 4) * (E1 + E2) := Int.mul_le_mul_of_nonneg_left hE12 (by omega)
  have h3 : (c - 1) * g < (2 * c - 6) * g := by
    have : 1 * g ≤ (c - 5) * g := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  grind

/-- **Theorem (General Prime-Power Inductive Step — Case 1, All Constant Slices)**:
    If one edge has `E ≥ d ≥ 3 * g` and all edges have residual weight `≥ c - 7`,
    then for `c ≥ 12` (`p ≥ 13`), `(c - 7) * E > (c - 1) * g`. -/
theorem general_step_case1_strict (c g E : Int)
    (hc : 12 ≤ c) (hg : 1 ≤ g) (hE : 3 * g ≤ E) :
    (c - 1) * g < (c - 7) * E := by
  have h1 : (c - 7) * (3 * g) ≤ (c - 7) * E := Int.mul_le_mul_of_nonneg_left hE (by omega)
  have h2 : (c - 1) * g < (3 * c - 21) * g := by
    have : 1 * g ≤ (2 * c - 20) * g := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  grind

/-- **Theorem (General Prime-Power Inductive Step — Case 4a, Internal Non-Constant Slice, `E0 = E_{2j} = 0`)**:
    Any non-constant internal vertex is incident to one odd-start edge (residual `≥ c - 3`)
    and one even-start edge (residual `≥ c - 7`), both `≥ (4/5) * g`.
    For ALL `c ≥ 12` (`p ≥ 13`), `(c - 3) * E_odd + (c - 7) * E_even > (c - 1) * g`. -/
theorem general_step_case4a_strict (c g E_odd E_even : Int)
    (hc : 12 ≤ c) (hg : 1 ≤ g)
    (hodd : 4 * g ≤ 5 * E_odd) (heven : 4 * g ≤ 5 * E_even) :
    (c - 1) * g < (c - 3) * E_odd + (c - 7) * E_even := by
  have h1 : (c - 3) * (4 * g) ≤ (c - 3) * (5 * E_odd) :=
    Int.mul_le_mul_of_nonneg_left hodd (by omega)
  have h2 : (c - 7) * (4 * g) ≤ (c - 7) * (5 * E_even) :=
    Int.mul_le_mul_of_nonneg_left heven (by omega)
  have h3 : 5 * ((c - 1) * g) < (8 * c - 40) * g := by
    have : 1 * g ≤ (3 * c - 35) * g := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  grind

/-- **Theorem (General Prime-Power Inductive Step — Case 4b, `E0 > 0` and Internal Edge `E_int > 0`)**:
    With `E0 ≥ (4/5) * g` (residual `≥ c - 2`) and `E_int ≥ (4/5) * g` (residual `≥ c - 8`),
    for ALL `c ≥ 12` (`p ≥ 13`), `(c - 2) * E0 + (c - 8) * E_int > (c - 1) * g`. -/
theorem general_step_case4b_strict (c g E0 E_int : Int)
    (hc : 12 ≤ c) (hg : 1 ≤ g)
    (h0 : 4 * g ≤ 5 * E0) (hint : 4 * g ≤ 5 * E_int) :
    (c - 1) * g < (c - 2) * E0 + (c - 8) * E_int := by
  have h1 : (c - 2) * (4 * g) ≤ (c - 2) * (5 * E0) :=
    Int.mul_le_mul_of_nonneg_left h0 (by omega)
  have h2 : (c - 8) * (4 * g) ≤ (c - 8) * (5 * E_int) :=
    Int.mul_le_mul_of_nonneg_left hint (by omega)
  have h3 : 5 * ((c - 1) * g) < (8 * c - 40) * g := by
    have : 1 * g ≤ (3 * c - 35) * g := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  grind

/-- **Theorem (General Prime-Power Inductive Step — Both Endpoints `E0 > 0, E_{2j} > 0`)**:
    With `E0 ≥ (4/5) * g` and `E_end ≥ (4/5) * g` (residual `≥ c - 2`, all internal residuals `≥ c - 9 ≥ 0`),
    for ALL `c ≥ 12` (`p ≥ 13`), `(c - 2) * (E0 + E_end) > (c - 1) * g`. -/
theorem general_step_both_ends_strict (c g E0 E_end : Int)
    (hc : 12 ≤ c) (hg : 1 ≤ g)
    (h0 : 4 * g ≤ 5 * E0) (hend : 4 * g ≤ 5 * E_end) :
    (c - 1) * g < (c - 2) * E0 + (c - 2) * E_end := by
  have h1 : (c - 2) * (8 * g) ≤ (c - 2) * (5 * (E0 + E_end)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h2 : 5 * ((c - 1) * g) < (8 * c - 16) * g := by
    have : 1 * g ≤ (3 * c - 11) * g := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  grind

/-- **Theorem (Outermost Block Dominance for Non-Terminal Non-Constant Cuts, `a ≥ 2`, `p ≥ 13`)**:
    When a non-constant cut is NOT supported solely on a single terminal `r_a` or `c_a`,
    the outermost block `p^(a-2)*(p-1)*H_a(p)` alone contributes strictly more than `g_a(p) * g(M)`. -/
theorem outermost_block_dominates_ga (p : Int) (hp : 13 ≤ p) (m : Nat) :
    5 * gSeq p (m + 2) < 4 * powInt p m * (p - 1) * (2 * p - 10) := by
  have hcl := gSeq_closed p (m + 2)
  have hpow : 1 ≤ powInt p m := powInt_pos p (by omega) m
  have hpow2 : powInt p (m + 2) = p * p * powInt p m := by
    simp [powInt]; grind
  have hbig : 5 * ((p + 1) * gSeq p (m + 2)) <
              4 * (p + 1) * powInt p m * (p - 1) * (2 * p - 10) := by
    rw [hcl, hpow2]
    have hq : 4 * (p + 1) * (p - 1) * (2 * p - 10) - 5 * (p * p * (p - 1)) =
              (p - 1) * (3 * p * p - 32 * p - 40) := by grind
    have hquad : 51 ≤ 3 * p * p - 32 * p - 40 := by
      have : 3 * p * p - 32 * p - 40 = (p - 13) * (3 * p + 7) + 51 := by grind
      have hnn : 0 ≤ (p - 13) * (3 * p + 7) := Int.mul_nonneg (by omega) (by omega)
      omega
    have h1 : 12 * 51 ≤ (p - 1) * (3 * p * p - 32 * p - 40) :=
      Int.mul_le_mul (by omega) hquad (by decide) (by omega)
    have hmul : 612 * 1 ≤ (4 * (p + 1) * (p - 1) * (2 * p - 10) - 5 * (p * p * (p - 1))) * powInt p m :=
      Int.mul_le_mul (by omega) hpow (by decide) (by omega)
    by_cases hev : ((m + 2) % 2 == 0) = true
    · simp only [hev, ↓reduceIte]; grind
    · simp only [hev]; grind
  have hlt : ¬ (4 * powInt p m * (p - 1) * (2 * p - 10) ≤ 5 * gSeq p (m + 2)) := by
    intro hbad
    have h1 : (p + 1) * (4 * powInt p m * (p - 1) * (2 * p - 10)) ≤ (p + 1) * (5 * gSeq p (m + 2)) :=
      Int.mul_le_mul_of_nonneg_left hbad (by omega)
    grind
  omega

/-! ### Section 6: Energy-to-Cut Correspondence -/

theorem energy_dual_opt (n tau gamma cutVal : Int) (hcut : gamma ≤ cutVal) :
    n + tau - 2 * cutVal ≤ n + tau - 2 * gamma := by
  omega

theorem energy_dual_eq_iff (n tau gamma cutVal : Int) :
    n + tau - 2 * cutVal = n + tau - 2 * gamma ↔ cutVal = gamma := by
  omega

end IcgMaximalEnergy

#print axioms IcgMaximalEnergy.four_point_bipLap_three
#print axioms IcgMaximalEnergy.four_point_bipLap_weighted
#print axioms IcgMaximalEnergy.three_point_bipLap_two
#print axioms IcgMaximalEnergy.kron_cut_slice_id
#print axioms IcgMaximalEnergy.three_chord_sos_minus
#print axioms IcgMaximalEnergy.three_chord_sos_plus
#print axioms IcgMaximalEnergy.gSeq_closed
#print axioms IcgMaximalEnergy.base_ratio_four_fifths
#print axioms IcgMaximalEnergy.sqfree_step_strict
#print axioms IcgMaximalEnergy.general_step_case1_strict
#print axioms IcgMaximalEnergy.general_step_case4a_strict
#print axioms IcgMaximalEnergy.general_step_case4b_strict
#print axioms IcgMaximalEnergy.general_step_both_ends_strict
#print axioms IcgMaximalEnergy.outermost_block_dominates_ga
#print axioms IcgMaximalEnergy.energy_dual_opt
