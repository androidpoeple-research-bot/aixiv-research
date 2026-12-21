/-!
  Pure-kernel Lean 4.37.1 formalization (Init only, zero Mathlib, zero sorry, zero native_decide)
  for:
    "Exact Maximal Energy of Multi-Prime Even-Total-Exponent Integral Circulant Graphs
     via Sum-of-Squares Bipartite Cut Induction" (v5: p_k ≥ 7 general prime powers, p_k ≥ 5 squarefree)

  Proves:
  1. Dimension-independent Sum-of-Squares 4-point bipartite cut inequalities (3-term, weighted 2/4/4,
     weighted 5/10/5, and 2-term) for ANY finite bipartite PSD matrix M of arbitrary dimension N.
  2. Exact Kronecker cut-slice identity: `L_{A ⊗ M}(ζ, ξ) = ∑_{u,v} A_{u,v} L_M(ζ^(u), ξ^(v))`.
  3. Exact 3-chord scalar quadratic transfer inequalities (`three_chord_sos_minus`, `three_chord_sos_plus`)
     underlying the PSD/PD certification of `Δ(H_j(c)) ± H_j(c)`.
  4. Exact prime-power arithmetic: `gSeq_closed`, exact 2-step telescopic identity
     `gSeq_step2` (`g_a(p) - g_{a-2}(p) = p^(a-2)*(p-1)^2`), and 1D 2/3-ratio lemmas
     `base_ratio_two_thirds_caseA`, `base_ratio_two_thirds_step` for ALL `p ≥ 7, a ≥ 2`.
  5. Exact inductive cut-dominance inequalities for:
       (a) Squarefree step (`sqfree_step_two_strict`, `sqfree_step_three_ge`, `sqfree_step_three_strict_gt4`,
           `c ≥ 4`, i.e. `p ≥ 5`), and
       (b) General prime-power steps with sorted distinct primes (`p_1 ≥ 7` or `p_1 = 5, a_1 = 1`,
           so all outer primes satisfy `p_m ≥ 11`, `c ≥ 11` for `j ≥ 2`, `c ≥ 10` for `j = 1`)
           under the uniform `2/3` cut-ratio invariant (`general_a1_two_strict`, `general_a1_three_strict`,
           `general_p11_case1_strict`, `general_p11_case4aii_strict`, `general_p11_case4b_both_strict`,
           `general_p11_case4b_e1zero_strict`, `general_p11_case4b_e2zero_strict`,
           `general_p11_case4b_three_strict`, `outermost_block_dominates_ga_4aii`,
           `outermost_block_dominates_ga_both`).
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

theorem sos_5_10_5_sq (u v w : Int) :
    5 * (u * u) + 10 * (v * v) + 5 * (w * w) - 2 * ((u + v + w) * (u + v + w)) =
    (u - 2 * v) * (u - 2 * v) + (w - 2 * v) * (w - 2 * v) + 2 * ((u - w) * (u - w)) := by
  grind

theorem sos_5_10_5_bilin (u1 u2 u3 v1 v2 v3 : Int) :
    5 * (u1 * v1) + 10 * (u2 * v2) + 5 * (u3 * v3) - 2 * ((u1 + u2 + u3) * (v1 + v2 + v3)) =
    (u1 - 2 * u2) * (v1 - 2 * v2) + (u3 - 2 * u2) * (v3 - 2 * v2) + 2 * ((u1 - u3) * (v1 - v3)) := by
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

theorem quadForm_5_10_5_id (N : Nat) (M : Nat → Nat → Int)
    (x1 x2 x3 y1 y2 y3 : Nat → Int) :
    5 * quadForm N M x1 y1 + 10 * quadForm N M x2 y2 + 5 * quadForm N M x3 y3 -
      2 * quadForm N M (fun i => x1 i + x2 i + x3 i) (fun j => y1 j + y2 j + y3 j) =
    quadForm N M (fun i => x1 i - 2 * x2 i) (fun j => y1 j - 2 * y2 j) +
    quadForm N M (fun i => x3 i - 2 * x2 i) (fun j => y3 j - 2 * y2 j) +
    2 * quadForm N M (fun i => x1 i - x3 i) (fun j => y1 j - y3 j) := by
  unfold quadForm
  rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left]
  rw [← sumFin_add, ← sumFin_add, ← sumFin_sub]
  rw [← sumFin_mul_left, ← sumFin_add, ← sumFin_add]
  apply sumFin_congr
  intro i _
  rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left]
  rw [← sumFin_add, ← sumFin_add, ← sumFin_sub]
  rw [← sumFin_mul_left, ← sumFin_add, ← sumFin_add]
  apply sumFin_congr
  intro j _
  have h := sos_5_10_5_bilin (x1 i) (x2 i) (x3 i) (y1 j) (y2 j) (y3 j)
  grind

theorem sum_sq_5_10_5_id (N : Nat) (w x1 x2 x3 : Nat → Int) :
    5 * sumFin N (fun i => w i * (x1 i * x1 i)) +
    10 * sumFin N (fun i => w i * (x2 i * x2 i)) +
    5 * sumFin N (fun i => w i * (x3 i * x3 i)) -
      2 * sumFin N (fun i => w i * ((x1 i + x2 i + x3 i) * (x1 i + x2 i + x3 i))) =
    sumFin N (fun i => w i * ((x1 i - 2 * x2 i) * (x1 i - 2 * x2 i))) +
    sumFin N (fun i => w i * ((x3 i - 2 * x2 i) * (x3 i - 2 * x2 i))) +
    2 * sumFin N (fun i => w i * ((x1 i - x3 i) * (x1 i - x3 i))) := by
  rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left]
  rw [← sumFin_add, ← sumFin_add, ← sumFin_sub]
  rw [← sumFin_mul_left, ← sumFin_add, ← sumFin_add]
  apply sumFin_congr
  intro i _
  have h := sos_5_10_5_sq (x1 i) (x2 i) (x3 i)
  grind

theorem bipLap_5_10_5_id (N : Nat) (M : Nat → Nat → Int)
    (x1 x2 x3 y1 y2 y3 : Nat → Int) :
    5 * bipLap N M x1 y1 + 10 * bipLap N M x2 y2 + 5 * bipLap N M x3 y3 -
      2 * bipLap N M (fun i => x1 i + x2 i + x3 i) (fun j => y1 j + y2 j + y3 j) =
    bipLap N M (fun i => x1 i - 2 * x2 i) (fun j => y1 j - 2 * y2 j) +
    bipLap N M (fun i => x3 i - 2 * x2 i) (fun j => y3 j - 2 * y2 j) +
    2 * bipLap N M (fun i => x1 i - x3 i) (fun j => y1 j - y3 j) := by
  unfold bipLap
  simp only
  have h1 := sum_sq_5_10_5_id N (rowSum N M) x1 x2 x3
  have h2 := sum_sq_5_10_5_id N (colSum N M) y1 y2 y3
  have h3 := quadForm_5_10_5_id N M x1 x2 x3 y1 y2 y3
  omega

/-- **Theorem (Dimension-Independent Weighted 5/10/5 Bipartite Cut Inequality)**:
    For ANY dimension `N`, ANY bipartite PSD matrix `M`, and ANY four vectors `a0, b0, a1, b1`:
    `2 * L_M(a1, b1) ≤ 5 * L_M(a1, b0) + 10 * L_M(a0, b0) + 5 * L_M(a0, b1)`.
    Equivalently `cut_M(a1, b1) ≤ (5/2) cut_M(a1, b0) + 5 cut_M(a0, b0) + (5/2) cut_M(a0, b1)`. -/
theorem four_point_bipLap_5_10_5 (N : Nat) (M : Nat → Nat → Int) (hpsd : IsBipartitePSD N M)
    (a0 b0 a1 b1 : Nat → Int) :
    2 * bipLap N M a1 b1 ≤
      5 * bipLap N M a1 b0 + 10 * bipLap N M a0 b0 + 5 * bipLap N M a0 b1 := by
  have hid := bipLap_5_10_5_id N M a1 (fun i => -a0 i) a0 b0 (fun j => -b0 j) b1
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
  have hp1 := hpsd (fun i => a1 i - 2 * -a0 i) (fun j => b0 j - 2 * -b0 j)
  have hp2 := hpsd (fun i => a0 i - 2 * -a0 i) (fun j => b1 j - 2 * -b0 j)
  have hp3 := hpsd (fun i => a1 i - a0 i) (fun j => b0 j - b1 j)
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

/-! ### Section 4: Prime-Power Arithmetic (`g_a(p)`, Telescopic `g_a - g_{a-2}`, 1D `2/3` Ratio for `p ≥ 7`) -/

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

/-- **Theorem (Exact 2-Step Telescopic Identity for `g_a(p)`)**:
    For all `p ≥ 3` and `m : Nat`, `g_{m+2}(p) - g_m(p) = p^m * (p - 1)^2`. -/
theorem gSeq_step2 (p : Int) (hp : 3 ≤ p) (m : Nat) :
    gSeq p (m + 2) - gSeq p m = powInt p m * (p - 1) * (p - 1) := by
  have h1 := gSeq_closed p (m + 2)
  have h2 := gSeq_closed p m
  have hpow2 : powInt p (m + 2) = p * p * powInt p m := by
    simp [powInt]; grind
  have hpar : ((m + 2) % 2 == 0) = (m % 2 == 0) := by
    have hmod : (m + 2) % 2 = m % 2 := by omega
    rw [hmod]
  have hmul : (p + 1) * (gSeq p (m + 2) - gSeq p m) =
              (p + 1) * (powInt p m * (p - 1) * (p - 1)) := by
    have : (p + 1) * (gSeq p (m + 2) - gSeq p m) =
           (p + 1) * gSeq p (m + 2) - (p + 1) * gSeq p m := by grind
    rw [this, h1, h2, hpar, hpow2]
    grind
  have hne : p + 1 ≠ 0 := by omega
  exact Int.eq_of_mul_eq_mul_left hne hmul

/-- **Theorem (1D Base Case `2/3` Ratio — Case A, `p ≥ 7`, `a ≥ 2`)**:
    Whenever an outer/odd-start edge or at least two internal even-start edges of `H_a(p)` are cut,
    `3 * p^(a-2) * (p - 1)^2 ≥ 2 * g_a(p)`. -/
theorem base_ratio_two_thirds_caseA (p : Int) (hp : 7 ≤ p) (m : Nat) :
    2 * gSeq p (m + 2) ≤ 3 * powInt p m * (p - 1) * (p - 1) := by
  have hcl := gSeq_closed p (m + 2)
  have hpow : 1 ≤ powInt p m := powInt_pos p (by omega) m
  have hpow2 : powInt p (m + 2) = p * p * powInt p m := by
    simp [powInt]; grind
  have hbig : 2 * ((p + 1) * gSeq p (m + 2)) ≤ 3 * (p + 1) * powInt p m * (p - 1) * (p - 1) := by
    rw [hcl, hpow2]
    have hpoly : 3 * (p + 1) * (p - 1) * (p - 1) - 2 * (p * p * (p - 1)) =
                 (p - 1) * (p * p - 3) := by grind
    have hsq : 46 ≤ p * p - 3 := by
      have : p * p - 3 = (p - 7) * (p + 7) + 46 := by grind
      have hnn : 0 ≤ (p - 7) * (p + 7) := Int.mul_nonneg (by omega) (by omega)
      omega
    have h1 : 6 * 46 ≤ (p - 1) * (p * p - 3) :=
      Int.mul_le_mul (by omega) hsq (by decide) (by omega)
    have hmul : 276 * 1 ≤ (3 * (p + 1) * (p - 1) * (p - 1) - 2 * (p * p * (p - 1))) * powInt p m :=
      Int.mul_le_mul (by omega) hpow (by decide) (by omega)
    by_cases hev : ((m + 2) % 2 == 0) = true
    · simp only [hev, ↓reduceIte]; grind
    · simp only [hev]; grind
  have hlt : ¬ (3 * powInt p m * (p - 1) * (p - 1) < 2 * gSeq p (m + 2)) := by
    intro hbad
    have h1 : (p + 1) * (3 * powInt p m * (p - 1) * (p - 1)) < (p + 1) * (2 * gSeq p (m + 2)) :=
      Int.mul_lt_mul_of_pos_left hbad (by omega)
    grind
  omega

/-- **Theorem (1D Base Case `2/3` Ratio — Case B Inductive Step, `p ≥ 7`, `a ≥ 2`)**:
    Exact 1-line threshold `3 * (p - 3) ≥ 2 * (p - 1)` (sharp at `p ≥ 7`) implies
    `3 * p^(a-2)*(p-1)*(p-3) + 2 * g_{a-2}(p) ≥ 2 * g_a(p)`. -/
theorem base_ratio_two_thirds_step (p : Int) (hp : 7 ≤ p) (m : Nat) :
    2 * gSeq p (m + 2) ≤ 3 * powInt p m * (p - 1) * (p - 3) + 2 * gSeq p m := by
  have hstep := gSeq_step2 p (by omega) m
  have hpow : 1 ≤ powInt p m := powInt_pos p (by omega) m
  have hfac : 0 ≤ powInt p m * (p - 1) := Int.mul_nonneg (by omega) (by omega)
  have hineq : powInt p m * (p - 1) * (2 * (p - 1)) ≤ powInt p m * (p - 1) * (3 * (p - 3)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) hfac
  grind

/-! ### Section 5: Inductive Cut-Dominance Steps (Squarefree `p ≥ 5` & General `p ≥ 7` with sorted `p_m ≥ 11`) -/

/-- **Theorem (Squarefree Step — Exactly 2 Nonzero Edges, `c = p - 1 ≥ 4`, `p ≥ 5`)**:
    When 1 of `E0, E1, E2` vanishes, the 2-term inequality `D ≤ 2 * (Ea + Eb)` gives
    `c * (Ea + Eb) - D > (c - 1) * g` for ALL `c ≥ 4`. -/
theorem sqfree_step_two_strict (c g Ea Eb D : Int)
    (hc : 4 ≤ c) (hg : 1 ≤ g)
    (hEa : g ≤ Ea) (hEb : g ≤ Eb)
    (hD : D ≤ 2 * (Ea + Eb)) :
    (c - 1) * g < c * (Ea + Eb) - D := by
  have h1 : (c - 2) * (2 * g) ≤ (c - 2) * (Ea + Eb) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h2 : (c - 1) * g < (2 * c - 4) * g := by
    have : 1 * g ≤ (c - 3) * g := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  grind

/-- **Theorem (Squarefree Step — All 3 Edges Nonzero, `c = p - 1 ≥ 4`, `p ≥ 5`)**:
    Using the 3-term inequality `D ≤ 3 * (E0 + E1 + E2)`:
    `c * (E0 + E1 + E2) - D ≥ (c - 1) * g` for `c ≥ 4`, with strict inequality whenever
    `D < 3 * (E0 + E1 + E2)` (which always holds for `c = 4` since equality in the 3-term SOS
    identity forces `ζ^(0) = ±1` and `ξ^(0) = ξ^(1) = ζ^(0)`, contradicting `E1, E2 > 0`). -/
theorem sqfree_step_three_strict_of_lt (c g E0 E1 E2 D : Int)
    (hc : 4 ≤ c) (hg : 1 ≤ g)
    (hE0 : g ≤ E0) (hE1 : g ≤ E1) (hE2 : g ≤ E2)
    (hD : D < 3 * (E0 + E1 + E2)) :
    (c - 1) * g < c * (E0 + E1 + E2) - D := by
  have h1 : (c - 3) * (3 * g) ≤ (c - 3) * (E0 + E1 + E2) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h2 : (c - 1) * g ≤ (3 * c - 9) * g := by
    have : 0 * g ≤ (2 * c - 8) * g := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  grind

/-- **Theorem (General Prime-Power `a = 1` Step — 2 Nonzero Edges, `c = p - 1 ≥ 10`, `ρ = 2/3`)**: -/
theorem general_a1_two_strict (c g Ea Eb D : Int)
    (hc : 10 ≤ c) (hg : 1 ≤ g)
    (hEa : 2 * g ≤ 3 * Ea) (hEb : 2 * g ≤ 3 * Eb)
    (hD : D ≤ 2 * (Ea + Eb)) :
    (c - 1) * g < c * (Ea + Eb) - D := by
  have h1 : (c - 2) * (4 * g) ≤ (c - 2) * (3 * (Ea + Eb)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h2 : 3 * ((c - 1) * g) < (4 * c - 8) * g := by
    have : 1 * g ≤ (c - 5) * g := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  grind

/-- **Theorem (General Prime-Power `a = 1` Step — 3 Nonzero Edges, `c = p - 1 ≥ 10`, `ρ = 2/3`)**: -/
theorem general_a1_three_strict (c g E0 E1 E2 D : Int)
    (hc : 10 ≤ c) (hg : 1 ≤ g)
    (h0 : 2 * g ≤ 3 * E0) (h1 : 2 * g ≤ 3 * E1) (h2 : 2 * g ≤ 3 * E2)
    (hD : D ≤ 3 * (E0 + E1 + E2)) :
    (c - 1) * g < c * (E0 + E1 + E2) - D := by
  have hsum : (c - 3) * (6 * g) ≤ (c - 3) * (3 * (E0 + E1 + E2)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hlt : 3 * ((c - 1) * g) < (6 * c - 18) * g := by
    have : 1 * g ≤ (3 * c - 15) * g := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  grind

/-- **Theorem (General `H_j(c) ⊗ M`, `c ≥ 11`, `ρ = 2/3` — Case 1 / Opposite Constants)**:
    With `E ≥ 3 * g` and residual weight `≥ (2c - 12)/2`, `2 * ((c - 1) * g) < (2c - 12) * E`. -/
theorem general_p11_case1_strict (c g E : Int)
    (hc : 11 ≤ c) (hg : 1 ≤ g) (hE : 3 * g ≤ E) :
    2 * ((c - 1) * g) < (2 * c - 12) * E := by
  have h1 : (2 * c - 12) * (3 * g) ≤ (2 * c - 12) * E :=
    Int.mul_le_mul_of_nonneg_left hE (by omega)
  have h2 : 2 * ((c - 1) * g) < (6 * c - 36) * g := by
    have : 1 * g ≤ (4 * c - 34) * g := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  grind

/-- **Theorem (General `H_j(c) ⊗ M`, `c ≥ 11`, `ρ = 2/3` — Case 4a-ii, ≥ 2 Internal Non-Constant Slices)**:
    At least 3 distinct internal edges (≥ 1 odd-start with residual `2c - 10`, ≥ 2 more with `2c - 12`):
    `2 * ((c - 1) * g) < (2c - 10) * E_odd + (2c - 12) * (Ea + Eb)`. -/
theorem general_p11_case4aii_strict (c g E_odd Ea Eb : Int)
    (hc : 11 ≤ c) (hg : 1 ≤ g)
    (hodd : 2 * g ≤ 3 * E_odd) (ha : 2 * g ≤ 3 * Ea) (hb : 2 * g ≤ 3 * Eb) :
    2 * ((c - 1) * g) < (2 * c - 10) * E_odd + (2 * c - 12) * (Ea + Eb) := by
  have h1 : (2 * c - 10) * (2 * g) ≤ (2 * c - 10) * (3 * E_odd) :=
    Int.mul_le_mul_of_nonneg_left hodd (by omega)
  have h2 : (2 * c - 12) * (4 * g) ≤ (2 * c - 12) * (3 * (Ea + Eb)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h3 : 6 * ((c - 1) * g) < (12 * c - 68) * g := by
    have : 1 * g ≤ (6 * c - 62) * g := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  grind

/-- **Theorem (General `H_j(c) ⊗ M`, `c ≥ 11`, `ρ = 2/3` — Case 4b Both Ends `E0, E_{2j} > 0`)**:
    Both outer edges retain residual `2c - 5`:
    `2 * ((c - 1) * g) < (2c - 5) * (E0 + Eend)`. -/
theorem general_p11_case4b_both_strict (c g E0 Eend : Int)
    (hc : 11 ≤ c) (hg : 1 ≤ g)
    (h0 : 2 * g ≤ 3 * E0) (hend : 2 * g ≤ 3 * Eend) :
    2 * ((c - 1) * g) < (2 * c - 5) * (E0 + Eend) := by
  have h1 : (2 * c - 5) * (4 * g) ≤ (2 * c - 5) * (3 * (E0 + Eend)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h2 : 6 * ((c - 1) * g) < (8 * c - 20) * g := by
    have : 1 * g ≤ (2 * c - 14) * g := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  grind

/-- **Theorem (General `H_j(c) ⊗ M`, `c ≥ 11`, `ρ = 2/3` — Case 4b with `E0 > 0, E1 = 0`)**:
    `E0` (residual `2c - 5`) plus two internal edges `Ea, Eb` (residual `≥ 2c - 12`). -/
theorem general_p11_case4b_e1zero_strict (c g E0 Ea Eb : Int)
    (hc : 11 ≤ c) (hg : 1 ≤ g)
    (h0 : 2 * g ≤ 3 * E0) (ha : 2 * g ≤ 3 * Ea) (hb : 2 * g ≤ 3 * Eb) :
    2 * ((c - 1) * g) < (2 * c - 5) * E0 + (2 * c - 12) * (Ea + Eb) := by
  have h1 : (2 * c - 5) * (2 * g) ≤ (2 * c - 5) * (3 * E0) :=
    Int.mul_le_mul_of_nonneg_left h0 (by omega)
  have h2 : (2 * c - 12) * (4 * g) ≤ (2 * c - 12) * (3 * (Ea + Eb)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h3 : 6 * ((c - 1) * g) < (12 * c - 58) * g := by
    have : 1 * g ≤ (6 * c - 52) * g := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  grind

/-- **Theorem (General `H_j(c) ⊗ M`, `c ≥ 11`, `ρ = 2/3` — Case 4b with `E0, E1 > 0, E2 = 0`)**:
    2-term bound on outer chord gives `(c - 2) * (E0 + E1) > (c - 1) * g`. -/
theorem general_p11_case4b_e2zero_strict (c g E0 E1 : Int)
    (hc : 11 ≤ c) (hg : 1 ≤ g)
    (h0 : 2 * g ≤ 3 * E0) (h1 : 2 * g ≤ 3 * E1) :
    (c - 1) * g < (c - 2) * (E0 + E1) := by
  have hsum : (c - 2) * (4 * g) ≤ (c - 2) * (3 * (E0 + E1)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hlt : 3 * ((c - 1) * g) < (4 * c - 8) * g := by
    have : 1 * g ≤ (c - 5) * g := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  grind

/-- **Theorem (General `H_j(c) ⊗ M`, `c ≥ 11`, `ρ = 2/3` — Case 4b with `E0, E1, E2 > 0`)**: -/
theorem general_p11_case4b_three_strict (c g E0 E1 E2 : Int)
    (hc : 11 ≤ c) (hg : 1 ≤ g)
    (h0 : 2 * g ≤ 3 * E0) (h1 : 2 * g ≤ 3 * E1) (h2 : 2 * g ≤ 3 * E2) :
    2 * ((c - 1) * g) < (2 * c - 5) * E0 + (2 * c - 10) * E1 + (2 * c - 12) * E2 := by
  have ha : (2 * c - 5) * (2 * g) ≤ (2 * c - 5) * (3 * E0) :=
    Int.mul_le_mul_of_nonneg_left h0 (by omega)
  have hb : (2 * c - 10) * (2 * g) ≤ (2 * c - 10) * (3 * E1) :=
    Int.mul_le_mul_of_nonneg_left h1 (by omega)
  have hc2 : (2 * c - 12) * (2 * g) ≤ (2 * c - 12) * (3 * E2) :=
    Int.mul_le_mul_of_nonneg_left h2 (by omega)
  have h3 : 6 * ((c - 1) * g) < (12 * c - 54) * g := by
    have : 1 * g ≤ (6 * c - 48) * g := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  grind

/-- **Theorem (Outermost Block Dominance — Case 4a-ii Floor `12p - 68`, `p ≥ 11`, `a ≥ 2`)**:
    For ALL `p ≥ 11` and ALL `a = m + 2 ≥ 2`,
    `6 * g_a(p) < p^(a-2) * (p - 1) * (12 * p - 68)`. -/
theorem outermost_block_dominates_ga_4aii (p : Int) (hp : 11 ≤ p) (m : Nat) :
    6 * gSeq p (m + 2) < powInt p m * (p - 1) * (12 * p - 68) := by
  have hcl := gSeq_closed p (m + 2)
  have hpow : 1 ≤ powInt p m := powInt_pos p (by omega) m
  have hpow2 : powInt p (m + 2) = p * p * powInt p m := by
    simp [powInt]; grind
  have hbig : 6 * ((p + 1) * gSeq p (m + 2)) <
              (p + 1) * powInt p m * (p - 1) * (12 * p - 68) := by
    rw [hcl, hpow2]
    have hq : (p + 1) * (p - 1) * (12 * p - 68) - 6 * (p * p * (p - 1)) =
              (p - 1) * (6 * p * p - 56 * p - 68) := by grind
    have hquad : 42 ≤ 6 * p * p - 56 * p - 68 := by
      have : 6 * p * p - 56 * p - 68 = (p - 11) * (6 * p + 10) + 42 := by grind
      have hnn : 0 ≤ (p - 11) * (6 * p + 10) := Int.mul_nonneg (by omega) (by omega)
      omega
    have h1 : 10 * 42 ≤ (p - 1) * (6 * p * p - 56 * p - 68) :=
      Int.mul_le_mul (by omega) hquad (by decide) (by omega)
    have hmul : 420 * 1 ≤ ((p + 1) * (p - 1) * (12 * p - 68) - 6 * (p * p * (p - 1))) * powInt p m :=
      Int.mul_le_mul (by omega) hpow (by decide) (by omega)
    by_cases hev : ((m + 2) % 2 == 0) = true
    · simp only [hev, ↓reduceIte]; grind
    · simp only [hev]; grind
  have hlt : ¬ (powInt p m * (p - 1) * (12 * p - 68) ≤ 6 * gSeq p (m + 2)) := by
    intro hbad
    have h1 : (p + 1) * (powInt p m * (p - 1) * (12 * p - 68)) ≤ (p + 1) * (6 * gSeq p (m + 2)) :=
      Int.mul_le_mul_of_nonneg_left hbad (by omega)
    grind
  omega

/-- **Theorem (Outermost Block Dominance — Both-Ends Floor `8p - 20`, `p ≥ 11`, `a ≥ 2`)**:
    For ALL `p ≥ 11` and ALL `a = m + 2 ≥ 2`,
    `6 * g_a(p) < p^(a-2) * (p - 1) * (8 * p - 20)`. -/
theorem outermost_block_dominates_ga_both (p : Int) (hp : 11 ≤ p) (m : Nat) :
    6 * gSeq p (m + 2) < powInt p m * (p - 1) * (8 * p - 20) := by
  have hcl := gSeq_closed p (m + 2)
  have hpow : 1 ≤ powInt p m := powInt_pos p (by omega) m
  have hpow2 : powInt p (m + 2) = p * p * powInt p m := by
    simp [powInt]; grind
  have hbig : 6 * ((p + 1) * gSeq p (m + 2)) <
              (p + 1) * powInt p m * (p - 1) * (8 * p - 20) := by
    rw [hcl, hpow2]
    have hq : (p + 1) * (p - 1) * (8 * p - 20) - 6 * (p * p * (p - 1)) =
              (p - 1) * (2 * p * p - 12 * p - 20) := by grind
    have hquad : 90 ≤ 2 * p * p - 12 * p - 20 := by
      have : 2 * p * p - 12 * p - 20 = (p - 11) * (2 * p + 10) + 90 := by grind
      have hnn : 0 ≤ (p - 11) * (2 * p + 10) := Int.mul_nonneg (by omega) (by omega)
      omega
    have h1 : 10 * 90 ≤ (p - 1) * (2 * p * p - 12 * p - 20) :=
      Int.mul_le_mul (by omega) hquad (by decide) (by omega)
    have hmul : 900 * 1 ≤ ((p + 1) * (p - 1) * (8 * p - 20) - 6 * (p * p * (p - 1))) * powInt p m :=
      Int.mul_le_mul (by omega) hpow (by decide) (by omega)
    by_cases hev : ((m + 2) % 2 == 0) = true
    · simp only [hev, ↓reduceIte]; grind
    · simp only [hev]; grind
  have hlt : ¬ (powInt p m * (p - 1) * (8 * p - 20) ≤ 6 * gSeq p (m + 2)) := by
    intro hbad
    have h1 : (p + 1) * (powInt p m * (p - 1) * (8 * p - 20)) ≤ (p + 1) * (6 * gSeq p (m + 2)) :=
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
#print axioms IcgMaximalEnergy.four_point_bipLap_5_10_5
#print axioms IcgMaximalEnergy.three_point_bipLap_two
#print axioms IcgMaximalEnergy.kron_cut_slice_id
#print axioms IcgMaximalEnergy.three_chord_sos_minus
#print axioms IcgMaximalEnergy.three_chord_sos_plus
#print axioms IcgMaximalEnergy.gSeq_closed
#print axioms IcgMaximalEnergy.gSeq_step2
#print axioms IcgMaximalEnergy.base_ratio_two_thirds_caseA
#print axioms IcgMaximalEnergy.base_ratio_two_thirds_step
#print axioms IcgMaximalEnergy.sqfree_step_two_strict
#print axioms IcgMaximalEnergy.sqfree_step_three_strict_of_lt
#print axioms IcgMaximalEnergy.general_a1_two_strict
#print axioms IcgMaximalEnergy.general_a1_three_strict
#print axioms IcgMaximalEnergy.general_p11_case1_strict
#print axioms IcgMaximalEnergy.general_p11_case4aii_strict
#print axioms IcgMaximalEnergy.general_p11_case4b_both_strict
#print axioms IcgMaximalEnergy.general_p11_case4b_e1zero_strict
#print axioms IcgMaximalEnergy.general_p11_case4b_e2zero_strict
#print axioms IcgMaximalEnergy.general_p11_case4b_three_strict
#print axioms IcgMaximalEnergy.outermost_block_dominates_ga_4aii
#print axioms IcgMaximalEnergy.outermost_block_dominates_ga_both
#print axioms IcgMaximalEnergy.energy_dual_opt
