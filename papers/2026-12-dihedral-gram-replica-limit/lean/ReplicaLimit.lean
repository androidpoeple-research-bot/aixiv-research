import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# SEED-08 N2: Analytic `m → 1` Replica Limit, Monotonicity, Dimensional Bounds & Tensor Additivity
Hybrid Tier A/B/C formalization (`Lean 4.37.1`, targeted Mathlib leaf import, zero umbrella imports).
-/

open scoped BigOperators
open Filter Topology Real

namespace DihedralGramReplicaLimit

/-- Shannon / von Neumann entropy of a finite nonnegative weight vector (nats). -/
noncomputable def shannonEntropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  - ∑ i : ι, p i * Real.log (p i)

/-- Unnormalized Rényi-m trace power `Z(p, m) = ∑ i, (p i) ^ m`. -/
noncomputable def renyiTrace {ι : Type*} [Fintype ι] (p : ι → ℝ) (m : ℝ) : ℝ :=
  ∑ i : ι, (p i) ^ m

/-- Normalized Rényi-m entropy `R_m(p) = (1 / (1 - m)) * log (∑ i, (p i) ^ m)`. -/
noncomputable def renyiEntropy {ι : Type*} [Fintype ι] (p : ι → ℝ) (m : ℝ) : ℝ :=
  Real.log (renyiTrace p m) / (1 - m)

/-- Dihedral-Gram multi-entropy `S^DG = (1 / 2^(q-2)) * H(p)` for `q` parties. -/
noncomputable def dihedralGramEntropy {ι : Type*} [Fintype ι] (q : ℕ) (p : ι → ℝ) : ℝ :=
  shannonEntropy p / (2 : ℝ) ^ (q - 2)

/-- Rényi-m dihedral-Gram multi-entropy `S_m^DG = (1 / 2^(q-2)) * R_m(p)` for `q` parties. -/
noncomputable def dihedralGramRenyi {ι : Type*} [Fintype ι] (q : ℕ) (p : ι → ℝ) (m : ℝ) : ℝ :=
  renyiEntropy p m / (2 : ℝ) ^ (q - 2)

/-- Exact derivative of `m ↦ a ^ m` at `m = 1` for `a ≥ 0` (handling `a = 0` via `0 * log 0 = 0`). -/
lemma hasDerivAt_rpow_one {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt (fun m : ℝ => a ^ m) (a * Real.log a) 1 := by
  rcases ha.eq_or_lt with rfl | hpos
  · simp only [zero_mul]
    have hconst : (fun m : ℝ => (0 : ℝ) ^ m) =ᶠ[𝓝 (1 : ℝ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with m hm
      exact Real.zero_rpow (ne_of_gt hm)
    exact (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hconst
  · have h := (hasDerivAt_id (1 : ℝ)).const_rpow hpos
    simpa [Real.rpow_one, mul_comm] using h

/-- Derivative of `m ↦ ∑ i, (p i) ^ m` at `m = 1` equals `-shannonEntropy p`. -/
lemma hasDerivAt_renyiTrace_one {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    HasDerivAt (renyiTrace p) (-shannonEntropy p) 1 := by
  unfold renyiTrace shannonEntropy
  rw [neg_neg]
  exact HasDerivAt.fun_sum fun i _ => hasDerivAt_rpow_one (hp i)

/-- `renyiTrace p 1 = 1` for any probability distribution `p`. -/
lemma renyiTrace_one {ι : Type*} [Fintype ι] (p : ι → ℝ) (hsum : ∑ i : ι, p i = 1) :
    renyiTrace p 1 = 1 := by
  unfold renyiTrace
  simp only [Real.rpow_one]
  exact hsum

/-- `renyiTrace p m > 0` for any probability distribution `p` and real `m`. -/
lemma renyiTrace_pos {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : ι, p i = 1) (m : ℝ) :
    0 < renyiTrace p m := by
  have hex : ∃ i : ι, 0 < p i := by
    by_contra h
    push Not at h
    have hzero : ∀ i : ι, p i = 0 := fun i => le_antisymm (h i) (hp i)
    have : ∑ i : ι, p i = 0 := Finset.sum_eq_zero fun i _ => hzero i
    linarith
  rcases hex with ⟨i0, hi0⟩
  unfold renyiTrace
  exact Finset.sum_pos' (fun i _ => Real.rpow_nonneg (hp i) m)
    ⟨i0, Finset.mem_univ i0, Real.rpow_pos_of_pos hi0 m⟩

/-- Derivative of `m ↦ log (renyiTrace p m)` at `m = 1` equals `-shannonEntropy p`. -/
lemma hasDerivAt_log_renyiTrace_one {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : ι, p i = 1) :
    HasDerivAt (fun m : ℝ => Real.log (renyiTrace p m)) (-shannonEntropy p) 1 := by
  have htr : HasDerivAt (renyiTrace p) (-shannonEntropy p) 1 := hasDerivAt_renyiTrace_one p hp
  have h1 : renyiTrace p 1 ≠ 0 := by rw [renyiTrace_one p hsum]; norm_num
  have hlog := htr.log h1
  simpa [renyiTrace_one p hsum] using hlog

/-- **Theorem 1(a) (Analytic `m → 1` Replica Limit)**:
For any finite probability distribution `p`, `lim_{m → 1, m ≠ 1} R_m(p) = H(p)`. -/
theorem tendsto_renyiEntropy_one {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : ι, p i = 1) :
    Tendsto (renyiEntropy p) (𝓝[≠] (1 : ℝ)) (𝓝 (shannonEntropy p)) := by
  have hslope := (hasDerivAt_log_renyiTrace_one p hp hsum).tendsto_slope
  have hneg : Tendsto (fun m : ℝ => -slope (fun x => Real.log (renyiTrace p x)) 1 m)
      (𝓝[≠] (1 : ℝ)) (𝓝 (shannonEntropy p)) := by
    simpa using hslope.neg
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  simp only [slope_def_field, renyiTrace_one p hsum, Real.log_one, sub_zero, renyiEntropy]
  have hne : m - 1 ≠ 0 := sub_ne_zero.mpr hm
  have hne' : 1 - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
  field_simp [hne, hne']
  ring

/-- **Corollary 1(a') (Analytic `m → 1` Replica Limit for `S_m^DG`)**: -/
theorem tendsto_dihedralGramRenyi_one {ι : Type*} [Fintype ι] (q : ℕ) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : ι, p i = 1) :
    Tendsto (dihedralGramRenyi q p) (𝓝[≠] (1 : ℝ)) (𝓝 (dihedralGramEntropy q p)) := by
  unfold dihedralGramRenyi dihedralGramEntropy
  exact (tendsto_renyiEntropy_one p hp hsum).div_const _

/-- **Theorem 1(b) (Non-negativity of Shannon / Dihedral-Gram Entropy)**: -/
theorem shannonEntropy_nonneg {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : ι, p i = 1) :
    0 ≤ shannonEntropy p := by
  unfold shannonEntropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun i _ => ?_
  have hle : p i ≤ 1 := by
    calc p i ≤ ∑ j : ι, p j := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    _ = 1 := hsum
  rcases (hp i).eq_or_lt with h0 | hpos
  · simp [← h0]
  · exact mul_nonpos_of_nonneg_of_nonpos (hp i) (Real.log_nonpos (hp i) hle)

theorem dihedralGramEntropy_nonneg {ι : Type*} [Fintype ι] (q : ℕ) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : ι, p i = 1) :
    0 ≤ dihedralGramEntropy q p := by
  unfold dihedralGramEntropy
  exact div_nonneg (shannonEntropy_nonneg p hp hsum) (by positivity)

/-- **Theorem 1(c) (Exact Tensor-Product Additivity)**: -/
theorem shannonEntropy_tensor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hsp : ∑ i : ι, p i = 1) (hsq : ∑ j : κ, q j = 1) :
    shannonEntropy (fun x : ι × κ => p x.1 * q x.2) =
      shannonEntropy p + shannonEntropy q := by
  unfold shannonEntropy
  rw [← neg_add, Fintype.sum_prod_type]
  congr 1
  have hterm : ∀ i : ι, ∀ j : κ,
      p i * q j * Real.log (p i * q j) =
        (p i * Real.log (p i)) * q j + p i * (q j * Real.log (q j)) := by
    intro i j
    rcases (hp i).eq_or_lt with hpi | hpi
    · simp [← hpi]
    · rcases (hq j).eq_or_lt with hqj | hqj
      · simp [← hqj]
      · rw [Real.log_mul (ne_of_gt hpi) (ne_of_gt hqj)]
        ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsp, hsq,
    mul_one, one_mul]

theorem dihedralGramEntropy_tensor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q_parties : ℕ) (p : ι → ℝ) (r : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ j, 0 ≤ r j)
    (hsp : ∑ i : ι, p i = 1) (hsr : ∑ j : κ, r j = 1) :
    dihedralGramEntropy q_parties (fun x : ι × κ => p x.1 * r x.2) =
      dihedralGramEntropy q_parties p + dihedralGramEntropy q_parties r := by
  unfold dihedralGramEntropy
  rw [shannonEntropy_tensor p r hp hr hsp hsr, add_div]

/-- **Theorem 1(d) (Sharp Dimensional Upper Bound)**:
`shannonEntropy p ≤ log (Fintype.card ι)`, and when `card ι ≤ d ^ (2^(q-2))`,
`dihedralGramEntropy q p ≤ log d`. -/
theorem shannonEntropy_le_log_card {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : ι, p i = 1) :
    shannonEntropy p ≤ Real.log (Fintype.card ι : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i : ι, - (p i * Real.log (p i)) - p i * Real.log (Fintype.card ι : ℝ)
      ≤ 1 / (Fintype.card ι : ℝ) - p i := by
    intro i
    rcases (hp i).eq_or_lt with h0 | hpos
    · rw [← h0]; simp only [zero_mul, neg_zero, sub_zero]
      exact le_of_lt (one_div_pos.mpr hcard_pos)
    · have hprod_pos : 0 < (Fintype.card ι : ℝ) * p i := mul_pos hcard_pos hpos
      have hlog_le := Real.log_le_sub_one_of_pos (one_div_pos.mpr hprod_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog_le (hp i)
      have hlhs : p i * Real.log (1 / ((Fintype.card ι : ℝ) * p i)) =
          -(p i * Real.log (p i)) - p i * Real.log (Fintype.card ι : ℝ) := by
        rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt hcard_pos) (ne_of_gt hpos)]
        ring
      have hrhs : p i * (1 / ((Fintype.card ι : ℝ) * p i) - 1) =
          1 / (Fintype.card ι : ℝ) - p i := by
        field_simp [ne_of_gt hcard_pos, ne_of_gt hpos]
      linarith
  have hsum_ineq : ∑ i : ι, (-(p i * Real.log (p i)) - p i * Real.log (Fintype.card ι : ℝ))
      ≤ ∑ i : ι, (1 / (Fintype.card ι : ℝ) - p i) :=
    Finset.sum_le_sum fun i _ => hterm i
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum, one_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_ineq
  have hcancel : (Fintype.card ι : ℝ) * (1 / (Fintype.card ι : ℝ)) = 1 := by
    field_simp [ne_of_gt hcard_pos]
  unfold shannonEntropy
  linarith

theorem dihedralGramEntropy_le_log_dim {ι : Type*} [Fintype ι] [Nonempty ι]
    (q d : ℕ) (hcard : Fintype.card ι ≤ d ^ (2 ^ (q - 2)))
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : ι, p i = 1) :
    dihedralGramEntropy q p ≤ Real.log (d : ℝ) := by
  unfold dihedralGramEntropy
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (q - 2) := by positivity
  rw [div_le_iff₀ h2pos]
  have hcard_le : (Fintype.card ι : ℝ) ≤ (d : ℝ) ^ (2 ^ (q - 2)) := by
    exact_mod_cast hcard
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (Fintype.card ι : ℝ) ≤ Real.log ((d : ℝ) ^ (2 ^ (q - 2))) :=
    Real.log_le_log hcard_pos hcard_le
  rw [Real.log_pow] at hlog
  have hnat : ((2 ^ (q - 2) : ℕ) : ℝ) = (2 : ℝ) ^ (q - 2) := by push_cast; rfl
  rw [hnat] at hlog
  have hsh := shannonEntropy_le_log_card p hp hsum
  linarith

/-- Key Gibbs/Jensen bridge for all `m > 0`:
`-(m - 1) * shannonEntropy p ≤ log (renyiTrace p m)`. -/
lemma gibbs_renyi_bridge {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : ι, p i = 1) {m : ℝ} (hm : 0 < m) :
    -(m - 1) * shannonEntropy p ≤ Real.log (renyiTrace p m) := by
  set Z := renyiTrace p m
  have hZpos : 0 < Z := renyiTrace_pos p hp hsum m
  have hterm : ∀ i : ι,
      (m - 1) * (p i * Real.log (p i)) - p i * Real.log Z ≤ (p i) ^ m * Z⁻¹ - p i := by
    intro i
    rcases (hp i).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (ne_of_gt hm)]
      simp
    · have hpow_pos : 0 < (p i) ^ (m - 1) := Real.rpow_pos_of_pos hpos (m - 1)
      have hlog_le := Real.log_le_sub_one_of_pos (div_pos hpow_pos hZpos)
      have hmul := mul_le_mul_of_nonneg_left hlog_le (hp i)
      have hlhs : p i * Real.log ((p i) ^ (m - 1) / Z) =
          (m - 1) * (p i * Real.log (p i)) - p i * Real.log Z := by
        rw [Real.log_div (ne_of_gt hpow_pos) (ne_of_gt hZpos), Real.log_rpow hpos]
        ring
      have hpow_mul : p i * (p i) ^ (m - 1) = (p i) ^ m := by
        calc p i * (p i) ^ (m - 1)
            = (p i) ^ (1 : ℝ) * (p i) ^ (m - 1) := by rw [Real.rpow_one]
          _ = (p i) ^ (1 + (m - 1)) := (Real.rpow_add hpos 1 (m - 1)).symm
          _ = (p i) ^ m := by ring_nf
      have hrhs : p i * ((p i) ^ (m - 1) / Z - 1) = (p i) ^ m * Z⁻¹ - p i := by
        rw [div_eq_mul_inv, mul_sub, ← mul_assoc, hpow_mul, mul_one]
      linarith
  have hsum_ineq :
      ∑ i : ι, ((m - 1) * (p i * Real.log (p i)) - p i * Real.log Z)
        ≤ ∑ i : ι, ((p i) ^ m * Z⁻¹ - p i) :=
    Finset.sum_le_sum fun i _ => hterm i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul] at hsum_ineq
  have hZdiv : (∑ i : ι, (p i) ^ m) * Z⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hZpos)
  rw [hZdiv, sub_self] at hsum_ineq
  unfold shannonEntropy
  linarith

/-- **Theorem 1(e) (Replica Monotonicity for `m > 1`)**:
For every `m > 1`, `R_m(p) ≤ H(p)` (and hence `S_m^DG ≤ S^DG`). -/
theorem renyiEntropy_le_shannonEntropy {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : ι, p i = 1) {m : ℝ} (hm : 1 < m) :
    renyiEntropy p m ≤ shannonEntropy p := by
  have hbridge := gibbs_renyi_bridge p hp hsum (by linarith)
  unfold renyiEntropy
  have hneg : 1 - m < 0 := by linarith
  rw [div_le_iff_of_neg hneg]
  linarith

theorem dihedralGramRenyi_le_dihedralGramEntropy {ι : Type*} [Fintype ι] (q : ℕ) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : ι, p i = 1) {m : ℝ} (hm : 1 < m) :
    dihedralGramRenyi q p m ≤ dihedralGramEntropy q p := by
  unfold dihedralGramRenyi dihedralGramEntropy
  exact div_le_div_of_nonneg_right (renyiEntropy_le_shannonEntropy p hp hsum hm) (by positivity)

/-- **Theorem 1(f) (Reverse Replica Monotonicity for `0 < m < 1`)**:
For every `0 < m < 1`, `H(p) ≤ R_m(p)`. -/
theorem shannonEntropy_le_renyiEntropy {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : ι, p i = 1) {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    shannonEntropy p ≤ renyiEntropy p m := by
  have hbridge := gibbs_renyi_bridge p hp hsum hm0
  unfold renyiEntropy
  have hpos : 0 < 1 - m := by linarith
  rw [le_div_iff₀ hpos]
  linarith

end DihedralGramReplicaLimit

#print axioms DihedralGramReplicaLimit.tendsto_renyiEntropy_one
#print axioms DihedralGramReplicaLimit.tendsto_dihedralGramRenyi_one
#print axioms DihedralGramReplicaLimit.shannonEntropy_nonneg
#print axioms DihedralGramReplicaLimit.dihedralGramEntropy_nonneg
#print axioms DihedralGramReplicaLimit.shannonEntropy_tensor
#print axioms DihedralGramReplicaLimit.dihedralGramEntropy_tensor
#print axioms DihedralGramReplicaLimit.shannonEntropy_le_log_card
#print axioms DihedralGramReplicaLimit.dihedralGramEntropy_le_log_dim
#print axioms DihedralGramReplicaLimit.renyiEntropy_le_shannonEntropy
#print axioms DihedralGramReplicaLimit.dihedralGramRenyi_le_dihedralGramEntropy
#print axioms DihedralGramReplicaLimit.shannonEntropy_le_renyiEntropy
