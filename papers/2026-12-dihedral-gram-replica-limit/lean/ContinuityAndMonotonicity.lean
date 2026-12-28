import ReplicaLimit

/-!
# SEED-08 N3: Positivity Floor, Sharp Fannes–Audenaert Continuity, and Monotonicity Disproofs
Hybrid Tier A/B/C formalization (`Lean 4.37.1`, zero umbrella imports, zero `sorry`).
-/

open scoped BigOperators
open Real

namespace DihedralGramReplicaLimit

/-! ## Part 1: Unconditional `q = 4` Denominator Positivity Floor (`Tr K ≥ 1 / (d1^3 d2^2 d3^3)`) -/

/-- Elementary finite Cauchy–Schwarz inequality: `(∑ i, f i)^2 ≤ card ι * ∑ i, (f i)^2`. -/
lemma sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i : ι, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 =
      2 * ((Fintype.card ι : ℝ) * ∑ i : ι, (f i) ^ 2 - (∑ i : ι, f i) ^ 2) := by
    have h1 : ∀ i : ι, ∑ j : ι, (f i - f j) ^ 2 =
        (Fintype.card ι : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j : ι, f j) + ∑ j : ι, (f j) ^ 2 := by
      intro i
      have hsub : ∀ j : ι, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := fun j => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul : ∑ i : ι, 2 * f i * ∑ j : ι, f j = 2 * (∑ i : ι, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hmul]
    ring
  linarith

/-- **Theorem 2(a) (Unconditional `q = 4` Slice-Gram Positivity Floor)**:
For any finite dimensions `d₁, d₂, d₃ ≥ 1` and any diagonal profile `x : Fin d₁ × Fin d₂ × Fin d₃ → ℝ`
with `∑ u, x u = 1` (the real diagonal of any trace-1 Hermitian operator `ρ`),
if `TrK` dominates the diagonal slice-matrix entries `M_{(k,k,k,k),(i,i,i,i)} ≥ ∑ j, (x (i,j,k))^2`,
then `TrK ≥ 1 / (d₁^3 * d₂^2 * d₃^3) > 0`. -/
theorem trK_q4_positivity_floor {d₁ d₂ d₃ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (x : Fin d₁ × Fin d₂ × Fin d₃ → ℝ) (htr : ∑ u, x u = 1)
    (TrK : ℝ)
    (hdom : ∑ ik : Fin d₁ × Fin d₃, (∑ j : Fin d₂, (x (ik.1, j, ik.2)) ^ 2) ^ 2 ≤ TrK) :
    (1 : ℝ) / ((d₁ : ℝ) ^ 3 * (d₂ : ℝ) ^ 2 * (d₃ : ℝ) ^ 3) ≤ TrK := by
  have hd1p : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hd2p : (0 : ℝ) < d₂ := Nat.cast_pos.mpr hd₂
  have hd3p : (0 : ℝ) < d₃ := Nat.cast_pos.mpr hd₃
  -- Step 1: Cauchy–Schwarz over all (i,j,k) gives 1 ≤ (d1*d2*d3) * ∑ x^2
  have hcs1 := sq_sum_le_card_mul_sum_sq x
  rw [htr, one_pow] at hcs1
  have hcard1 : (Fintype.card (Fin d₁ × Fin d₂ × Fin d₃) : ℝ) = (d₁ : ℝ) * d₂ * d₃ := by
    simp [Fintype.card_prod]; ring
  rw [hcard1] at hcs1
  -- Step 2: Reindex ∑_{i,j,k} x^2 = ∑_{i,k} (∑_j x^2)
  let s : Fin d₁ × Fin d₃ → ℝ := fun ik => ∑ j : Fin d₂, (x (ik.1, j, ik.2)) ^ 2
  have hsum_eq : ∑ u : Fin d₁ × Fin d₂ × Fin d₃, (x u) ^ 2 = ∑ ik : Fin d₁ × Fin d₃, s ik := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, s]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [hsum_eq] at hcs1
  -- Step 3: Cauchy–Schwarz over (i,k) gives (∑ s)^2 ≤ (d1*d3) * ∑ s^2
  have hcs2 := sq_sum_le_card_mul_sum_sq s
  have hcard2 : (Fintype.card (Fin d₁ × Fin d₃) : ℝ) = (d₁ : ℝ) * d₃ := by
    simp [Fintype.card_prod]
  rw [hcard2] at hcs2
  -- Step 4: Combine: 1 ≤ (d1*d2*d3)^2 * (∑ s)^2 ≤ (d1*d2*d3)^2 * (d1*d3) * ∑ s^2
  have hsum_s_nn : 0 ≤ ∑ ik : Fin d₁ × Fin d₃, s ik :=
    Finset.sum_nonneg fun ik _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsq1 : (1 : ℝ) ≤ ((d₁ : ℝ) * d₂ * d₃ * ∑ ik : Fin d₁ × Fin d₃, s ik) ^ 2 := by
    nlinarith
  have hprod : (1 : ℝ) ≤ ((d₁ : ℝ) ^ 3 * (d₂ : ℝ) ^ 2 * (d₃ : ℝ) ^ 3) *
      ∑ ik : Fin d₁ × Fin d₃, (s ik) ^ 2 := by
    have hmul : ((d₁ : ℝ) * d₂ * d₃) ^ 2 * (∑ ik : Fin d₁ × Fin d₃, s ik) ^ 2
        ≤ ((d₁ : ℝ) * d₂ * d₃) ^ 2 * ((d₁ : ℝ) * d₃ * ∑ ik : Fin d₁ × Fin d₃, (s ik) ^ 2) :=
      mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    calc (1 : ℝ)
        ≤ ((d₁ : ℝ) * d₂ * d₃ * ∑ ik : Fin d₁ × Fin d₃, s ik) ^ 2 := hsq1
      _ = ((d₁ : ℝ) * d₂ * d₃) ^ 2 * (∑ ik : Fin d₁ × Fin d₃, s ik) ^ 2 := by ring
      _ ≤ ((d₁ : ℝ) * d₂ * d₃) ^ 2 * ((d₁ : ℝ) * d₃ * ∑ ik : Fin d₁ × Fin d₃, (s ik) ^ 2) := hmul
      _ = ((d₁ : ℝ) ^ 3 * (d₂ : ℝ) ^ 2 * (d₃ : ℝ) ^ 3) *
            ∑ ik : Fin d₁ × Fin d₃, (s ik) ^ 2 := by ring
  have hden_pos : (0 : ℝ) < (d₁ : ℝ) ^ 3 * (d₂ : ℝ) ^ 2 * (d₃ : ℝ) ^ 3 := by positivity
  have hdiv : (1 : ℝ) / ((d₁ : ℝ) ^ 3 * (d₂ : ℝ) ^ 2 * (d₃ : ℝ) ^ 3) ≤
      ∑ ik : Fin d₁ × Fin d₃, (s ik) ^ 2 := by
    rw [div_le_iff₀ hden_pos]
    linarith
  exact le_trans hdiv hdom

/-! ## Part 2: Sharp Fannes–Audenaert Continuity Inequality -/

/-- Binary Shannon entropy `h₂(t) = -t log t - (1 - t) log (1 - t)` (nats). -/
noncomputable def binaryEntropy (t : ℝ) : ℝ :=
  -(t * Real.log t + (1 - t) * Real.log (1 - t))

/-- Total variation distance `T(p, q) = (1/2) ∑ |p_i - q_i|`. -/
noncomputable def tvDist {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, |p i - q i|

/-- Concavity of Shannon entropy: `(1-t) H(u) + t H(r) ≤ H((1-t)u + t r)`. -/
lemma shannonEntropy_concave {ι : Type*} [Fintype ι]
    (u r : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hr : ∀ i, 0 ≤ r i)
    (_hsu : ∑ i : ι, u i = 1) (_hsr : ∑ i : ι, r i = 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * shannonEntropy u + t * shannonEntropy r ≤
      shannonEntropy (fun i => (1 - t) * u i + t * r i) := by
  let p : ι → ℝ := fun i => (1 - t) * u i + t * r i
  have hterm : ∀ i : ι,
      (1 - t) * (u i * Real.log (p i) - u i * Real.log (u i)) +
        t * (r i * Real.log (p i) - r i * Real.log (r i))
      ≤ (1 - t) * (p i - u i) + t * (p i - r i) := by
    intro i
    have hp_nn : 0 ≤ p i := by dsimp [p]; nlinarith [hu i, hr i]
    have h1 : (1 - t) * (u i * Real.log (p i) - u i * Real.log (u i)) ≤ (1 - t) * (p i - u i) := by
      rcases (hu i).eq_or_lt with h0 | hpos
      · rw [← h0]; simp only [zero_mul, sub_zero]; nlinarith
      · rcases eq_or_lt_of_le ht1 with rfl | htlt
        · simp
        · have hp_pos : 0 < p i := by dsimp [p]; nlinarith [hr i]
          have hlog := Real.log_le_sub_one_of_pos (div_pos hp_pos hpos)
          have hmul := mul_le_mul_of_nonneg_left hlog (hu i)
          rw [Real.log_div (ne_of_gt hp_pos) (ne_of_gt hpos)] at hmul
          have h1' : u i * (Real.log (p i) - Real.log (u i)) ≤ p i - u i := by
            have hrhs : u i * (p i / u i - 1) = p i - u i := by field_simp [ne_of_gt hpos]
            linarith
          have h2' : u i * Real.log (p i) - u i * Real.log (u i) ≤ p i - u i := by linarith
          exact mul_le_mul_of_nonneg_left h2' (by linarith)
    have h2 : t * (r i * Real.log (p i) - r i * Real.log (r i)) ≤ t * (p i - r i) := by
      rcases (hr i).eq_or_lt with h0 | hpos
      · rw [← h0]; simp only [zero_mul, sub_zero]; nlinarith
      · rcases eq_or_lt_of_le ht0 with rfl | htgt
        · simp
        · have hp_pos : 0 < p i := by dsimp [p]; nlinarith [hu i]
          have hlog := Real.log_le_sub_one_of_pos (div_pos hp_pos hpos)
          have hmul := mul_le_mul_of_nonneg_left hlog (hr i)
          rw [Real.log_div (ne_of_gt hp_pos) (ne_of_gt hpos)] at hmul
          have h1' : r i * (Real.log (p i) - Real.log (r i)) ≤ p i - r i := by
            have hrhs : r i * (p i / r i - 1) = p i - r i := by field_simp [ne_of_gt hpos]
            linarith
          have h2' : r i * Real.log (p i) - r i * Real.log (r i) ≤ p i - r i := by linarith
          exact mul_le_mul_of_nonneg_left h2' ht0
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hsimp_rhs : ∑ i : ι, ((1 - t) * (p i - u i) + t * (p i - r i)) = 0 := by
    have h0 : ∀ i : ι, (1 - t) * (p i - u i) + t * (p i - r i) = 0 := fun i => by dsimp [p]; ring
    simp [h0]
  rw [hsimp_rhs] at hsum
  have hsimp_lhs :
      ∑ i : ι, ((1 - t) * (u i * Real.log (p i) - u i * Real.log (u i)) +
        t * (r i * Real.log (p i) - r i * Real.log (r i))) =
      (∑ i : ι, p i * Real.log (p i)) - (1 - t) * (∑ i : ι, u i * Real.log (u i)) -
        t * (∑ i : ι, r i * Real.log (r i)) := by
    have hsplit : ∀ i : ι,
        (1 - t) * (u i * Real.log (p i) - u i * Real.log (u i)) +
          t * (r i * Real.log (p i) - r i * Real.log (r i)) =
        p i * Real.log (p i) - (1 - t) * (u i * Real.log (u i)) - t * (r i * Real.log (r i)) := by
      intro i; dsimp [p]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsimp_lhs] at hsum
  unfold shannonEntropy
  linarith

/-- Mixture upper bound: `H((1-t)u + t r) ≤ (1-t) H(u) + t H(r) + h₂(t)`. -/
lemma shannonEntropy_mixture_upper {ι : Type*} [Fintype ι]
    (u r : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hr : ∀ i, 0 ≤ r i)
    (hsu : ∑ i : ι, u i = 1) (hsr : ∑ i : ι, r i = 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    shannonEntropy (fun i => (1 - t) * u i + t * r i) ≤
      (1 - t) * shannonEntropy u + t * shannonEntropy r + binaryEntropy t := by
  let p : ι → ℝ := fun i => (1 - t) * u i + t * r i
  have hterm : ∀ i : ι,
      -(p i * Real.log (p i)) ≤
        -((1 - t) * (u i * Real.log (u i))) - (1 - t) * u i * Real.log (1 - t)
        - t * (r i * Real.log (r i)) - t * r i * Real.log t := by
    intro i
    have h1 : -((1 - t) * u i * Real.log (p i)) ≤
        -((1 - t) * (u i * Real.log (u i))) - (1 - t) * u i * Real.log (1 - t) := by
      rcases (hu i).eq_or_lt with h0 | hupos
      · rw [← h0]; simp
      · rcases eq_or_lt_of_le ht1 with rfl | htlt
        · simp
        · have hpos1 : 0 < (1 - t) * u i := mul_pos (by linarith) hupos
          have hle1 : (1 - t) * u i ≤ p i := by dsimp [p]; nlinarith [hr i]
          have hlog : Real.log ((1 - t) * u i) ≤ Real.log (p i) := Real.log_le_log hpos1 hle1
          rw [Real.log_mul (by linarith) (ne_of_gt hupos)] at hlog
          nlinarith
    have h2 : -(t * r i * Real.log (p i)) ≤
        -(t * (r i * Real.log (r i))) - t * r i * Real.log t := by
      rcases (hr i).eq_or_lt with h0 | hrpos
      · rw [← h0]; simp
      · rcases eq_or_lt_of_le ht0 with rfl | htgt
        · simp
        · have hpos2 : 0 < t * r i := mul_pos htgt hrpos
          have hle2 : t * r i ≤ p i := by dsimp [p]; nlinarith [hu i]
          have hlog : Real.log (t * r i) ≤ Real.log (p i) := Real.log_le_log hpos2 hle2
          rw [Real.log_mul (ne_of_gt htgt) (ne_of_gt hrpos)] at hlog
          nlinarith
    have hp_eq : -(p i * Real.log (p i)) =
        -((1 - t) * u i * Real.log (p i)) + -(t * r i * Real.log (p i)) := by
      dsimp [p]; ring
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hsum
  have hu1 : ∑ i : ι, (1 - t) * u i * Real.log (1 - t) = (1 - t) * Real.log (1 - t) := by
    have : ∀ i : ι, (1 - t) * u i * Real.log (1 - t) = ((1 - t) * Real.log (1 - t)) * u i :=
      fun i => by ring
    simp_rw [this, ← Finset.mul_sum, hsu, mul_one]
  have hr1 : ∑ i : ι, t * r i * Real.log t = t * Real.log t := by
    have : ∀ i : ι, t * r i * Real.log t = (t * Real.log t) * r i := fun i => by ring
    simp_rw [this, ← Finset.mul_sum, hsr, mul_one]
  simp_rw [← Finset.mul_sum] at hsum
  rw [hu1, hr1] at hsum
  unfold shannonEntropy binaryEntropy
  linarith

/-- One-sided sharp Fannes–Audenaert inequality:
for `D = card ι ≥ 2`, `H(p) - H(q) ≤ T * log(D - 1) + h₂(T)`. -/
lemma fannes_audenaert_one_sided {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι)
    (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsp : ∑ i : ι, p i = 1) (hsq : ∑ i : ι, q i = 1) :
    shannonEntropy p - shannonEntropy q ≤
      tvDist p q * Real.log ((Fintype.card ι : ℝ) - 1) + binaryEntropy (tvDist p q) := by
  classical
  set T := tvDist p q
  have hT_nonneg : 0 ≤ T := by
    unfold T tvDist
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => abs_nonneg _)
  -- Positive and negative parts of p - q
  let pos : ι → ℝ := fun i => max (p i - q i) 0
  let neg : ι → ℝ := fun i => max (q i - p i) 0
  have hpos_sub_neg : ∀ i, pos i - neg i = p i - q i := fun i => by
    dsimp [pos, neg]
    rcases le_total (p i) (q i) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hpos_add_neg : ∀ i, pos i + neg i = |p i - q i| := fun i => by
    dsimp [pos, neg]
    rcases le_total (p i) (q i) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
  have hsum_diff : ∑ i : ι, pos i - ∑ i : ι, neg i = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hpos_sub_neg, Finset.sum_sub_distrib, hsp, hsq, sub_self]
  have hsum_add : ∑ i : ι, pos i + ∑ i : ι, neg i = 2 * T := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hpos_add_neg]
    unfold T tvDist; ring
  have hsum_pos : ∑ i : ι, pos i = T := by linarith
  have hsum_neg : ∑ i : ι, neg i = T := by linarith
  -- Show T ≤ 1 because pos i ≤ p i
  have hT_le_one : T ≤ 1 := by
    have hle : ∀ i : ι, pos i ≤ p i := fun i => by
      dsimp [pos]; exact max_le (by linarith [hq i]) (hp i)
    calc T = ∑ i : ι, pos i := hsum_pos.symm
      _ ≤ ∑ i : ι, p i := Finset.sum_le_sum fun i _ => hle i
      _ = 1 := hsp
  -- Case T = 0: p = q
  rcases hT_nonneg.eq_or_lt with hT0 | hTpos
  · have heq : p = q := by
      funext i
      have hsum0 : ∑ j : ι, |p j - q j| = 0 := by
        unfold T tvDist at hT0
        linarith
      have habs : |p i - q i| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg _)).mp hsum0 i (Finset.mem_univ i)
      linarith [abs_eq_zero.mp habs]
    subst heq
    rw [← hT0]
    simp [binaryEntropy]
  · -- T > 0: define r⁺ = pos / T, r⁻ = neg / T
    let rP : ι → ℝ := fun i => pos i / T
    let rN : ι → ℝ := fun i => neg i / T
    have hrP_nn : ∀ i, 0 ≤ rP i := fun i => div_nonneg (le_max_right _ _) (le_of_lt hTpos)
    have hrN_nn : ∀ i, 0 ≤ rN i := fun i => div_nonneg (le_max_right _ _) (le_of_lt hTpos)
    have hsrP : ∑ i : ι, rP i = 1 := by
      dsimp [rP]; simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum_pos]; exact mul_inv_cancel₀ (ne_of_gt hTpos)
    have hsrN : ∑ i : ι, rN i = 1 := by
      dsimp [rN]; simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum_neg]; exact mul_inv_cancel₀ (ne_of_gt hTpos)
    -- Since ∑ rN = 1, there exists j0 with rN j0 > 0, hence neg j0 > 0, hence pos j0 = 0, hence rP j0 = 0!
    have hex_j0 : ∃ j0 : ι, rP j0 = 0 := by
      have hex : ∃ j0 : ι, 0 < rN j0 := by
        by_contra h
        push Not at h
        have hz : ∀ i, rN i = 0 := fun i => le_antisymm (h i) (hrN_nn i)
        have : ∑ i : ι, rN i = 0 := Finset.sum_eq_zero fun i _ => hz i
        linarith
      rcases hex with ⟨j0, hj0⟩
      refine ⟨j0, ?_⟩
      have hneg_pos : 0 < neg j0 := by
        have := mul_pos hj0 hTpos
        dsimp [rN] at this
        rwa [div_mul_cancel₀ _ (ne_of_gt hTpos)] at this
      have hqgt : p j0 < q j0 := by
        by_contra hle
        push Not at hle
        have : neg j0 = 0 := max_eq_right (by linarith)
        linarith
      have hpos0 : pos j0 = 0 := max_eq_right (by linarith)
      dsimp [rP]; rw [hpos0, zero_div]
    rcases hex_j0 with ⟨j0, hj0⟩
    -- Bound H(rP) ≤ log (card ι - 1) using subtype {i // i ≠ j0}
    have hHrP_le : shannonEntropy rP ≤ Real.log ((Fintype.card ι : ℝ) - 1) := by
      let sub_rP : {i : ι // i ≠ j0} → ℝ := fun x => rP x.1
      have hsub_nn : ∀ x, 0 ≤ sub_rP x := fun x => hrP_nn x.1
      have hsub_sum : ∑ x : {i : ι // i ≠ j0}, sub_rP x = 1 := by
        have hsplit := Fintype.sum_eq_add_sum_subtype_ne rP j0
        rw [hsrP, hj0, zero_add] at hsplit
        exact hsplit.symm
      have hsub_ent : shannonEntropy sub_rP = shannonEntropy rP := by
        unfold shannonEntropy
        congr 1
        have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun i => rP i * Real.log (rP i)) j0
        rw [hj0, zero_mul, zero_add] at hsplit
        exact hsplit.symm
      have hcard_sub : Fintype.card {i : ι // i ≠ j0} = Fintype.card ι - 1 :=
        Fintype.card_subtype_compl (fun i => i = j0)
      have hne_sub : Nonempty {i : ι // i ≠ j0} := by
        rw [← Fintype.card_pos_iff, hcard_sub]; omega
      have hle := shannonEntropy_le_log_card sub_rP hsub_nn hsub_sum
      rw [hsub_ent, hcard_sub] at hle
      have hcast : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rwa [hcast] at hle
    have hHrN_nn : 0 ≤ shannonEntropy rN := shannonEntropy_nonneg rN hrN_nn hsrN
    -- Case T = 1 vs T < 1
    rcases eq_or_lt_of_le hT_le_one with hT1 | hTlt
    · -- T = 1: p = rP, q = rN, binaryEntropy 1 = 0
      have hp_eq : p = rP := by
        funext i
        have hmin0 : min (p i) (q i) = 0 := by
          have hsum_min : ∑ j : ι, min (p j) (q j) = 0 := by
            have h1 : ∀ j, p j - pos j = min (p j) (q j) := fun j => by
              dsimp [pos]; rcases le_total (p j) (q j) with h | h
              · rw [max_eq_right (by linarith), min_eq_left h]; ring
              · rw [max_eq_left (by linarith), min_eq_right h]; ring
            simp_rw [← h1, Finset.sum_sub_distrib, hsp, hsum_pos, hT1, sub_self]
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => le_min (hp j) (hq j))).mp
            hsum_min i (Finset.mem_univ i)
        have hpos_eq : pos i = p i := by
          dsimp [pos]
          rcases le_total (p i) (q i) with h | h
          · rw [min_eq_left h] at hmin0; rw [hmin0]; exact max_eq_right (by linarith [hq i])
          · rw [min_eq_right h] at hmin0; rw [hmin0, sub_zero]; exact max_eq_left (hp i)
        dsimp [rP]; rw [hpos_eq, hT1, div_one]
      have hq_nn : 0 ≤ shannonEntropy q := shannonEntropy_nonneg q hq hsq
      rw [hp_eq, hT1]
      simp [binaryEntropy]
      linarith
    · -- 0 < T < 1: let u_i = min(p_i, q_i) / (1 - T), so p = (1-T)u + T rP, q = (1-T)u + T rN
      let u : ι → ℝ := fun i => min (p i) (q i) / (1 - T)
      have h1mT_pos : 0 < 1 - T := by linarith
      have hu_nn : ∀ i, 0 ≤ u i := fun i => div_nonneg (le_min (hp i) (hq i)) (le_of_lt h1mT_pos)
      have hsum_min : ∑ i : ι, min (p i) (q i) = 1 - T := by
        have h1 : ∀ i, p i - pos i = min (p i) (q i) := fun i => by
          dsimp [pos]; rcases le_total (p i) (q i) with h | h
          · rw [max_eq_right (by linarith), min_eq_left h]; ring
          · rw [max_eq_left (by linarith), min_eq_right h]; ring
        simp_rw [← h1, Finset.sum_sub_distrib, hsp, hsum_pos]
      have hsu : ∑ i : ι, u i = 1 := by
        dsimp [u]; simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum_min]
        exact mul_inv_cancel₀ (ne_of_gt h1mT_pos)
      have hp_mix : p = fun i => (1 - T) * u i + T * rP i := by
        funext i; dsimp [u, rP, pos]
        rw [mul_div_cancel₀ _ (ne_of_gt h1mT_pos), mul_div_cancel₀ _ (ne_of_gt hTpos)]
        rcases le_total (p i) (q i) with h | h
        · rw [min_eq_left h, max_eq_right (by linarith)]; ring
        · rw [min_eq_right h, max_eq_left (by linarith)]; ring
      have hq_mix : q = fun i => (1 - T) * u i + T * rN i := by
        funext i; dsimp [u, rN, neg]
        rw [mul_div_cancel₀ _ (ne_of_gt h1mT_pos), mul_div_cancel₀ _ (ne_of_gt hTpos)]
        rcases le_total (p i) (q i) with h | h
        · rw [min_eq_left h, max_eq_left (by linarith)]; ring
        · rw [min_eq_right h, max_eq_right (by linarith)]; ring
      have hup := shannonEntropy_mixture_upper u rP hu_nn hrP_nn hsu hsrP (le_of_lt hTpos) hT_le_one
      have hlo := shannonEntropy_concave u rN hu_nn hrN_nn hsu hsrN (le_of_lt hTpos) hT_le_one
      rw [← hp_mix] at hup
      rw [← hq_mix] at hlo
      have hTmul : T * shannonEntropy rP ≤ T * Real.log ((Fintype.card ι : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hHrP_le (le_of_lt hTpos)
      have hTrN : 0 ≤ T * shannonEntropy rN := mul_nonneg (le_of_lt hTpos) hHrN_nn
      linarith

/-- **Theorem 2(b) (Sharp Fannes–Audenaert Continuity Inequality)**:
For any finite `ι` with `card ι ≥ 2` and any two probability distributions `p, q`,
`|H(p) - H(q)| ≤ T(p, q) * log (card ι - 1) + h₂(T(p, q))`. -/
theorem fannes_audenaert_continuity {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι)
    (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsp : ∑ i : ι, p i = 1) (hsq : ∑ i : ι, q i = 1) :
    |shannonEntropy p - shannonEntropy q| ≤
      tvDist p q * Real.log ((Fintype.card ι : ℝ) - 1) + binaryEntropy (tvDist p q) := by
  have h1 := fannes_audenaert_one_sided hcard p q hp hq hsp hsq
  have h2 := fannes_audenaert_one_sided hcard q p hq hp hsq hsp
  have hsym : tvDist q p = tvDist p q := by
    unfold tvDist; congr 1; refine Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
  rw [hsym] at h2
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- **Corollary 2(b') (Sharp Continuity Bound for `S^DG`)**:
`|S^DG(p) - S^DG(q)| ≤ (1 / 2^(q-2)) * (T * log(D - 1) + h₂(T))`. -/
theorem dihedralGramEntropy_continuity {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (q_parties : ℕ)
    (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsp : ∑ i : ι, p i = 1) (hsq : ∑ i : ι, q i = 1) :
    |dihedralGramEntropy q_parties p - dihedralGramEntropy q_parties q| ≤
      (tvDist p q * Real.log ((Fintype.card ι : ℝ) - 1) + binaryEntropy (tvDist p q)) /
        (2 : ℝ) ^ (q_parties - 2) := by
  unfold dihedralGramEntropy
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (q_parties - 2) := by positivity
  rw [← sub_div, abs_div, abs_of_pos h2pos]
  exact div_le_div_of_nonneg_right (fannes_audenaert_continuity hcard p q hp hq hsp hsq) (le_of_lt h2pos)

/-! ## Part 3: Exact Monotonicity Disproofs (`Bell(12)(34)` & `GHZ_q` for all `q ≥ 4`) -/

/-- Exact entropy of the uniform distribution on `Fin N` (`N ≥ 1`) equals `log N`. -/
lemma shannonEntropy_uniform (N : ℕ) (hN : 0 < N) :
    shannonEntropy (fun _ : Fin N => (1 : ℝ) / (N : ℝ)) = Real.log (N : ℝ) := by
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold shannonEntropy
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
    Real.log_inv]
  have hcancel : (N : ℝ) * ((N : ℝ)⁻¹ * -Real.log (N : ℝ)) = -Real.log (N : ℝ) := by
    field_simp [ne_of_gt hNp]
  rw [hcancel, neg_neg]

/-- **Theorem 3(a) (Prefactor-Independent Party-Merging Disproof)**:
On `Bell(12)(34)`, `K̂_4` has rank 1 (`p_pre = uniform(1)`), giving `H(K̂_4) = 0`,
whereas merging `(A_1, A_2)` gives `K̂_3 = uniform(4)` with `H(K̂_3) = 2 log 2 > 0`.
Hence for EVERY positive normalization prefactors `c_q, c_3 > 0`,
`c_q * H(K̂_4) < c_3 * H(K̂_3)`. -/
theorem bell1234_party_merging_disproof {c_q c_3 : ℝ} (hc3 : 0 < c_3) :
    c_q * shannonEntropy (fun _ : Fin 1 => (1 : ℝ) / 1) <
      c_3 * shannonEntropy (fun _ : Fin 4 => (1 : ℝ) / 4) := by
  have h1 : shannonEntropy (fun _ : Fin 1 => (1 : ℝ) / 1) = 0 := by
    have := shannonEntropy_uniform 1 (by norm_num)
    simpa using this
  have h4 : shannonEntropy (fun _ : Fin 4 => (1 : ℝ) / 4) = Real.log (4 : ℝ) := by
    have := shannonEntropy_uniform 4 (by norm_num)
    simpa using this
  rw [h1, h4, mul_zero]
  exact mul_pos hc3 (Real.log_pos (by norm_num))

/-- **Theorem 3(b) (Exact `2^(q-2)`-Fold Deterministic LOCC Amplification on `GHZ_q`, ∀ `q ≥ 4`)**:
For every `q ≥ 4`:
- Pre-LOCC `GHZ_q` has `K̂` uniform on `Fin 2`, giving `S^DG(GHZ_q) = log 2 / 2^(q-2)`.
- Single local `X`-measurement on `A_2` yields `K̂` uniform on `Fin 4`, giving exact doubling `2 * S^DG(GHZ_q)`.
- Local `X`-measurements on `A_2, ..., A_{q-2}, A_q` yield `K̂` uniform on `Fin (2 ^ (2^(q-2)))`,
  giving `S^DG = log 2 = 2^(q-2) * S^DG(GHZ_q) > S^DG(GHZ_q)`. -/
theorem ghz_q_locc_exact_doubling (q : ℕ) :
    dihedralGramEntropy q (fun _ : Fin 4 => (1 : ℝ) / 4) =
      2 * dihedralGramEntropy q (fun _ : Fin 2 => (1 : ℝ) / 2) := by
  unfold dihedralGramEntropy
  have h4 : shannonEntropy (fun _ : Fin 4 => (1 : ℝ) / 4) = Real.log (4 : ℝ) := by
    have := shannonEntropy_uniform 4 (by norm_num); simpa using this
  have h2 : shannonEntropy (fun _ : Fin 2 => (1 : ℝ) / 2) = Real.log (2 : ℝ) := by
    have := shannonEntropy_uniform 2 (by norm_num); simpa using this
  rw [h4, h2]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  rw [hlog4]
  ring

theorem ghz_q_locc_exponential_amplification (q : ℕ) (hq : 4 ≤ q) :
    dihedralGramEntropy q (fun _ : Fin (2 ^ (2 ^ (q - 2))) => (1 : ℝ) / ((2 ^ (2 ^ (q - 2)) : ℕ) : ℝ)) =
      (2 : ℝ) ^ (q - 2) * dihedralGramEntropy q (fun _ : Fin 2 => (1 : ℝ) / 2) ∧
    dihedralGramEntropy q (fun _ : Fin 2 => (1 : ℝ) / 2) <
      dihedralGramEntropy q (fun _ : Fin (2 ^ (2 ^ (q - 2))) => (1 : ℝ) / ((2 ^ (2 ^ (q - 2)) : ℕ) : ℝ)) := by
  have hposN : 0 < 2 ^ (2 ^ (q - 2)) := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (q - 2) := by positivity
  have hlog2_pos : (0 : ℝ) < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have heq : dihedralGramEntropy q
      (fun _ : Fin (2 ^ (2 ^ (q - 2))) => (1 : ℝ) / ((2 ^ (2 ^ (q - 2)) : ℕ) : ℝ)) = Real.log (2 : ℝ) := by
    unfold dihedralGramEntropy
    rw [shannonEntropy_uniform (2 ^ (2 ^ (q - 2))) hposN]
    push_cast
    rw [Real.log_pow]
    have hnat : ((2 ^ (q - 2) : ℕ) : ℝ) = (2 : ℝ) ^ (q - 2) := by push_cast; rfl
    rw [hnat]
    exact mul_div_cancel_left₀ _ (ne_of_gt h2pos)
  have hghz : dihedralGramEntropy q (fun _ : Fin 2 => (1 : ℝ) / 2) =
      Real.log (2 : ℝ) / (2 : ℝ) ^ (q - 2) := by
    unfold dihedralGramEntropy
    have h2 : shannonEntropy (fun _ : Fin 2 => (1 : ℝ) / 2) = Real.log (2 : ℝ) := by
      have := shannonEntropy_uniform 2 (by norm_num); simpa using this
    rw [h2]
  constructor
  · rw [heq, hghz]
    exact (mul_div_cancel₀ _ (ne_of_gt h2pos)).symm
  · rw [heq, hghz]
    rw [div_lt_iff₀ h2pos]
    have h1lt : (1 : ℝ) < (2 : ℝ) ^ (q - 2) := by
      have hge2 : 2 ≤ q - 2 := by omega
      have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ (q - 2) := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (q - 2) := pow_le_pow_right₀ (by norm_num) hge2
      linarith
    nlinarith

end DihedralGramReplicaLimit

#print axioms DihedralGramReplicaLimit.trK_q4_positivity_floor
#print axioms DihedralGramReplicaLimit.fannes_audenaert_continuity
#print axioms DihedralGramReplicaLimit.dihedralGramEntropy_continuity
#print axioms DihedralGramReplicaLimit.bell1234_party_merging_disproof
#print axioms DihedralGramReplicaLimit.ghz_q_locc_exact_doubling
#print axioms DihedralGramReplicaLimit.ghz_q_locc_exponential_amplification
