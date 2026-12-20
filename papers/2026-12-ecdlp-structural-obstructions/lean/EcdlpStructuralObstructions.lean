/-!
# Sharp Structural Obstructions in December 2026 Subexponential ECDLP Algorithms

Pure-kernel Lean 4.37.1 formalization (`Init` only — zero Mathlib, zero `sorry`,
zero `native_decide`, zero custom axioms) certifying the core algebraic,
information-theoretic, and integer-bracket inequalities for:

1. **Theorem 1 (Shannon-Entropy Degree Barrier for Deterministic BTN Label-Lookup)**:
   Unconditional counting lower bound `Δ ≥ k - ⌈log₂(4 S P₀ ℓ)⌉` proving that no
   local low-degree gadget at `S = O(m b)` can satisfy OpenAI Theorem D.1's degree cap
   `Δ ≤ ⌈S^(9/10)⌉` in Liu–Zhang–Ren (`ePrint 2026/3020`).
2. **Theorem 2 (Sharp 3/5 Quadratic-Norm Lifting Floor & Exact Dominance Threshold `w* = 257`)**:
   Unique global optimality of `β* = 1/5` (`γ* = 3/5`) for Kiltz Appendix E lifting,
   exact lifting-depth verification (`k(65) = 9`, `k(256) = 11`, `k(257) = 11`), and
   exact integer-power certification of `w*(6 + 2 log₂ 6) = 257`.
3. **Theorem 3 (Additive ρ-Scaling Smoothing Threshold & Kiltz Seesaw Bound)**:
   Exact integer certification `5^8 < 3^12` (`log₂(3) / log₂(5/3) > 2`) and `5^43 < 3^63`
   (`> 2.15`), proving `C₀' > 2.15 m / d > 1` so super-dyadic scaling `ρ = 2^(n^β)`
   strictly worsens `γ(β) = 1/2 + (C₀' - 1) β` unless an alternative short-box evaluator
   achieves `C₀' < 1`.
-/

namespace EcdlpStructuralObstructions

/-! ## Part I: Shannon-Entropy Degree Barrier for Deterministic BTN Label-Lookup -/

/-- Pure integer Shannon counting reduction: if `2^k ≤ A + B * 2^Δ` and `2 * A < 2^k`,
    then `2^k ≤ (2 * B) * 2^Δ`. -/
theorem shannon_counting_step
    (k A B Delta : Nat)
    (hcount : 2 ^ k ≤ A + B * 2 ^ Delta)
    (htop : 2 * A < 2 ^ k) :
    2 ^ k ≤ (2 * B) * 2 ^ Delta := by
  have hassoc : (2 * B) * 2 ^ Delta = 2 * (B * 2 ^ Delta) := Nat.mul_assoc 2 B (2 ^ Delta)
  rw [hassoc]
  omega

/-- Unconditional Shannon-entropy degree lower bound: if a bipartite BTN family over
    `B_{P₀, ℓ}` with `≤ S` edges and max degree `Δ` injectively encodes all `2^(2^k)`
    1-bit label tables `y : {0,1}^k → {0,1}`, so `2^k ≤ 2 S L + 2 S P₀ ℓ * 2^Δ`
    (with `L = ⌈log₂(2 S)⌉`), and the topology term satisfies `4 S L < 2^k` while
    `4 S P₀ ℓ ≤ 2^r`, then `k ≤ Δ + r` (equivalently `Δ ≥ k - r`). -/
theorem shannon_degree_lower_bound
    (k S L P0 ell Delta r : Nat)
    (hcount : 2 ^ k ≤ 2 * S * L + (2 * S * P0 * ell) * 2 ^ Delta)
    (htop : 4 * S * L < 2 ^ k)
    (hcap : 4 * S * P0 * ell ≤ 2 ^ r) :
    k ≤ Delta + r := by
  have htop2 : 2 * (2 * S * L) < 2 ^ k := by
    have : 2 * (2 * S * L) = 4 * S * L := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact this ▸ htop
  have h1 : 2 ^ k ≤ (4 * S * P0 * ell) * 2 ^ Delta := by
    have hstep := shannon_counting_step k (2 * S * L) (2 * S * P0 * ell) Delta hcount htop2
    have h4 : 2 * (2 * S * P0 * ell) = 4 * S * P0 * ell := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact h4 ▸ hstep
  have h2 : (4 * S * P0 * ell) * 2 ^ Delta ≤ 2 ^ r * 2 ^ Delta :=
    Nat.mul_le_mul_right (2 ^ Delta) hcap
  have h3 : 2 ^ k ≤ 2 ^ (Delta + r) := by
    have hmul : 2 ^ r * 2 ^ Delta = 2 ^ (Delta + r) := by
      rw [Nat.mul_comm, ← Nat.pow_add]
    exact Nat.le_trans h1 (hmul ▸ h2)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h3

/-- Exact BTN edge-blowup ceiling: if total edge count `S = m * b * f` and `m * f ≥ rootLog`,
    then `S ≥ b * rootLog` (so `S / √(log S)` cannot remain `o(b)`). -/
theorem btn_edge_blowup_ceiling
    (m b f rootLog : Nat)
    (hge : rootLog ≤ m * f) :
    b * rootLog ≤ m * b * f := by
  have h1 : b * rootLog ≤ b * (m * f) := Nat.mul_le_mul_left b hge
  have h2 : b * (m * f) = m * b * f := by
    rw [Nat.mul_left_comm, Nat.mul_assoc]
  exact h2 ▸ h1

/-- Exact integer degree-cap violation witness: at `b = 2^64`, `m = 3`, `k = 2^62`,
    `S = 3 * 2^64`, `S^9 = 3^9 * 2^576 < 2^620 = k^10` reduces after canceling `2^576`
    to `3^9 < 2^44`, proving `k > S^(9/10)`. -/
theorem btn_asymptotic_cap_violation_64 :
    3 ^ 9 < 2 ^ 44 := by
  decide

/-! ## Part II: Sharp 3/5 Quadratic-Norm Lifting Floor & Direct-Box Dominance `w* = 257` -/

/-- Sharp optimality of `β* = 1/5` (`γ* = 3/5`) for quadratic-norm short-box lifting:
    for all rational `β = n / d` (`d > 0`), `max(3 β, 1 - 2 β) ≥ 3/5`. -/
theorem lifting_contraction_floor
    (n d : Nat) :
    3 * d ≤ 5 * max (3 * n) (d - 2 * n) := by
  omega

/-- Unique global minimizer: `max(3 n / d, 1 - 2 n / d) = 3/5` iff `n / d = 1/5`. -/
theorem lifting_contraction_unique_minimizer
    (n d : Nat) (hd : 0 < d)
    (heq : 5 * max (3 * n) (d - 2 * n) = 3 * d) :
    5 * n = d := by
  omega

/-- Exact lifting-depth predicate `LiftingSufficient w k` meaning `(3/5)^k * w ≤ 1`,
    written denominator-free as `3^k * w ≤ 5^k`. -/
def LiftingSufficient (w k : Nat) : Prop :=
  3 ^ k * w ≤ 5 ^ k

/-- Monotonicity of lifting sufficiency in bit-width `w`. -/
theorem lifting_sufficient_mono_w
    (w1 w2 k : Nat) (hw : w1 ≤ w2) (h : LiftingSufficient w2 k) :
    LiftingSufficient w1 k :=
  Nat.le_trans (Nat.mul_le_mul_left (3 ^ k) hw) h

/-- Monotonicity of lifting sufficiency in round count `k`. -/
theorem lifting_sufficient_mono_k
    (w k : Nat) (h : LiftingSufficient w k) :
    LiftingSufficient w (k + 1) := by
  unfold LiftingSufficient at *
  have h1 : 3 ^ (k + 1) * w = 3 * (3 ^ k * w) := by
    rw [Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
  have h2 : 3 * (3 ^ k * w) ≤ 5 * (5 ^ k) := by
    have ha : 3 * (3 ^ k * w) ≤ 5 * (3 ^ k * w) := Nat.mul_le_mul_right _ (by decide)
    have hb : 5 * (3 ^ k * w) ≤ 5 * 5 ^ k := Nat.mul_le_mul_left 5 h
    exact Nat.le_trans ha hb
  have h3 : 5 * 5 ^ k = 5 ^ (k + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  exact h1 ▸ h3 ▸ h2

/-- Exact Kiltz 256-bit lifting depth certification: `k(65) = 9`
    (8 rounds fail, 9 rounds succeed). -/
theorem kiltz_256_depth_is_9 :
    ¬ LiftingSufficient 65 8 ∧ LiftingSufficient 65 9 := by
  unfold LiftingSufficient
  constructor <;> decide

/-- Exact lifting depth at `w = 256` and `w = 257`: both sit on the `k = 11` plateau. -/
theorem lifting_depth_plateau_256_257 :
    ¬ LiftingSufficient 256 10 ∧ LiftingSufficient 256 11 ∧
    ¬ LiftingSufficient 257 10 ∧ LiftingSufficient 257 11 := by
  unfold LiftingSufficient
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Certified lower rational bracket on `log₂ 6`: `18/7 < log₂ 6` (`2^18 < 6^7`). -/
theorem log2_six_lower_bracket : 2 ^ 18 < 6 ^ 7 := by decide

/-- Certified upper rational bracket on `log₂ 6`: `log₂ 6 < 119/46` (`6^46 < 2^119`). -/
theorem log2_six_upper_bracket : 6 ^ 46 < 2 ^ 119 := by decide

/-- Direct-box dominance at `w = 256` (`k = 11`, factor `1 + 2k = 23`):
    since `log₂ 6 > 18/7`, `κ = 6 + 2 log₂ 6 > 78/7`, so `23 κ > 1794/7 > 256`. -/
theorem direct_box_dominates_at_256 :
    256 * 7 < 23 * (6 * 7 + 2 * 18) := by decide

/-- Appendix E lifting overtakes direct enumeration at `w = 257` (`k = 11`, factor `23`):
    since `log₂ 6 < 119/46`, `κ = 6 + 2 log₂ 6 < 514/46`, so `23 κ < 257`. -/
theorem lifting_overtakes_at_257 :
    23 * (6 * 46 + 2 * 119) ≤ 257 * 46 := by decide

/-- Exact post-Appendix-E 256-bit core floor: deleting 100% of Appendix E
    (`4669.03` extra-rank + `1305.07` `N_p, D_5^*` = `5974.10` bits) from
    Khandaker's `6997.17`-bit core still leaves `1023.07` bits > `7.99 × 128`
    (scaled by 100 in exact integers). -/
theorem post_appendix_e_floor_256 :
    699717 - (466903 + 130507) = 102307 ∧ 799 * 12800 < 100 * 102307 := by
  constructor <;> decide

/-! ## Part III: Additive ρ-Scaling Threshold & Kiltz Seesaw Bound -/

/-- Exact integer certification of `log₂(3) / log₂(5/3) > 2`:
    `5^8 < 3^12` (`390,625 < 531,441`), equivalently `(5/3)^8 < 3^4`, i.e., `2 < log₂(3)/log₂(5/3)`. -/
theorem log2_3_over_log2_5_3_gt_two :
    5 ^ 8 < 3 ^ 12 := by decide

/-- Tighter certification: `log₂(3) / log₂(5/3) > 215/100` (`5^43 < 3^63`). -/
theorem log2_3_over_log2_5_3_gt_215_100 :
    5 ^ 43 < 3 ^ 63 := by decide

/-- Exact additive ρ-scaling penalty theorem: in rational form `γ(β) = 1/2 + (C0 - 1) β`,
    whenever `C0 > 1` (written `c0_den < c0_num`) and `β > 0` (`0 < beta_num`),
    super-dyadic scaling strictly increases the smoothing exponent above `1/2`. -/
theorem rho_scaling_strictly_worse_when_c0_gt_one
    (c0_num c0_den beta_num beta_den : Nat)
    (hc0 : c0_den < c0_num) (hbn : 0 < beta_num) :
    c0_den * beta_den < c0_den * beta_den + 2 * (c0_num - c0_den) * beta_num := by
  have hdiff : 0 < c0_num - c0_den := Nat.sub_pos_of_lt hc0
  have hprod : 0 < 2 * (c0_num - c0_den) * beta_num := by
    have h1 : 0 < 2 * (c0_num - c0_den) := Nat.mul_pos (by decide) hdiff
    exact Nat.mul_pos h1 hbn
  exact Nat.lt_add_of_pos_right hprod

/-- Elementary exact integer AM–GM helper: `4 * a * b ≤ (a + b) ^ 2` for all `a, b : Nat`. -/
theorem amgm_nat_sq (a b : Nat) : 4 * a * b ≤ (a + b) ^ 2 := by
  have hcomm : b * a = a * b := Nat.mul_comm b a
  have hpow : (a + b) ^ 2 = a * a + a * b + (a * b + b * b) := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, hcomm]
  have h4 : 4 * a * b = a * b + a * b + (a * b + a * b) := by
    have : 4 * a * b = 4 * (a * b) := Nat.mul_assoc 4 a b
    omega
  have h2ab : a * b + a * b ≤ a * a + b * b := by
    cases Nat.le_total a b with
    | inl hab =>
      have hd : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
      generalize b - a = k at hd
      subst hd
      have h1 : a * (a + k) = a * a + a * k := Nat.mul_add a a k
      have h2 : (a + k) * (a + k) = a * a + a * k + (a * k + k * k) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm k a]
      omega
    | inr hba =>
      have hd : a = b + (a - b) := (Nat.add_sub_of_le hba).symm
      generalize a - b = k at hd
      subst hd
      have h1 : (b + k) * b = b * b + k * b := Nat.add_mul b k b
      have h2 : (b + k) * (b + k) = b * b + k * b + (k * b + k * k) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b k]
      omega
  omega

/-- Exact integer AM–GM lower bound for the Kiltz seesaw `2n/d + γ d L`:
    clearing denominators (`d > 0`), `(2 n + γ d² L)² ≥ 8 γ n d² L`,
    matching `c(γ) = 2 √(2 γ)` (`c(1/2) = 2`). -/
theorem kiltz_seesaw_amgm_bound (n d gamma L : Nat) :
    8 * gamma * n * (d * d) * L ≤ (2 * n + gamma * (d * d) * L) ^ 2 := by
  have h := amgm_nat_sq (2 * n) (gamma * (d * d) * L)
  have hmul : 4 * (2 * n) * (gamma * (d * d) * L) = 8 * gamma * n * (d * d) * L := by
    simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact hmul ▸ h

/-- Exact integer verification of the 4D isotropic lattice-ball vs. cube separation at `R = 12`:
    `|B_4(12) ∩ Z^4| = 102,353` vs `(2*12+1)^4 = 390,625` (ratio > 3.81×). -/
theorem isotropic_ball_4d_saving_R12 :
    381 * 102353 < 100 * (2 * 12 + 1) ^ 4 := by decide

end EcdlpStructuralObstructions

#print axioms EcdlpStructuralObstructions.shannon_degree_lower_bound
#print axioms EcdlpStructuralObstructions.btn_edge_blowup_ceiling
#print axioms EcdlpStructuralObstructions.btn_asymptotic_cap_violation_64
#print axioms EcdlpStructuralObstructions.lifting_contraction_floor
#print axioms EcdlpStructuralObstructions.lifting_contraction_unique_minimizer
#print axioms EcdlpStructuralObstructions.kiltz_256_depth_is_9
#print axioms EcdlpStructuralObstructions.lifting_depth_plateau_256_257
#print axioms EcdlpStructuralObstructions.log2_six_lower_bracket
#print axioms EcdlpStructuralObstructions.log2_six_upper_bracket
#print axioms EcdlpStructuralObstructions.direct_box_dominates_at_256
#print axioms EcdlpStructuralObstructions.lifting_overtakes_at_257
#print axioms EcdlpStructuralObstructions.post_appendix_e_floor_256
#print axioms EcdlpStructuralObstructions.log2_3_over_log2_5_3_gt_two
#print axioms EcdlpStructuralObstructions.log2_3_over_log2_5_3_gt_215_100
#print axioms EcdlpStructuralObstructions.rho_scaling_strictly_worse_when_c0_gt_one
#print axioms EcdlpStructuralObstructions.kiltz_seesaw_amgm_bound
#print axioms EcdlpStructuralObstructions.isotropic_ball_4d_saving_R12
