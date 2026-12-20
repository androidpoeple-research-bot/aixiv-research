/-
  BootstrapSOS/Proofs.lean
  Pure-kernel Lean 4 proofs of all 14 exact rational Hankel-SOS bootstrap theorems
  (5 1D Quantum Mechanics ground-state energy lower bounds + 9 0D Hermitian One-Matrix
  Model two-sided planar correlator bounds, plus t_4 corollaries).

  Zero Mathlib, zero sorry, zero native_decide, zero custom axioms.
-/
import BootstrapSOS.Statements
import BootstrapSOS.Engine
import BootstrapSOS.Certificates

namespace BootstrapSOS

section MainTheorems

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

variable {F : Type} [OrderedField F]

-- ============================================================================
-- Part I: 1D Quantum Mechanics — Quartic Anharmonic Oscillator & Double-Well
-- H = p^2 + μ x^2 + g x^4
-- ============================================================================

/-- Quartic Anharmonic Oscillator (μ = 1, g = 1/4): E > 227/200 = 1.135. -/
theorem aho_g_1_4_energy_lb {E : F}
    (st : QMMomentState F (Q.ofNat 1) (Q.rat 1 4) E) :
    fLt (ofQ (Q.rat 227 200)) E :=
  qm_cert_sound cert_AHO_g_1_4 (by decide) st

/-- Quartic Anharmonic Oscillator (μ = 1, g = 1): E > 277/200 = 1.385. -/
theorem aho_g_1_energy_lb {E : F}
    (st : QMMomentState F (Q.ofNat 1) (Q.ofNat 1) E) :
    fLt (ofQ (Q.rat 277 200)) E :=
  qm_cert_sound cert_AHO_g_1 (by decide) st

/-- Quartic Anharmonic Oscillator (μ = 1, g = 10): E > 231/100 = 2.31. -/
theorem aho_g_10_energy_lb {E : F}
    (st : QMMomentState F (Q.ofNat 1) (Q.ofNat 10) E) :
    fLt (ofQ (Q.rat 231 100)) E :=
  qm_cert_sound cert_AHO_g_10 (by decide) st

/-- Symmetric Double-Well Potential (μ = -2, g = 1): E > 11/100 = 0.11 > 0
    (rigorously proves the ground state lies strictly above the classical barrier V(0) = 0). -/
theorem dw_mu_m2_g_1_energy_lb {E : F}
    (st : QMMomentState F (Q.ofInt (-2)) (Q.ofNat 1) E) :
    fLt (ofQ (Q.rat 11 100)) E :=
  qm_cert_sound cert_DW_mu_m2_g_1 (by decide) st

/-- Deep Symmetric Double-Well Potential (μ = -5, g = 1): E > -23/5 = -4.6. -/
theorem dw_mu_m5_g_1_energy_lb {E : F}
    (st : QMMomentState F (Q.ofInt (-5)) (Q.ofNat 1) E) :
    fLt (ofQ (Q.rat (-23) 5)) E :=
  qm_cert_sound cert_DW_mu_m5_g_1 (by decide) st

-- ============================================================================
-- Part II: 0D Hermitian One-Matrix Model (Large-N Planar Z_2-Symmetric Limit)
-- V(X) = (1/2) X^2 + (g/4) X^4
-- ============================================================================

/-- One-Matrix Model (g = 1/4, K = 3): 183/250 < t_2 < 371/500. -/
theorem mm_g_1_4_K3_t2_bounds
    (st : MatrixModelPlanarState F (Q.rat 1 4)) :
    fLt (ofQ (Q.rat 183 250)) (st.t 1) ∧ fLt (st.t 1) (ofQ (Q.rat 371 500)) :=
  mm_cert_sound cert_MM_g_1_4_K3 (by decide) st

/-- One-Matrix Model (g = 1/4, K = 4): 14813/20000 < t_2 < 18519/25000. -/
theorem mm_g_1_4_K4_t2_bounds
    (st : MatrixModelPlanarState F (Q.rat 1 4)) :
    fLt (ofQ (Q.rat 14813 20000)) (st.t 1) ∧ fLt (st.t 1) (ofQ (Q.rat 18519 25000)) :=
  mm_cert_sound cert_MM_g_1_4_K4 (by decide) st

/-- One-Matrix Model (g = 1/4, K = 5): 370369/500000 < t_2 < 370371/500000. -/
theorem mm_g_1_4_K5_t2_bounds
    (st : MatrixModelPlanarState F (Q.rat 1 4)) :
    fLt (ofQ (Q.rat 370369 500000)) (st.t 1) ∧ fLt (st.t 1) (ofQ (Q.rat 370371 500000)) :=
  mm_cert_sound cert_MM_g_1_4_K5 (by decide) st

/-- One-Matrix Model (g = 1, K = 3): 499/1000 < t_2 < 519/1000. -/
theorem mm_g_1_K3_t2_bounds
    (st : MatrixModelPlanarState F (Q.ofNat 1)) :
    fLt (ofQ (Q.rat 499 1000)) (st.t 1) ∧ fLt (st.t 1) (ofQ (Q.rat 519 1000)) :=
  mm_cert_sound cert_MM_g_1_K3 (by decide) st

/-- One-Matrix Model (g = 1, K = 4): 5157/10000 < t_2 < 5163/10000. -/
theorem mm_g_1_K4_t2_bounds
    (st : MatrixModelPlanarState F (Q.ofNat 1)) :
    fLt (ofQ (Q.rat 5157 10000)) (st.t 1) ∧ fLt (st.t 1) (ofQ (Q.rat 5163 10000)) :=
  mm_cert_sound cert_MM_g_1_K4 (by decide) st

/-- One-Matrix Model (g = 1, K = 5): 51613/100000 < t_2 < 1613/3125. -/
theorem mm_g_1_K5_t2_bounds
    (st : MatrixModelPlanarState F (Q.ofNat 1)) :
    fLt (ofQ (Q.rat 51613 100000)) (st.t 1) ∧ fLt (st.t 1) (ofQ (Q.rat 1613 3125)) :=
  mm_cert_sound cert_MM_g_1_K5 (by decide) st

/-- One-Matrix Model (g = 10, K = 3): 199/1000 < t_2 < 27/125. -/
theorem mm_g_10_K3_t2_bounds
    (st : MatrixModelPlanarState F (Q.ofNat 10)) :
    fLt (ofQ (Q.rat 199 1000)) (st.t 1) ∧ fLt (st.t 1) (ofQ (Q.rat 27 125)) :=
  mm_cert_sound cert_MM_g_10_K3 (by decide) st

/-- One-Matrix Model (g = 10, K = 4): 1061/5000 < t_2 < 533/2500. -/
theorem mm_g_10_K4_t2_bounds
    (st : MatrixModelPlanarState F (Q.ofNat 10)) :
    fLt (ofQ (Q.rat 1061 5000)) (st.t 1) ∧ fLt (st.t 1) (ofQ (Q.rat 533 2500)) :=
  mm_cert_sound cert_MM_g_10_K4 (by decide) st

/-- One-Matrix Model (g = 10, K = 5): 5323/25000 < t_2 < 10649/50000. -/
theorem mm_g_10_K5_t2_bounds
    (st : MatrixModelPlanarState F (Q.ofNat 10)) :
    fLt (ofQ (Q.rat 5323 25000)) (st.t 1) ∧ fLt (st.t 1) (ofQ (Q.rat 10649 50000)) :=
  mm_cert_sound cert_MM_g_10_K5 (by decide) st

-- ============================================================================
-- Part III: Implied Quartic Correlator t_4 = (1 - t_2)/g Bounds
-- ============================================================================

private theorem fNeg_lt_neg_aux {F : Type} [OrderedField F] {a b : F} (h : fLt a b) : fLt (fNeg b) (fNeg a) := by
  have h1 := fAdd_lt_add_left h (fNeg a)
  rw [fAdd_comm (fNeg a) a, fAdd_right_neg] at h1
  have h2 := fAdd_lt_add_left h1 (fNeg b)
  rw [fAdd_zero, fAdd_comm (fNeg a) b, ← fAdd_assoc, fAdd_comm (fNeg b) b, fAdd_right_neg, fZero_add] at h2
  exact h2

/-- From L < t_2 < U and the m = 1 Schwinger–Dyson equation t_2 + g t_4 = 1,
    we deduce (1 - U)/g < t_4 < (1 - L)/g. -/
theorem mm_t4_bounds_from_t2 {g L U : Q} (hg : 0 < g.num)
    (st : MatrixModelPlanarState F g)
    (hbounds : fLt (ofQ L) (st.t 1) ∧ fLt (st.t 1) (ofQ U)) :
    fLt (ofQ (Q.divPos (Q.sub 1 U) g hg)) (st.t 2) ∧
    fLt (st.t 2) (ofQ (Q.divPos (Q.sub 1 L) g hg)) := by
  have hsd := st.loop_eq 1 (by omega)
  simp only [sumF, Nat.sub_self, st.norm, fZero_add, fOne_mul] at hsd
  -- hsd : fAdd (st.t 1) (fMul (ofQ g) (st.t 2)) = fOne
  have ht4 : st.t 2 = fDiv (fSub fOne (st.t 1)) (ofQ g) := by
    have h1 : fMul (ofQ g) (st.t 2) = fSub fOne (st.t 1) := by
      unfold fSub
      rw [← hsd, fAdd_comm (st.t 1), fAdd_assoc, fAdd_right_neg, fAdd_zero]
    have hg_pos : fLt (fZero : F) (ofQ g) := ofQ_pos (decide_eq_true hg)
    unfold fDiv
    rw [← h1, fMul_comm (ofQ g), fMul_assoc, fMul_inv_cancel (Ne.symm (fNe_of_lt hg_pos)), fMul_one]
  rw [ht4, ofQ_divPos, ofQ_divPos]; unfold Q.sub; rw [ofQ_Q_add, ofQ_Q_neg, ofQ_Q_add, ofQ_Q_neg, ofQ_one]
  have hinv_pos : fLt (fZero : F) (fInv (ofQ g)) := fInv_pos (ofQ_pos (decide_eq_true hg))
  constructor
  · unfold fDiv
    apply fMul_lt_mul_of_pos_right _ hinv_pos
    unfold fSub
    exact fAdd_lt_add_left (fNeg_lt_neg_aux hbounds.2) fOne
  · unfold fDiv
    apply fMul_lt_mul_of_pos_right _ hinv_pos
    unfold fSub
    exact fAdd_lt_add_left (fNeg_lt_neg_aux hbounds.1) fOne

/-- Quartic correlator t_4 at g = 1/4 (K = 5): 129629/125000 < t_4 < 129631/125000. -/
theorem mm_g_1_4_K5_t4_bounds (st : MatrixModelPlanarState F (Q.rat 1 4)) :
    fLt (ofQ (Q.rat 129629 125000)) (st.t 2) ∧ fLt (st.t 2) (ofQ (Q.rat 129631 125000)) := by
  have h := mm_t4_bounds_from_t2 (by decide : 0 < (Q.rat 1 4).num) st (mm_g_1_4_K5_t2_bounds st)
  rw [show Q.divPos (Q.sub 1 (Q.rat 370371 500000)) (Q.rat 1 4) (by decide) = Q.rat 129629 125000 from by decide] at h
  rw [show Q.divPos (Q.sub 1 (Q.rat 370369 500000)) (Q.rat 1 4) (by decide) = Q.rat 129631 125000 from by decide] at h
  exact h

/-- Quartic correlator t_4 at g = 1 (K = 5): 1512/3125 < t_4 < 48387/100000. -/
theorem mm_g_1_K5_t4_bounds (st : MatrixModelPlanarState F (Q.ofNat 1)) :
    fLt (ofQ (Q.rat 1512 3125)) (st.t 2) ∧ fLt (st.t 2) (ofQ (Q.rat 48387 100000)) := by
  have h := mm_t4_bounds_from_t2 (by decide : 0 < (Q.ofNat 1).num) st (mm_g_1_K5_t2_bounds st)
  rw [show Q.divPos (Q.sub 1 (Q.rat 1613 3125)) (Q.ofNat 1) (by decide) = Q.rat 1512 3125 from by decide] at h
  rw [show Q.divPos (Q.sub 1 (Q.rat 51613 100000)) (Q.ofNat 1) (by decide) = Q.rat 48387 100000 from by decide] at h
  exact h

/-- Quartic correlator t_4 at g = 10 (K = 5): 39351/500000 < t_4 < 19677/250000. -/
theorem mm_g_10_K5_t4_bounds (st : MatrixModelPlanarState F (Q.ofNat 10)) :
    fLt (ofQ (Q.rat 39351 500000)) (st.t 2) ∧ fLt (st.t 2) (ofQ (Q.rat 19677 250000)) := by
  have h := mm_t4_bounds_from_t2 (by decide : 0 < (Q.ofNat 10).num) st (mm_g_10_K5_t2_bounds st)
  rw [show Q.divPos (Q.sub 1 (Q.rat 10649 50000)) (Q.ofNat 10) (by decide) = Q.rat 39351 500000 from by decide] at h
  rw [show Q.divPos (Q.sub 1 (Q.rat 5323 25000)) (Q.ofNat 10) (by decide) = Q.rat 19677 250000 from by decide] at h
  exact h

end MainTheorems

-- ============================================================================
-- Axiom Audit on All Main Theorems (Must show ZERO sorryAx, ZERO ofReduceBool)
-- ============================================================================
#print axioms aho_g_1_4_energy_lb
#print axioms aho_g_1_energy_lb
#print axioms aho_g_10_energy_lb
#print axioms dw_mu_m2_g_1_energy_lb
#print axioms dw_mu_m5_g_1_energy_lb
#print axioms mm_g_1_4_K3_t2_bounds
#print axioms mm_g_1_4_K4_t2_bounds
#print axioms mm_g_1_4_K5_t2_bounds
#print axioms mm_g_1_K3_t2_bounds
#print axioms mm_g_1_K4_t2_bounds
#print axioms mm_g_1_K5_t2_bounds
#print axioms mm_g_10_K3_t2_bounds
#print axioms mm_g_10_K4_t2_bounds
#print axioms mm_g_10_K5_t2_bounds
#print axioms mm_g_1_4_K5_t4_bounds
#print axioms mm_g_1_K5_t4_bounds
#print axioms mm_g_10_K5_t4_bounds

end BootstrapSOS
