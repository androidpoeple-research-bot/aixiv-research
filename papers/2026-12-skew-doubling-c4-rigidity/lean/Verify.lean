/-
  Verify.lean
  Axiom audit for all 20 exported theorems of the skew-doubling c4 rigidity formalization.
-/
import Statement
import FiberDecomp
import RigidityTower

open SkewDoublingC4

#print axioms c3_skewDouble_exact
#print axioms c4Fiber2_eq_one
#print axioms c4Fiber3_eq_nine
#print axioms c4Fiber4_exact
#print axioms c4_skewDouble_exact
#print axioms c4_skewDouble_mod8
#print axioms c4_skewDouble_mod16_odd
#print axioms c4_skewDouble_mod16_even
#print axioms c3_iterSkewDouble_exact
#print axioms c4_iterSkewDouble_diff
#print axioms c4_iterSkewDouble_mod_tower_all
#print axioms c4_iterSkewDouble_mod_tower_odd
#print axioms c4_iterSkewDouble_sharp_all
#print axioms c4_iterSkewDouble_sharp_odd
#print axioms c4_skewDouble_le_transitive
#print axioms c4_skewDouble_eq_iff_global
#print axioms c4_skewDouble_eq_iff_local
#print axioms sharpness_mod16_k4
#print axioms sharpness_mod32_k5
#print axioms extremal_equality_witnesses
