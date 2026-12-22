import Statement
import Dichotomy
import LratChecker
import FiniteCertificates

/-!
# Axiom Audit for Iterated Generalized Mycielskians & Triangle-Free Separation

Every cited theorem must depend ONLY on standard Lean 4 kernel axioms
(`[propext, Classical.choice, Quot.sound]` or a subset thereof), with ZERO `sorryAx`
and ZERO `Lean.ofReduceBool` (`native_decide`).
-/

open IteratedMycielskian

-- Theorem 1 & Structural Lemmas
#print axioms pullback_good
#print axioms pullback_one_mono
#print axioms one_mono_implies_good
#print axioms walk_no_level0_even
#print axioms walk_apex_level0_len
#print axioms sub_girth_level_parity_one_mono
#print axioms super_girth_good_iff
#print axioms super_girth_one_mono_iff
#print axioms iterMyc_not_good
#print axioms iterMyc_super_girth_separation

-- Verified LRAT Checker Soundness
#print axioms checkLratProof_sound

-- Theorem 2 & Theorem 3 Finite Base Certificates + Master Lifting Theorems
#print axioms m2m2c5_graph_not_good
#print axioms m2m2c5_not_good
#print axioms theorem_2_iterM2_C5_not_good
#print axioms m2m3c5_graph_is_good
#print axioms m2m3c5_is_good
#print axioms m2m3c5_graph_not_one_mono
#print axioms m2m3c5_not_one_mono
#print axioms theorem_3_infinite_triangle_free_separation
