import PeakSourceOrientation
import SeparationLift
import UnsatRefutation

/-!
# Verification Entrypoint & Axiom Audit

Verifies every main theorem of the paper and prints its exact axiom dependencies
(must be strictly within `{propext, Classical.choice, Quot.sound}` — zero `sorryAx`,
zero `Lean.ofReduceBool` / `native_decide`).
-/

#print axioms GoodnessThreshold.peakSourceOrientation_is_good
#print axioms GoodnessThreshold.critical_boundary_good
#print axioms GoodnessThreshold.critical_boundary_separation
#print axioms GoodnessThreshold.super_girth_sequence_separation
#print axioms GoodnessThreshold.m2_m2_c5_not_good
#print axioms GoodnessThreshold.m3_m3_c7_not_good
#print axioms GoodnessThreshold.m3_m4_c7_not_good
#print axioms GoodnessThreshold.m1_m1_c3_good
#print axioms GoodnessThreshold.exact_goodness_threshold_r1_r2_r3
