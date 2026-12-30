/-
  Verify.lean — Master verification and axiom-audit entry point for
  "Sharp Quantitative Stability and Equality Rigidity for Tournament Seidel Switching"
  in pure-Init Lean 4.37.1.
-/
import Statement
import Stability
import EqualityRigidity

namespace TournamentSwitchingStability

open Tournament

-- Main exported theorems:
#check @Tournament.delta_identity_add
#check @Tournament.delta_eq_deltaDirect
#check @Tournament.delta_switch
#check @Tournament.delta_parity
#check @Tournament.delta_sourceLast_decomp
#check @Tournament.delta_eq_zero_iff_switching_transitive
#check @Tournament.c3_switch_transitive_ge
#check @Tournament.delta_stability_gap
#check @Tournament.skew_doubling_second_max_barrier
#check @Tournament.delta_eq_gap_iff_switching_unique_c3
#check @Tournament.singleArcRev_c3
#check @Tournament.singleArcRev_c4
#check @Tournament.singleArcRev_delta
#check @Tournament.singleArcRev_delta_eq_zero_iff
#check @Tournament.singleArcRev_delta_eq_gap_iff

-- Axiom audits (every theorem must depend only on standard Lean axioms):
#print axioms Tournament.delta_identity_add
#print axioms Tournament.delta_eq_deltaDirect
#print axioms Tournament.delta_switch
#print axioms Tournament.delta_parity
#print axioms Tournament.delta_sourceLast_decomp
#print axioms Tournament.delta_eq_zero_iff_switching_transitive
#print axioms Tournament.c3_switch_transitive_ge
#print axioms Tournament.delta_stability_gap
#print axioms Tournament.skew_doubling_second_max_barrier
#print axioms Tournament.delta_eq_gap_iff_switching_unique_c3
#print axioms Tournament.singleArcRev_c3
#print axioms Tournament.singleArcRev_c4
#print axioms Tournament.singleArcRev_delta
#print axioms Tournament.singleArcRev_delta_eq_zero_iff
#print axioms Tournament.singleArcRev_delta_eq_gap_iff

end TournamentSwitchingStability
