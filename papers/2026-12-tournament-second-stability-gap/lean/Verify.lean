/-
  Verify.lean — Master verification and axiom-audit entry point for
  "Second Quantitative Stability Gap, Equality Rigidity, and k=6 Fiber Collapse
   for Tournament Seidel Switching"
  in pure-Init Lean 4.37.1 (zero Mathlib, zero sorry, zero native_decide).
-/
import SecondGap

namespace TournamentSecondStability
open Tournament

#check @delta_identity_add
#check @delta_eq_deltaDirect
#check @delta_switch
#check @delta_parity
#check @delta_sourceLast_decomp
#check @delta_eq_zero_iff_switching_transitive
#check @c3_switch_transitive_ge
#check @delta_stability_gap
#check @delta_eq_gap_iff_switching_unique_c3
#check @c3_le_sub_two_of_invCount_eq_one
#check @invCount_ge_sub_two_of_invCount_neg_eq_one
#check @invCount_ge_sub_two_of_boundary_mask
#check @c3_switch_transitive_second_gap
#check @c3_switch_unique_c3_gap
#check @delta_five_dichotomy
#check @delta_second_stability_gap
#check @skew_doubling_third_max_barrier
#check @delta_eq_second_gap_of_switching_s4
#check @singleArcRev_delta_eq_second_gap_iff

#print axioms delta_identity_add
#print axioms delta_eq_deltaDirect
#print axioms delta_switch
#print axioms delta_parity
#print axioms delta_sourceLast_decomp
#print axioms delta_eq_zero_iff_switching_transitive
#print axioms c3_switch_transitive_ge
#print axioms delta_stability_gap
#print axioms delta_eq_gap_iff_switching_unique_c3
#print axioms c3_le_sub_two_of_invCount_eq_one
#print axioms invCount_ge_sub_two_of_invCount_neg_eq_one
#print axioms invCount_ge_sub_two_of_boundary_mask
#print axioms c3_switch_transitive_second_gap
#print axioms c3_switch_unique_c3_gap
#print axioms delta_five_dichotomy
#print axioms delta_second_stability_gap
#print axioms skew_doubling_third_max_barrier
#print axioms delta_eq_second_gap_of_switching_s4
#print axioms singleArcRev_delta_eq_second_gap_iff

end TournamentSecondStability
