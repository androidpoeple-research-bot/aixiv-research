import AbTerrace

/-!
# Axiom Audit for `AbTerrace`
Verifies that all main theorems depend only on standard Lean 4 axioms
(`propext`, `Quot.sound`, `Classical.choice` at most; no `sorryAx`, no `Lean.ofReduceBool`).
-/

#print axioms AbTerrace.shift_preserves_biDistinct
#print axioms AbTerrace.diffs_nonzero
#print axioms AbTerrace.a_last_eq_sumAll
#print axioms AbTerrace.sumAll_ne_zero
#print axioms AbTerrace.sums_nonzero
#print axioms AbTerrace.terrace_quad_hom_identity
#print axioms AbTerrace.sylow2_quotient_obstruction
#print axioms AbTerrace.sylow3_quotient_obstruction
#print axioms AbTerrace.cyclic_mod12_obstruction
#print axioms AbTerrace.exists_terrace_z2
#print axioms AbTerrace.exists_terrace_z10
#print axioms AbTerrace.exists_terrace_z14
#print axioms AbTerrace.exists_terrace_z22
#print axioms AbTerrace.exists_terrace_z26
#print axioms AbTerrace.exists_terrace_z2z3z3
#print axioms AbTerrace.no_terrace_zmod18
#print axioms AbTerrace.order18_group_structure_separation
-- Theorem A
#print axioms AbTerrace.piA_maps_nonzero
#print axioms AbTerrace.piA_inj
#print axioms AbTerrace.diffA_parity
#print axioms AbTerrace.diffA_nonzero
#print axioms AbTerrace.diffA_inj
#print axioms AbTerrace.sumA_parity
#print axioms AbTerrace.sumA_nonzero
#print axioms AbTerrace.sumA_inj
#print axioms AbTerrace.piA_is_scm
#print axioms AbTerrace.valid_slope_implies_coprime_6
#print axioms AbTerrace.exists_valid_slope
-- Theorem B
#print axioms AbTerrace.no_two_swap_scm
#print axioms AbTerrace.no_three_swap_scm
#print axioms AbTerrace.no_two_edge_reversal_splice
#print axioms AbTerrace.gaussian_four_swap_preserves_ds
#print axioms AbTerrace.eisenstein_six_swap_preserves_ds
-- Theorem C
#print axioms AbTerrace.coset_shift_preserves_scm
#print axioms AbTerrace.fam3_inner_path_is_pred
