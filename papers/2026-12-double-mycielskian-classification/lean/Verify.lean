import Statement
import Dichotomy
import SubGirthDouble
import SingleStepWedge
import StaircaseWedge
import Obstruction
import Classification

/-!
# Axiom & Export Verification Audit (`Verify.lean`)

Prints the exact kernel axiom footprint of every exported main theorem.
Expected: only standard Lean 4 kernel axioms (`propext`, `Quot.sound`, optionally `Classical.choice`);
strictly ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`.
-/

#print axioms DoubleMycielskian.universal_sub_girth_double_mycielskian
#print axioms DoubleMycielskian.single_step_wedge_one_mono
#print axioms DoubleMycielskian.critical_double_sufficient
#print axioms DoubleMycielskian.critical_double_necessary
#print axioms DoubleMycielskian.critical_double_threshold
#print axioms DoubleMycielskian.complete_classification_double_mycielskian
