import UniversalKDeck.MagnusAlgebra
import UniversalKDeck.CommutatorLift
import UniversalKDeck.LyndonLieRank
import UniversalKDeck.DyadicLowerBound

/-!
# Verification & Axiom Audit Entrypoint (`Verify.lean`)

Checks all key constants by `rfl` and prints exact axioms of the main theorems.
-/

namespace UniversalKDeck

theorem K_exact_2 : K_exact 2 = 5 := rfl
theorem K_exact_3 : K_exact 3 = 33 := rfl
theorem K_exact_4 : K_exact 4 = 175 := rfl
theorem K_exact_5 : K_exact 5 = 857 := rfl

#print axioms universal_kdeck_lower_bound
#print axioms universal_kdeck_cardinality_lower_bound

end UniversalKDeck
