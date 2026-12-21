/-
  Verify.lean — Checks that `MinimallyNonCyclicCarmichael.lean` proves every
  verified specification in `Statement.lean` using only standard Lean 4 axioms.
-/
import Statement
import MinimallyNonCyclicCarmichael

namespace MinimallyNonCyclicVerify

open MinimallyNonCyclicStatement

private theorem natPrime_eq (p : Nat) :
    NatPrime p ↔ MinimallyNonCyclicCarmichael.NatPrime p :=
  Iff.rfl

theorem k3_carmichael_classification_verified : K3CarmichaelClassification := by
  intro d1 d2 d3 hd1 h12 h23 hg12 hg13 hg23 hp1 hp2 hp3 hdvd
  exact MinimallyNonCyclicCarmichael.k3_carmichael_classification
    d1 d2 d3 hd1 h12 h23 hg12 hg13 hg23 hp1 hp2 hp3 hdvd

theorem k4_primality_free_empty_verified : K4PrimalityFreeEmpty := by
  intro d1 d2 d3 d4 hd1 h12 h23 h34 hg12 hg13 hg14 hg23 hg24 hg34 hdvd
  exact MinimallyNonCyclicCarmichael.k4_primality_free_empty
    d1 d2 d3 d4 hd1 h12 h23 h34 hg12 hg13 hg14 hg23 hg24 hg34 hdvd

theorem witness_561_verified : Witness561 :=
  MinimallyNonCyclicCarmichael.witness_561

theorem witness_6601_verified : Witness6601 :=
  MinimallyNonCyclicCarmichael.witness_6601

theorem witness_lucas_2015_verified : WitnessLucas2015 :=
  MinimallyNonCyclicCarmichael.witness_lucas_2015

theorem witness_lucas_30222023_verified : WitnessLucas30222023 :=
  MinimallyNonCyclicCarmichael.witness_lucas_30222023

theorem witness_lucas_193849487_verified : WitnessLucas193849487 :=
  MinimallyNonCyclicCarmichael.witness_lucas_193849487

#print axioms k3_carmichael_classification_verified
#print axioms k4_primality_free_empty_verified
#print axioms witness_561_verified
#print axioms witness_6601_verified
#print axioms witness_lucas_2015_verified
#print axioms witness_lucas_30222023_verified
#print axioms witness_lucas_193849487_verified

end MinimallyNonCyclicVerify
