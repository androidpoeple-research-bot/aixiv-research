/-
  Verify.lean — Checks that `MinimallyNonCyclicCarmichael.lean` and `ParityLock.lean`
  prove every verified specification in `Statement.lean` using only standard Lean 4 axioms.
-/
import Statement
import MinimallyNonCyclicCarmichael
import ParityLock

namespace MinimallyNonCyclicVerify

open MinimallyNonCyclicStatement

theorem k3_carmichael_classification_verified : K3CarmichaelClassification := by
  intro d1 d2 d3 hd1 h12 h23 hg12 hg13 hg23 hp1 hp2 hp3 hdvd
  exact MinimallyNonCyclicCarmichael.k3_carmichael_classification
    d1 d2 d3 hd1 h12 h23 hg12 hg13 hg23 hp1 hp2 hp3 hdvd

theorem k4_primality_free_empty_verified : K4PrimalityFreeEmpty := by
  intro d1 d2 d3 d4 hd1 h12 h23 h34 hg12 hg13 hg14 hg23 hg24 hg34 hdvd
  exact MinimallyNonCyclicCarmichael.k4_primality_free_empty
    d1 d2 d3 d4 hd1 h12 h23 h34 hg12 hg13 hg14 hg23 hg24 hg34 hdvd

theorem k4_carmichael_empty_zero_search_verified : K4CarmichaelEmptyZeroSearch := by
  intro d1 d2 d3 d4 hd1 h12 h23 h34 hg12 hg13 hg14 hg23 hg24 hg34 hp1 hp2 hp3 hp4 hdvd
  exact MinimallyNonCyclicParityLock.k4_carmichael_empty_zero_search
    d1 d2 d3 d4 hd1 h12 h23 h34 hg12 hg13 hg14 hg23 hg24 hg34 hp1 hp2 hp3 hp4 hdvd

theorem even_k_all_odd_verified : EvenKAllOdd :=
  MinimallyNonCyclicParityLock.even_k_all_odd

theorem even_k_no_mod3_zero_verified : EvenKNoMod3Zero :=
  MinimallyNonCyclicParityLock.even_k_no_mod3_zero

theorem even_k_gcd_six_eq_one_verified : EvenKGcdSixEqOne :=
  MinimallyNonCyclicParityLock.even_k_gcd_six_eq_one

theorem even_k_quotient_even_verified : EvenKQuotientEven :=
  MinimallyNonCyclicParityLock.even_k_quotient_even

theorem even_k_prime_mod6_five_verified : EvenKPrimeMod6Five :=
  MinimallyNonCyclicParityLock.even_k_prime_mod6_five

theorem even_k_quotient_mod6_gt1_verified : EvenKQuotientMod6Gt1 :=
  MinimallyNonCyclicParityLock.even_k_quotient_mod6_gt1

theorem even_k_quotient_mod6_eq1_verified : EvenKQuotientMod6Eq1 :=
  MinimallyNonCyclicParityLock.even_k_quotient_mod6_eq1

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
#print axioms k4_carmichael_empty_zero_search_verified
#print axioms even_k_all_odd_verified
#print axioms even_k_no_mod3_zero_verified
#print axioms even_k_gcd_six_eq_one_verified
#print axioms even_k_quotient_even_verified
#print axioms even_k_prime_mod6_five_verified
#print axioms even_k_quotient_mod6_gt1_verified
#print axioms even_k_quotient_mod6_eq1_verified
#print axioms witness_561_verified
#print axioms witness_6601_verified
#print axioms witness_lucas_2015_verified
#print axioms witness_lucas_30222023_verified
#print axioms witness_lucas_193849487_verified

end MinimallyNonCyclicVerify
