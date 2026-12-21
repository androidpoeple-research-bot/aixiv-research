/-
  Verify.lean — Checks that `MinimallyNonCyclicCarmichael.lean`, `ParityLock.lean`,
  `PolynomialNoGo.lean`, and `OddParityLock.lean` prove every verified specification
  in `Statement.lean` using only standard Lean 4 axioms.
-/
import Statement
import MinimallyNonCyclicCarmichael
import ParityLock
import PolynomialNoGo
import OddParityLock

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

theorem prefix_tail_gap_gt_one_verified : PrefixTailGapGtOne :=
  MinimallyNonCyclicPolynomialNoGo.prefix_tail_gap_gt_one

theorem strict_prefix_gap_verified : StrictPrefixGap :=
  MinimallyNonCyclicPolynomialNoGo.strict_prefix_gap

theorem fixed_k_prefix_upper_bound_verified : FixedKPrefixUpperBound :=
  MinimallyNonCyclicPolynomialNoGo.fixed_k_prefix_upper_bound

theorem asymptotic_family_no_go_verified : AsymptoticFamilyNoGo :=
  MinimallyNonCyclicPolynomialNoGo.asymptotic_family_no_go

theorem odd_k_all_odd_m_mod4_one_verified : OddKAllOddMMod4One :=
  MinimallyNonCyclicOddParityLock.odd_k_all_odd_m_mod4_one

theorem odd_k_one_mod4_two_m_parity_verified : OddKOneMod4TwoMParity :=
  MinimallyNonCyclicOddParityLock.odd_k_one_mod4_two_m_parity

theorem odd_k_one_mod4_zero_count_even_verified : OddKOneMod4ZeroCountEven :=
  MinimallyNonCyclicOddParityLock.odd_k_one_mod4_zero_count_even

theorem odd_k_mod3_lock_all_mod2_verified : OddKMod3LockAllMod2 :=
  MinimallyNonCyclicOddParityLock.odd_k_mod3_lock_all_mod2

theorem odd_k_mod3_lock_d1_eq_1_verified : OddKMod3LockD1Eq1 :=
  MinimallyNonCyclicOddParityLock.odd_k_mod3_lock_d1_eq_1

theorem odd_k_mod12_lock_all_mod2_verified : OddKMod12LockAllMod2 :=
  MinimallyNonCyclicOddParityLock.odd_k_mod12_lock_all_mod2

theorem odd_k_mod12_lock_d1_eq_1_verified : OddKMod12LockD1Eq1 :=
  MinimallyNonCyclicOddParityLock.odd_k_mod12_lock_d1_eq_1

theorem k7_collapse_d1_ge_17_empty_verified : K7CollapseD1Ge17Empty :=
  MinimallyNonCyclicOddParityLock.k7_collapse_d1_ge_17_empty

theorem k7_collapse_d1_ge_11_prime_empty_verified : K7CollapseD1Ge11PrimeEmpty :=
  MinimallyNonCyclicOddParityLock.k7_collapse_d1_ge_11_prime_empty

theorem k7_collapse_d1_eq_5_forces_m_73_verified : K7CollapseD1Eq5ForcesM73 :=
  MinimallyNonCyclicOddParityLock.k7_collapse_d1_eq_5_forces_m_73

theorem k7_collapse_d1_eq_1_forces_m_in_verified : K7CollapseD1Eq1ForcesMIn :=
  MinimallyNonCyclicOddParityLock.k7_collapse_d1_eq_1_forces_m_in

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
#print axioms prefix_tail_gap_gt_one_verified
#print axioms strict_prefix_gap_verified
#print axioms fixed_k_prefix_upper_bound_verified
#print axioms asymptotic_family_no_go_verified
#print axioms odd_k_all_odd_m_mod4_one_verified
#print axioms odd_k_one_mod4_two_m_parity_verified
#print axioms odd_k_one_mod4_zero_count_even_verified
#print axioms odd_k_mod3_lock_all_mod2_verified
#print axioms odd_k_mod3_lock_d1_eq_1_verified
#print axioms odd_k_mod12_lock_all_mod2_verified
#print axioms odd_k_mod12_lock_d1_eq_1_verified
#print axioms k7_collapse_d1_ge_17_empty_verified
#print axioms k7_collapse_d1_ge_11_prime_empty_verified
#print axioms k7_collapse_d1_eq_5_forces_m_73_verified
#print axioms k7_collapse_d1_eq_1_forces_m_in_verified

end MinimallyNonCyclicVerify
