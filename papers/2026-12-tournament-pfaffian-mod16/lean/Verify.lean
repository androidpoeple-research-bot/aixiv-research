import TournamentPfaffianMod16

open TournamentPfaffianMod16

-- Theorem 1: Canonical Signed Pfaffian Relabeling Invariance & Arc-Flip Parity Law
#print axioms pStar_swap_adj
#print axioms pStar_applySwaps
#print axioms pStar_flip_add

-- Theorem 2: Universal Mod-16 Pfaffian Congruence, Mod-32 Determinant Law, & Near-Regular Corollary
#print axioms pStar_mod16
#print axioms pStar_sq_mod32
#print axioms near_regular_c3_exact
#print axioms near_regular_pStar_mod16
#print axioms near_regular_pStar_sq_mod32

-- Theorem 3: Universal Skew-Doubling Pfaffian Sign Invariance & Exact 4-Cycle Parity Law
#print axioms skewDouble_isTournament
#print axioms skewDouble_nearRegular
#print axioms skewDouble_mul_inv
#print axioms skewDouble_pf
#print axioms skewDouble_invCount
#print axioms skewDouble_pStar
#print axioms skewDouble_c4_parity
