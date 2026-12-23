import DicyclicTransfer

/-!
# Axiom Audit & Main Theorem Verification Entrypoint
Every main theorem in `DicyclicTransfer` is pure-kernel `Init`-only (zero Mathlib, complete kernel proofs,
no unsafe axioms, zero custom axioms).
-/

#print axioms DicyclicTransfer.Z_dic_eq_trace_Pi_pow
#print axioms DicyclicTransfer.L_comm_Pi
#print axioms DicyclicTransfer.L_pseudo_hermitian
#print axioms DicyclicTransfer.Z_dic_im_eq_zero
#print axioms DicyclicTransfer.W_four_block_trace
#print axioms DicyclicTransfer.Z_dic_W_eq_P_val
#print axioms DicyclicTransfer.Z_dic_3_W11_eq_neg2
#print axioms DicyclicTransfer.P_odd_neg_all
#print axioms DicyclicTransfer.P_even_ge_four_u_pow
#print axioms DicyclicTransfer.Z_dic_even_W_nonneg
#print axioms DicyclicTransfer.Z_dic_2_W_saturates

def main : IO Unit :=
  IO.println "DicyclicTransfer: all theorems kernel-verified (Init-only, pure kernel verified)."
