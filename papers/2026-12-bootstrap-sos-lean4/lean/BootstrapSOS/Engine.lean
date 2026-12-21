/-
  BootstrapSOS/Engine.lean
  Complete pure-kernel algebraic soundness proofs (zero sorry, zero native_decide, zero Mathlib):
    - OrderedField ring/order arithmetic and exact rational embedding homomorphism `ofQ`.
    - Exact polynomial ring homomorphism `evalPoly` and Bernstein expansion theorem `bernstein_eval_eq`.
    - Soundness of exact HHK recursion polynomials and QM Hankel-SOS certificates (`qm_cert_sound`).
    - Soundness of exact planar Schwinger–Dyson polynomials and 0D 1-Matrix Model certificates (`mm_cert_sound`).
-/
import BootstrapSOS.Statements

namespace BootstrapSOS

section OrderedFieldLemmas

variable {F : Type} [OrderedField F]

theorem fAdd_assoc (a b c : F) : fAdd (fAdd a b) c = fAdd a (fAdd b c) :=
  OrderedField.add_assoc a b c

theorem fAdd_comm (a b : F) : fAdd a b = fAdd b a :=
  OrderedField.add_comm a b

theorem fZero_add (a : F) : fAdd fZero a = a :=
  OrderedField.zero_add a

theorem fAdd_zero (a : F) : fAdd a fZero = a := by
  rw [fAdd_comm, fZero_add]

theorem fAdd_left_neg (a : F) : fAdd (fNeg a) a = fZero :=
  OrderedField.add_left_neg a

theorem fAdd_right_neg (a : F) : fAdd a (fNeg a) = fZero := by
  rw [fAdd_comm, fAdd_left_neg]

theorem fMul_assoc (a b c : F) : fMul (fMul a b) c = fMul a (fMul b c) :=
  OrderedField.mul_assoc a b c

theorem fMul_comm (a b : F) : fMul a b = fMul b a :=
  OrderedField.mul_comm a b

theorem fOne_mul (a : F) : fMul fOne a = a :=
  OrderedField.one_mul a

theorem fMul_one (a : F) : fMul a fOne = a := by
  rw [fMul_comm, fOne_mul]

theorem fLeft_distrib (a b c : F) : fMul a (fAdd b c) = fAdd (fMul a b) (fMul a c) :=
  OrderedField.left_distrib a b c

theorem fRight_distrib (a b c : F) : fMul (fAdd a b) c = fAdd (fMul a c) (fMul b c) := by
  rw [fMul_comm, fLeft_distrib, fMul_comm c a, fMul_comm c b]

theorem fAdd_left_cancel {a b c : F} (h : fAdd a b = fAdd a c) : b = c := by
  have h1 := congrArg (fAdd (fNeg a)) h
  rw [← fAdd_assoc, ← fAdd_assoc, fAdd_left_neg, fZero_add, fZero_add] at h1
  exact h1

theorem fAdd_right_cancel {a b c : F} (h : fAdd a c = fAdd b c) : a = b := by
  rw [fAdd_comm a c, fAdd_comm b c] at h
  exact fAdd_left_cancel h

theorem fNeg_eq_of_add_eq_zero {a b : F} (h : fAdd a b = fZero) : b = fNeg a := by
  apply fAdd_left_cancel (a := a)
  rw [h, fAdd_right_neg]

theorem fNeg_zero : fNeg (fZero : F) = fZero := by
  symm; exact fNeg_eq_of_add_eq_zero (fZero_add fZero)

theorem fNeg_neg (a : F) : fNeg (fNeg a) = a := by
  symm; exact fNeg_eq_of_add_eq_zero (fAdd_left_neg a)

theorem fNeg_add (a b : F) : fNeg (fAdd a b) = fAdd (fNeg a) (fNeg b) := by
  symm
  apply fNeg_eq_of_add_eq_zero
  calc fAdd (fAdd a b) (fAdd (fNeg a) (fNeg b))
      = fAdd a (fAdd b (fAdd (fNeg a) (fNeg b))) := fAdd_assoc _ _ _
    _ = fAdd a (fAdd (fNeg a) (fAdd b (fNeg b))) := by
        rw [← fAdd_assoc b, fAdd_comm b (fNeg a), fAdd_assoc]
    _ = fAdd a (fAdd (fNeg a) fZero) := by rw [fAdd_right_neg]
    _ = fAdd a (fNeg a) := by rw [fAdd_zero]
    _ = fZero := fAdd_right_neg a

theorem fZero_mul (a : F) : fMul fZero a = fZero := by
  have h : fAdd (fMul fZero a) (fMul fZero a) = fAdd (fMul fZero a) fZero := by
    rw [← fRight_distrib, fZero_add, fAdd_zero]
  exact fAdd_left_cancel h

theorem fMul_zero (a : F) : fMul a fZero = fZero := by
  rw [fMul_comm, fZero_mul]

theorem fNeg_mul (a b : F) : fMul (fNeg a) b = fNeg (fMul a b) := by
  apply fNeg_eq_of_add_eq_zero
  rw [← fRight_distrib, fAdd_right_neg, fZero_mul]

theorem fMul_neg (a b : F) : fMul a (fNeg b) = fNeg (fMul a b) := by
  rw [fMul_comm, fNeg_mul, fMul_comm]

theorem fSub_self (a : F) : fSub a a = fZero := fAdd_right_neg a

theorem fSub_zero (a : F) : fSub a fZero = a := by
  unfold fSub; rw [fNeg_zero, fAdd_zero]

theorem fZero_sub (a : F) : fSub fZero a = fNeg a := by
  unfold fSub; rw [fZero_add]

theorem fSub_add_cancel (a b : F) : fAdd (fSub a b) b = a := by
  unfold fSub; rw [fAdd_assoc, fAdd_left_neg, fAdd_zero]

theorem fAdd_sub_cancel (a b : F) : fSub (fAdd a b) b = a := by
  unfold fSub; rw [fAdd_assoc, fAdd_right_neg, fAdd_zero]

theorem fMul_sub (a b c : F) : fMul a (fSub b c) = fSub (fMul a b) (fMul a c) := by
  unfold fSub; rw [fLeft_distrib, fMul_neg]

theorem fSub_mul (a b c : F) : fMul (fSub a b) c = fSub (fMul a c) (fMul b c) := by
  unfold fSub; rw [fRight_distrib, fNeg_mul]

theorem fMul_inv_cancel {a : F} (h : a ≠ fZero) : fMul a (fInv a) = fOne :=
  OrderedField.mul_inv_cancel a h

theorem fInv_mul_cancel {a : F} (h : a ≠ fZero) : fMul (fInv a) a = fOne := by
  rw [fMul_comm]; exact fMul_inv_cancel h

theorem fMul_left_cancel {a b c : F} (ha : a ≠ fZero) (h : fMul a b = fMul a c) : b = c := by
  have h1 := congrArg (fMul (fInv a)) h
  rw [← fMul_assoc, ← fMul_assoc, fInv_mul_cancel ha, fOne_mul, fOne_mul] at h1
  exact h1

theorem fMul_ne_zero {a b : F} (ha : a ≠ fZero) (hb : b ≠ fZero) : fMul a b ≠ fZero := by
  intro h
  have h1 : fMul a b = fMul a fZero := by rw [h, fMul_zero]
  exact hb (fMul_left_cancel ha h1)

theorem fDiv_mul_cancel {a b : F} (hb : b ≠ fZero) : fMul (fDiv a b) b = a := by
  unfold fDiv; rw [fMul_assoc, fInv_mul_cancel hb, fMul_one]

theorem fMul_div_cancel {a b : F} (hb : b ≠ fZero) : fDiv (fMul a b) b = a := by
  unfold fDiv; rw [fMul_assoc, fMul_inv_cancel hb, fMul_one]

theorem fDiv_eq_div {a b c d : F} (hb : b ≠ fZero) (hd : d ≠ fZero)
    (h : fMul a d = fMul c b) : fDiv a b = fDiv c d := by
  apply fMul_left_cancel (a := fMul b d) (fMul_ne_zero hb hd)
  calc fMul (fMul b d) (fDiv a b)
      = fMul d (fMul (fDiv a b) b) := by rw [fMul_comm b d, fMul_assoc, fMul_comm b (fDiv a b)]
    _ = fMul d a := by rw [fDiv_mul_cancel hb]
    _ = fMul a d := fMul_comm d a
    _ = fMul c b := h
    _ = fMul b c := fMul_comm c b
    _ = fMul b (fMul (fDiv c d) d) := by rw [fDiv_mul_cancel hd]
    _ = fMul (fMul b d) (fDiv c d) := by rw [fMul_assoc, fMul_comm (fDiv c d) d, ← fMul_assoc]

theorem fDiv_add_div {a b c d : F} (hb : b ≠ fZero) (hd : d ≠ fZero) :
    fAdd (fDiv a b) (fDiv c d) = fDiv (fAdd (fMul a d) (fMul c b)) (fMul b d) := by
  apply fMul_left_cancel (a := fMul b d) (fMul_ne_zero hb hd)
  rw [fMul_comm (fMul b d) (fDiv _ _), fDiv_mul_cancel (fMul_ne_zero hb hd)]
  rw [fMul_comm (fMul b d)]
  rw [fRight_distrib]
  have h1 : fMul (fDiv a b) (fMul b d) = fMul a d := by
    rw [← fMul_assoc, fDiv_mul_cancel hb]
  have h2 : fMul (fDiv c d) (fMul b d) = fMul c b := by
    rw [fMul_comm b d, ← fMul_assoc, fDiv_mul_cancel hd]
  rw [h1, h2]

theorem fDiv_mul_div {a b c d : F} (hb : b ≠ fZero) (hd : d ≠ fZero) :
    fMul (fDiv a b) (fDiv c d) = fDiv (fMul a c) (fMul b d) := by
  apply fMul_left_cancel (a := fMul b d) (fMul_ne_zero hb hd)
  rw [fMul_comm (fMul b d) (fDiv _ _), fDiv_mul_cancel (fMul_ne_zero hb hd)]
  rw [fMul_comm (fMul b d)]
  calc fMul (fMul (fDiv a b) (fDiv c d)) (fMul b d)
      = fMul (fMul (fDiv a b) b) (fMul (fDiv c d) d) := by
        rw [fMul_assoc, fMul_assoc, ← fMul_assoc (fDiv c d) b d, fMul_comm (fDiv c d) b,
            fMul_assoc b (fDiv c d) d, ← fMul_assoc (fDiv a b) b]
    _ = fMul a c := by rw [fDiv_mul_cancel hb, fDiv_mul_cancel hd]

theorem fNeg_div (a b : F) : fNeg (fDiv a b) = fDiv (fNeg a) b := by
  unfold fDiv; rw [fNeg_mul]

-- Order lemmas
theorem fLe_refl (a : F) : fLe a a := OrderedField.le_refl a
theorem fLe_trans {a b c : F} (h1 : fLe a b) (h2 : fLe b c) : fLe a c := OrderedField.le_trans h1 h2
theorem fLe_total (a b : F) : fLe a b ∨ fLe b a := OrderedField.le_total a b
theorem fLt_iff {a b : F} : fLt a b ↔ fLe a b ∧ ¬ fLe b a := OrderedField.lt_iff_le_not_le a b

theorem fLt_irrefl (a : F) : ¬ fLt a a := by
  intro h; exact (fLt_iff.mp h).2 (fLe_refl a)

theorem fLe_of_lt {a b : F} (h : fLt a b) : fLe a b := (fLt_iff.mp h).1

theorem fNot_le_of_lt {a b : F} (h : fLt a b) : ¬ fLe b a := (fLt_iff.mp h).2

theorem fLt_of_not_le {a b : F} (h : ¬ fLe b a) : fLt a b := by
  rcases fLe_total a b with hab | hba
  · exact fLt_iff.mpr ⟨hab, h⟩
  · exact absurd hba h

theorem fNe_of_lt {a b : F} (h : fLt a b) : a ≠ b := by
  intro heq; subst heq; exact fLt_irrefl a h

theorem fLt_trans {a b c : F} (h1 : fLt a b) (h2 : fLt b c) : fLt a c := by
  apply fLt_iff.mpr
  refine ⟨fLe_trans (fLe_of_lt h1) (fLe_of_lt h2), ?_⟩
  intro hca
  exact fNot_le_of_lt h1 (fLe_trans (fLe_of_lt h2) hca)

theorem fLt_of_le_of_lt {a b c : F} (h1 : fLe a b) (h2 : fLt b c) : fLt a c := by
  apply fLt_iff.mpr
  refine ⟨fLe_trans h1 (fLe_of_lt h2), ?_⟩
  intro hca
  exact fNot_le_of_lt h2 (fLe_trans hca h1)

theorem fLt_of_lt_of_le {a b c : F} (h1 : fLt a b) (h2 : fLe b c) : fLt a c := by
  apply fLt_iff.mpr
  refine ⟨fLe_trans (fLe_of_lt h1) h2, ?_⟩
  intro hca
  exact fNot_le_of_lt h1 (fLe_trans h2 hca)

theorem fAdd_le_add_left {a b : F} (h : fLe a b) (c : F) : fLe (fAdd c a) (fAdd c b) :=
  OrderedField.add_le_add_left h c

theorem fAdd_le_add_right {a b : F} (h : fLe a b) (c : F) : fLe (fAdd a c) (fAdd b c) := by
  rw [fAdd_comm a c, fAdd_comm b c]; exact fAdd_le_add_left h c

theorem fAdd_le_add {a b c d : F} (h1 : fLe a b) (h2 : fLe c d) : fLe (fAdd a c) (fAdd b d) :=
  fLe_trans (fAdd_le_add_right h1 c) (fAdd_le_add_left h2 b)

theorem fAdd_lt_add_left {a b : F} (h : fLt a b) (c : F) : fLt (fAdd c a) (fAdd c b) := by
  apply fLt_iff.mpr
  refine ⟨fAdd_le_add_left (fLe_of_lt h) c, ?_⟩
  intro hle
  have h2 := fAdd_le_add_left hle (fNeg c)
  rw [← fAdd_assoc, ← fAdd_assoc, fAdd_left_neg, fZero_add, fZero_add] at h2
  exact fNot_le_of_lt h h2

theorem fAdd_lt_add_right {a b : F} (h : fLt a b) (c : F) : fLt (fAdd a c) (fAdd b c) := by
  rw [fAdd_comm a c, fAdd_comm b c]; exact fAdd_lt_add_left h c

theorem fAdd_pos_of_pos_of_nonneg {a b : F} (ha : fLt fZero a) (hb : fLe fZero b) :
    fLt fZero (fAdd a b) := by
  have h1 : fLe a (fAdd a b) := by
    have := fAdd_le_add_left hb a
    rw [fAdd_zero] at this
    exact this
  exact fLt_of_lt_of_le ha h1

theorem fAdd_pos_of_nonneg_of_pos {a b : F} (ha : fLe fZero a) (hb : fLt fZero b) :
    fLt fZero (fAdd a b) := by
  rw [fAdd_comm]; exact fAdd_pos_of_pos_of_nonneg hb ha

theorem fAdd_nonneg {a b : F} (ha : fLe fZero a) (hb : fLe fZero b) :
    fLe fZero (fAdd a b) := by
  have h := fAdd_le_add ha hb
  rw [fZero_add] at h; exact h

theorem fSub_nonneg_of_le {a b : F} (h : fLe a b) : fLe fZero (fSub b a) := by
  have h1 := fAdd_le_add_right h (fNeg a)
  rw [fAdd_right_neg] at h1; exact h1

theorem fSub_pos_of_lt {a b : F} (h : fLt a b) : fLt fZero (fSub b a) := by
  have h1 := fAdd_lt_add_right h (fNeg a)
  rw [fAdd_right_neg] at h1; exact h1

theorem fLe_of_sub_nonneg {a b : F} (h : fLe fZero (fSub b a)) : fLe a b := by
  have h1 := fAdd_le_add_right h a
  rw [fZero_add, fSub_add_cancel] at h1; exact h1

theorem fLt_of_sub_pos {a b : F} (h : fLt fZero (fSub b a)) : fLt a b := by
  have h1 := fAdd_lt_add_right h a
  rw [fZero_add, fSub_add_cancel] at h1; exact h1

theorem fNeg_nonpos_of_nonneg {a : F} (h : fLe fZero a) : fLe (fNeg a) fZero := by
  have h1 := fAdd_le_add_right h (fNeg a)
  rw [fZero_add, fAdd_right_neg] at h1; exact h1

theorem fNeg_neg_of_pos {a : F} (h : fLt fZero a) : fLt (fNeg a) fZero := by
  have h1 := fAdd_lt_add_right h (fNeg a)
  rw [fZero_add, fAdd_right_neg] at h1; exact h1

theorem fMul_nonneg {a b : F} (ha : fLe fZero a) (hb : fLe fZero b) : fLe fZero (fMul a b) :=
  OrderedField.mul_nonneg ha hb

theorem fMul_pos {a b : F} (ha : fLt fZero a) (hb : fLt fZero b) : fLt fZero (fMul a b) :=
  OrderedField.mul_pos ha hb

theorem fMul_le_mul_of_nonneg_right {a b c : F} (h : fLe a b) (hc : fLe fZero c) :
    fLe (fMul a c) (fMul b c) := by
  apply fLe_of_sub_nonneg
  rw [← fSub_mul]
  exact fMul_nonneg (fSub_nonneg_of_le h) hc

theorem fMul_lt_mul_of_pos_right {a b c : F} (h : fLt a b) (hc : fLt fZero c) :
    fLt (fMul a c) (fMul b c) := by
  apply fLt_of_sub_pos
  rw [← fSub_mul]
  exact fMul_pos (fSub_pos_of_lt h) hc

theorem fInv_pos {a : F} (ha : fLt fZero a) : fLt fZero (fInv a) := by
  apply fLt_of_not_le
  intro hle
  have hneg : fLe fZero (fNeg (fInv a)) := by
    have h1 := fAdd_le_add_right hle (fNeg (fInv a))
    rw [fAdd_right_neg, fZero_add] at h1; exact h1
  have hprod := fMul_nonneg (fLe_of_lt ha) hneg
  rw [fMul_neg, fMul_inv_cancel (Ne.symm (fNe_of_lt ha))] at hprod
  have h1 : fLe (fOne : F) fZero := by
    have := fAdd_le_add_left hprod fOne
    rw [fAdd_zero, fAdd_right_neg] at this; exact this
  exact fNot_le_of_lt (OrderedField.zero_lt_one (F := F)) h1

theorem fDiv_pos {a b : F} (ha : fLt fZero a) (hb : fLt fZero b) : fLt fZero (fDiv a b) :=
  fMul_pos ha (fInv_pos hb)

theorem fDiv_nonneg {a b : F} (ha : fLe fZero a) (hb : fLt fZero b) : fLe fZero (fDiv a b) :=
  fMul_nonneg ha (fLe_of_lt (fInv_pos hb))

theorem fPow_nonneg {x : F} (hx : fLe fZero x) : ∀ n : Nat, fLe fZero (fPow x n)
  | 0 => fLe_of_lt OrderedField.zero_lt_one
  | n + 1 => fMul_nonneg hx (fPow_nonneg hx n)

theorem fPow_pos {x : F} (hx : fLt fZero x) : ∀ n : Nat, fLt fZero (fPow x n)
  | 0 => OrderedField.zero_lt_one
  | n + 1 => fMul_pos hx (fPow_pos hx n)

theorem fPow_add (x : F) (m n : Nat) : fPow x (m + n) = fMul (fPow x m) (fPow x n) := by
  induction m with
  | zero => simp [fPow, fOne_mul]
  | succ k ih =>
    rw [Nat.succ_add, fPow, ih, fPow, fMul_assoc]

-- Embedding of Nat, Int, Q into F
theorem ofNatF_add (m n : Nat) : ofNatF (m + n) = fAdd (ofNatF m : F) (ofNatF n) := by
  induction n with
  | zero => simp [ofNatF, fAdd_zero]
  | succ k ih => rw [Nat.add_succ, ofNatF, ih, ofNatF, fAdd_assoc]

theorem ofNatF_mul (m n : Nat) : ofNatF (m * n) = fMul (ofNatF m : F) (ofNatF n) := by
  induction n with
  | zero => simp [ofNatF, fMul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNatF_add, ih, ofNatF, fLeft_distrib, fMul_one]

theorem ofNatF_pos {n : Nat} (h : 0 < n) : fLt (fZero : F) (ofNatF n) := by
  match n with
  | 0 => exact absurd h (Nat.lt_irrefl 0)
  | 1 => show fLt (fZero : F) (fAdd fZero fOne); rw [fZero_add]; exact OrderedField.zero_lt_one
  | k + 2 =>
    have ih : fLt (fZero : F) (ofNatF (k + 1)) := ofNatF_pos (Nat.zero_lt_succ k)
    exact fAdd_pos_of_pos_of_nonneg ih (fLe_of_lt (OrderedField.zero_lt_one (F := F)))

theorem ofNatF_ne_zero {n : Nat} (h : 0 < n) : (ofNatF n : F) ≠ fZero :=
  Ne.symm (fNe_of_lt (ofNatF_pos h))

theorem ofIntF_ofNat (n : Nat) : (ofIntF (Int.ofNat n) : F) = ofNatF n := rfl

theorem ofIntF_neg (a : Int) : (ofIntF (-a) : F) = fNeg (ofIntF a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact fNeg_zero.symm
    | succ k => rfl
  | negSucc n =>
    show ofIntF (Int.ofNat (n + 1)) = fNeg (fNeg (ofNatF (n + 1)))
    rw [ofIntF_ofNat, fNeg_neg]

theorem ofIntF_add (a b : Int) : (ofIntF (a + b) : F) = fAdd (ofIntF a) (ofIntF b) := by
  -- Helper: ofIntF (ofNat m - ofNat n) = fSub (ofNatF m) (ofNatF n)
  have hsub : ∀ m n : Nat, (ofIntF (Int.ofNat m - Int.ofNat n) : F) = fSub (ofNatF m) (ofNatF n) := by
    intro m n
    by_cases h : n ≤ m
    · have hk : m = (m - n) + n := (Nat.sub_add_cancel h).symm
      have heq : Int.ofNat m - Int.ofNat n = Int.ofNat (m - n) := (Int.ofNat_sub h).symm
      rw [heq, ofIntF_ofNat]
      have hrhs : fSub (ofNatF m : F) (ofNatF n) = ofNatF (m - n) := by
        calc fSub (ofNatF m : F) (ofNatF n) = fSub (ofNatF ((m - n) + n)) (ofNatF n) := by rw [← hk]
          _ = fSub (fAdd (ofNatF (m - n)) (ofNatF n)) (ofNatF n) := by rw [ofNatF_add]
          _ = ofNatF (m - n) := fAdd_sub_cancel _ _
      exact hrhs.symm
    · have hlt : m < n := Nat.lt_of_not_le h
      have hk : n = (n - m) + m := (Nat.sub_add_cancel (Nat.le_of_lt hlt)).symm
      have hpos : 0 < n - m := Nat.sub_pos_of_lt hlt
      have heq : Int.ofNat m - Int.ofNat n = -Int.ofNat (n - m) := by
        have hnm : Int.ofNat n - Int.ofNat m = Int.ofNat (n - m) := (Int.ofNat_sub (Nat.le_of_lt hlt)).symm
        omega
      rw [heq, ofIntF_neg, ofIntF_ofNat]
      symm
      apply fAdd_left_cancel (a := ofNatF n)
      calc fAdd (ofNatF n) (fSub (ofNatF m) (ofNatF n))
          = fAdd (fSub (ofNatF m) (ofNatF n)) (ofNatF n) := fAdd_comm _ _
        _ = ofNatF m := fSub_add_cancel _ _
        _ = fAdd fZero (ofNatF m) := (fZero_add _).symm
        _ = fAdd (fAdd (ofNatF (n - m)) (fNeg (ofNatF (n - m)))) (ofNatF m) := by rw [fAdd_right_neg]
        _ = fAdd (fAdd (ofNatF (n - m)) (ofNatF m)) (fNeg (ofNatF (n - m))) := by
              rw [fAdd_assoc, fAdd_comm (fNeg _), ← fAdd_assoc]
        _ = fAdd (ofNatF n) (fNeg (ofNatF (n - m))) := by rw [← ofNatF_add, ← hk]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatF_add m n
    | negSucc n =>
      have h1 : Int.ofNat m + Int.negSucc n = Int.ofNat m - Int.ofNat (n + 1) := by rw [Int.negSucc_eq]; change (m : Int) + -((n : Int) + 1) = (m : Int) - ((n : Int) + 1); omega
      rw [h1, hsub]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m + Int.ofNat n = Int.ofNat n - Int.ofNat (m + 1) := by rw [Int.negSucc_eq]; change -((m : Int) + 1) + (n : Int) = (n : Int) - ((m : Int) + 1); omega
      rw [h1, hsub]; unfold fSub; rw [fAdd_comm]; rfl
    | negSucc n =>
      have h1 : Int.negSucc m + Int.negSucc n = -Int.ofNat ((m + 1) + (n + 1)) := by rw [Int.negSucc_eq, Int.negSucc_eq]; change -((m : Int) + 1) + -((n : Int) + 1) = -(((m + 1 + (n + 1) : Nat) : Int)); omega
      rw [h1, ofIntF_neg, ofIntF_ofNat, ofNatF_add, fNeg_add]; rfl

theorem ofIntF_mul (a b : Int) : (ofIntF (a * b) : F) = fMul (ofIntF a) (ofIntF b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatF_mul m n
    | negSucc n =>
      have h1 : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by rw [Int.negSucc_eq, Int.mul_neg]; rfl
      rw [h1, ofIntF_neg, ofIntF_ofNat, ofNatF_mul]; show _ = fMul (ofNatF m) (fNeg (ofNatF (n + 1)))
      rw [fMul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by rw [Int.negSucc_eq, Int.neg_mul]; rfl
      rw [h1, ofIntF_neg, ofIntF_ofNat, ofNatF_mul]; show _ = fMul (fNeg (ofNatF (m + 1))) (ofNatF n)
      rw [fNeg_mul]
    | negSucc n =>
      have h1 : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg]; rfl
      rw [h1, ofIntF_ofNat, ofNatF_mul]
      show fMul (ofNatF (m + 1)) (ofNatF (n + 1)) = fMul (fNeg (ofNatF (m + 1))) (fNeg (ofNatF (n + 1)))
      rw [fNeg_mul, fMul_neg, fNeg_neg]

theorem ofIntF_pos {a : Int} (h : 0 < a) : fLt (fZero : F) (ofIntF a) := by
  cases a with
  | ofNat n => exact ofNatF_pos (Int.ofNat_lt.mp h)
  | negSucc n => omega

theorem ofIntF_nonneg {a : Int} (h : 0 ≤ a) : fLe (fZero : F) (ofIntF a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact fLe_refl fZero
    | succ k => exact fLe_of_lt (ofNatF_pos (Nat.zero_lt_succ k))
  | negSucc n => omega

theorem ofQ_reduce (q : Q) : (ofQ (Q.reduce q) : F) = ofQ q := by
  unfold Q.reduce
  dsimp only
  split
  · rename_i hg
    unfold ofQ
    have hdvd1 : Int.ofNat (Nat.gcd q.num.natAbs q.den) ∣ q.num := by
      have h0 : Nat.gcd q.num.natAbs q.den ∣ q.num.natAbs := Nat.gcd_dvd_left _ _
      exact Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h0)
    have hdvd2 : Nat.gcd q.num.natAbs q.den ∣ q.den := Nat.gcd_dvd_right _ _
    have hd_pos : 0 < q.den / Nat.gcd q.num.natAbs q.den :=
      Nat.div_pos (Nat.le_of_dvd q.hden hdvd2) hg
    apply fDiv_eq_div (ofNatF_ne_zero hd_pos) (ofNatF_ne_zero q.hden)
    rw [← ofIntF_ofNat, ← ofIntF_ofNat, ← ofIntF_mul, ← ofIntF_mul]
    congr 1
    have h1 : q.num / Int.ofNat (Nat.gcd q.num.natAbs q.den) * Int.ofNat (Nat.gcd q.num.natAbs q.den) = q.num :=
      Int.ediv_mul_cancel hdvd1
    have h2 : q.den / Nat.gcd q.num.natAbs q.den * Nat.gcd q.num.natAbs q.den = q.den :=
      Nat.div_mul_cancel hdvd2
    have h2i : Int.ofNat (q.den / Nat.gcd q.num.natAbs q.den) * Int.ofNat (Nat.gcd q.num.natAbs q.den) = Int.ofNat q.den := by
      change Int.ofNat ((q.den / Nat.gcd q.num.natAbs q.den) * Nat.gcd q.num.natAbs q.den) = Int.ofNat q.den; rw [h2]
    calc q.num / Int.ofNat (Nat.gcd q.num.natAbs q.den) * Int.ofNat q.den
        = q.num / Int.ofNat (Nat.gcd q.num.natAbs q.den) *
          (Int.ofNat (q.den / Nat.gcd q.num.natAbs q.den) * Int.ofNat (Nat.gcd q.num.natAbs q.den)) := by rw [← h2i]
      _ = (q.num / Int.ofNat (Nat.gcd q.num.natAbs q.den) * Int.ofNat (Nat.gcd q.num.natAbs q.den)) *
          Int.ofNat (q.den / Nat.gcd q.num.natAbs q.den) := by rw [Int.mul_comm (Int.ofNat (_ / _)), ← Int.mul_assoc]
      _ = q.num * Int.ofNat (q.den / Nat.gcd q.num.natAbs q.den) := by rw [h1]
  · rfl

theorem ofQ_ofInt (n : Int) : (ofQ (Q.ofInt n) : F) = ofIntF n := by
  unfold ofQ Q.ofInt
  have h1 : (ofNatF 1 : F) = fOne := fZero_add fOne
  rw [h1]
  have hinv : fInv (fOne : F) = fOne := by
    have h := fMul_inv_cancel (Ne.symm (fNe_of_lt (OrderedField.zero_lt_one (F := F))))
    change fMul fOne (fInv fOne) = fOne at h
    rw [fOne_mul] at h; exact h
  unfold fDiv; rw [hinv, fMul_one]

theorem ofQ_ofNat (n : Nat) : (ofQ (Q.ofNat n) : F) = ofNatF n := ofQ_ofInt (Int.ofNat n)

theorem ofQ_zero : (ofQ (0 : Q) : F) = fZero := ofQ_ofNat 0
theorem ofQ_one : (ofQ (1 : Q) : F) = fOne := by
  rw [show (1 : Q) = Q.ofNat 1 from rfl, ofQ_ofNat]; exact fZero_add fOne

theorem ofQ_add (a b : Q) : (ofQ (a + b) : F) = fAdd (ofQ a) (ofQ b) := by
  change ofQ (Q.reduce _) = _
  rw [ofQ_reduce]
  unfold ofQ
  rw [ofIntF_add, ofIntF_mul, ofIntF_mul, ofIntF_ofNat, ofIntF_ofNat, ofNatF_mul]
  exact (fDiv_add_div (ofNatF_ne_zero a.hden) (ofNatF_ne_zero b.hden)).symm

theorem ofQ_neg (a : Q) : (ofQ (-a) : F) = fNeg (ofQ a) := by
  unfold ofQ; change fDiv (ofIntF (-a.num)) (ofNatF a.den) = _
  rw [ofIntF_neg, fNeg_div]



theorem ofQ_sub (a b : Q) : (ofQ (a - b) : F) = fSub (ofQ a) (ofQ b) := by
  change ofQ (a + (-b)) = _
  rw [ofQ_add, ofQ_neg]; rfl

theorem ofQ_mul (a b : Q) : (ofQ (a * b) : F) = fMul (ofQ a) (ofQ b) := by
  change ofQ (Q.reduce _) = _
  rw [ofQ_reduce]
  unfold ofQ
  rw [ofIntF_mul, ofNatF_mul]
  exact (fDiv_mul_div (ofNatF_ne_zero a.hden) (ofNatF_ne_zero b.hden)).symm

theorem ofQ_Q_neg (a : Q) : (ofQ (Q.neg a) : F) = fNeg (ofQ a) := ofQ_neg a
theorem ofQ_Q_mul (a b : Q) : (ofQ (Q.mul a b) : F) = fMul (ofQ a) (ofQ b) := ofQ_mul a b
theorem ofQ_Q_add (a b : Q) : (ofQ (Q.add a b) : F) = fAdd (ofQ a) (ofQ b) := ofQ_add a b

theorem ofQ_divPos (a b : Q) (hb : 0 < b.num) :
    (ofQ (Q.divPos a b hb) : F) = fDiv (ofQ a) (ofQ b) := by
  unfold Q.divPos
  rw [ofQ_reduce]
  have hbn : Int.ofNat b.num.natAbs = b.num := Int.natAbs_of_nonneg (Int.le_of_lt hb)
  have hb_pos : 0 < b.num.natAbs := Int.natAbs_pos.mpr (Int.ne_of_gt hb)
  have hofb_ne : (ofQ b : F) ≠ fZero := by
    unfold ofQ
    exact Ne.symm (fNe_of_lt (fDiv_pos (ofIntF_pos hb) (ofNatF_pos b.hden)))
  apply fMul_left_cancel (a := ofQ b) hofb_ne
  rw [fMul_comm (ofQ b) (fDiv (ofQ a) (ofQ b)), fDiv_mul_cancel hofb_ne]
  unfold ofQ
  rw [fDiv_mul_div (ofNatF_ne_zero b.hden) (ofNatF_ne_zero (Nat.mul_pos a.hden hb_pos))]
  apply fDiv_eq_div (fMul_ne_zero (ofNatF_ne_zero b.hden) (ofNatF_ne_zero (Nat.mul_pos a.hden hb_pos))) (ofNatF_ne_zero a.hden)
  rw [ofIntF_mul, ofIntF_ofNat, ofNatF_mul]
  have hbnF : (ofNatF b.num.natAbs : F) = ofIntF b.num := by rw [← ofIntF_ofNat, hbn]
  rw [hbnF]
  calc fMul (fMul (ofIntF b.num) (fMul (ofIntF a.num) (ofNatF b.den))) (ofNatF a.den)
      = fMul (ofIntF a.num) (fMul (ofNatF b.den) (fMul (ofNatF a.den) (ofIntF b.num))) := by
        rw [fMul_comm (ofIntF b.num), fMul_assoc, fMul_assoc, fMul_comm (ofIntF b.num) (ofNatF a.den)]
    _ = fMul (ofIntF a.num) (fMul (ofNatF b.den) (fMul (ofNatF a.den) (ofIntF b.num))) := rfl

theorem ofQ_pos {a : Q} (h : Q.isPos a = true) : fLt (fZero : F) (ofQ a) := by
  unfold Q.isPos at h
  exact fDiv_pos (ofIntF_pos (of_decide_eq_true h)) (ofNatF_pos a.hden)

theorem ofQ_nonneg {a : Q} (h : Q.isNonneg a = true) : fLe (fZero : F) (ofQ a) := by
  unfold Q.isNonneg at h
  exact fDiv_nonneg (ofIntF_nonneg (of_decide_eq_true h)) (ofNatF_pos a.hden)

theorem ofQ_eq {a b : Q} (h : Q.eqQ a b = true) : (ofQ a : F) = ofQ b := by
  unfold Q.eqQ at h
  have heq := of_decide_eq_true h
  unfold ofQ
  apply fDiv_eq_div (ofNatF_ne_zero a.hden) (ofNatF_ne_zero b.hden)
  rw [← ofIntF_ofNat, ← ofIntF_ofNat, ← ofIntF_mul, ← ofIntF_mul, heq]

theorem ofQ_lt {a b : Q} (h : Q.ltQ a b = true) : fLt (ofQ a : F) (ofQ b) := by
  unfold Q.ltQ at h
  have hlt := of_decide_eq_true h
  apply fLt_of_sub_pos
  have hsub : fSub (ofQ b : F) (ofQ a) = fDiv (ofIntF (b.num * Int.ofNat a.den - a.num * Int.ofNat b.den)) (fMul (ofNatF b.den) (ofNatF a.den)) := by
    unfold ofQ fSub
    rw [fNeg_div, fDiv_add_div (ofNatF_ne_zero b.hden) (ofNatF_ne_zero a.hden)]
    rw [← ofIntF_ofNat, ← ofIntF_ofNat, ← ofIntF_neg, ← ofIntF_mul, ← ofIntF_mul, ← ofIntF_add]
    have hi : b.num * Int.ofNat a.den + (-a.num) * Int.ofNat b.den = b.num * Int.ofNat a.den - a.num * Int.ofNat b.den := by rw [Int.neg_mul]; omega
    rw [hi]
  rw [hsub]
  exact fDiv_pos (ofIntF_pos (by omega)) (fMul_pos (ofNatF_pos b.hden) (ofNatF_pos a.hden))

theorem ofQ_le {a b : Q} (h : Q.leQ a b = true) : fLe (ofQ a : F) (ofQ b) := by
  unfold Q.leQ at h
  have hle := of_decide_eq_true h
  apply fLe_of_sub_nonneg
  have hsub : fSub (ofQ b : F) (ofQ a) = fDiv (ofIntF (b.num * Int.ofNat a.den - a.num * Int.ofNat b.den)) (fMul (ofNatF b.den) (ofNatF a.den)) := by
    unfold ofQ fSub
    rw [fNeg_div, fDiv_add_div (ofNatF_ne_zero b.hden) (ofNatF_ne_zero a.hden)]
    rw [← ofIntF_ofNat, ← ofIntF_ofNat, ← ofIntF_neg, ← ofIntF_mul, ← ofIntF_mul, ← ofIntF_add]
    have hi : b.num * Int.ofNat a.den + (-a.num) * Int.ofNat b.den = b.num * Int.ofNat a.den - a.num * Int.ofNat b.den := by rw [Int.neg_mul]; omega
    rw [hi]
  rw [hsub]
  exact fDiv_nonneg (ofIntF_nonneg (by omega)) (fMul_pos (ofNatF_pos b.hden) (ofNatF_pos a.hden))

end OrderedFieldLemmas

-- ============================================================================
-- Exact Polynomials over Q and Exact Bernstein Positivity
-- ============================================================================

abbrev PolyQ := List Q

namespace PolyQ

def add : PolyQ → PolyQ → PolyQ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def scale (s : Q) : PolyQ → PolyQ
  | [] => []
  | a :: p => (s * a) :: scale s p

def mulX (p : PolyQ) : PolyQ := (0 : Q) :: p

def mul : PolyQ → PolyQ → PolyQ
  | [], _ => []
  | a :: p, q => add (scale a q) (mulX (mul p q))

def trim : PolyQ → PolyQ
  | [] => []
  | a :: p =>
    match trim p with
    | [] => if a.num == 0 then [] else [a]
    | q => a :: q

def deg (p : PolyQ) : Nat := (trim p).length - 1

/-- Homogeneous polynomial in (u, v): list [c_0, ..., c_d] represents ∑_{j=0}^d c_j u^j v^{d-j}.
    Multiplying by (a*v + b*u) shifts indices cleanly. -/
def mulLinear (a b : Q) (p : PolyQ) : PolyQ :=
  add (scale a p) (mulX (scale b p))

def powLinear (a b : Q) : Nat → PolyQ
  | 0 => [1]
  | k + 1 => mulLinear a b (powLinear a b k)

/-- Compute exact Bernstein coefficients c_j of (b - a)^d * P((a*v + b*u)/(b - a)) = ∑ c_j u^j v^{d-j}. -/
def bernsteinAux (a b : Q) (d : Nat) : Nat → PolyQ → PolyQ
  | _, [] => []
  | k, pk :: rest =>
    if pk.num == 0 then
      bernsteinAux a b d (k + 1) rest
    else
      let term := scale pk (mul (powLinear a b k) (powLinear 1 1 (d - k)))
      add term (bernsteinAux a b d (k + 1) rest)

def bernstein (p : PolyQ) (a b : Q) : PolyQ :=
  let pt := trim p
  let d := pt.length - 1
  bernsteinAux a b d 0 pt

end PolyQ

section PolyEval

variable {F : Type} [OrderedField F]

def evalPoly : PolyQ → F → F
  | [], _ => fZero
  | a :: p, x => fAdd (ofQ a) (fMul x (evalPoly p x))

def evalHomog (u v : F) : Nat → PolyQ → F
  | _, [] => fZero
  | d, c :: rest => fAdd (fMul (ofQ c) (fPow v d)) (fMul u (evalHomog u v (d - 1) rest))

-- Wait: simpler & cleaner homogeneous evaluation!
-- evalHomogAux k d [c_k, ..., c_d] u v = ∑_{j=0}^{len-1} c_{k+j} * u^j * v^{d - j}
def evalBern (u v : F) (d : Nat) : Nat → PolyQ → F
  | _, [] => fZero
  | j, c :: rest => fAdd (fMul (ofQ c) (fMul (fPow u j) (fPow v (d - j)))) (evalBern u v d (j + 1) rest)

theorem evalPoly_add (p q : PolyQ) (x : F) :
    evalPoly (PolyQ.add p q) x = fAdd (evalPoly p x) (evalPoly q x) := by
  induction p generalizing q with
  | nil => simp [PolyQ.add, evalPoly, fZero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp [PolyQ.add, evalPoly, fAdd_zero]
    | cons b qs =>
      simp only [PolyQ.add, evalPoly, ofQ_add, ih qs, fLeft_distrib]
      calc fAdd (fAdd (ofQ a) (ofQ b)) (fAdd (fMul x (evalPoly ps x)) (fMul x (evalPoly qs x)))
          = fAdd (ofQ a) (fAdd (ofQ b) (fAdd (fMul x (evalPoly ps x)) (fMul x (evalPoly qs x)))) := fAdd_assoc _ _ _
        _ = fAdd (ofQ a) (fAdd (fMul x (evalPoly ps x)) (fAdd (ofQ b) (fMul x (evalPoly qs x)))) := by
            rw [← fAdd_assoc (ofQ b), fAdd_comm (ofQ b) (fMul x _), fAdd_assoc]
        _ = fAdd (fAdd (ofQ a) (fMul x (evalPoly ps x))) (fAdd (ofQ b) (fMul x (evalPoly qs x))) := (fAdd_assoc _ _ _).symm

theorem evalPoly_scale (s : Q) (p : PolyQ) (x : F) :
    evalPoly (PolyQ.scale s p) x = fMul (ofQ s) (evalPoly p x) := by
  induction p with
  | nil => simp [PolyQ.scale, evalPoly, fMul_zero]
  | cons a ps ih =>
    simp only [PolyQ.scale, evalPoly, ofQ_mul, ih, fLeft_distrib]
    rw [← fMul_assoc, fMul_comm x (ofQ s), fMul_assoc]

theorem evalPoly_mulX (p : PolyQ) (x : F) :
    evalPoly (PolyQ.mulX p) x = fMul x (evalPoly p x) := by
  simp [PolyQ.mulX, evalPoly, ofQ_zero, fZero_add]

theorem evalPoly_mul (p q : PolyQ) (x : F) :
    evalPoly (PolyQ.mul p q) x = fMul (evalPoly p x) (evalPoly q x) := by
  induction p with
  | nil => simp [PolyQ.mul, evalPoly, fZero_mul]
  | cons a ps ih =>
    simp only [PolyQ.mul, evalPoly, evalPoly_add, evalPoly_scale, evalPoly_mulX, ih, fRight_distrib]
    rw [fMul_assoc]

theorem evalPoly_trim (p : PolyQ) (x : F) :
    evalPoly (PolyQ.trim p) x = evalPoly p x := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    simp only [PolyQ.trim]
    cases h : PolyQ.trim ps with
    | nil =>
      rw [h] at ih
      simp only [evalPoly] at ih
      by_cases ha : a.num == 0
      · simp only [ha, ↓reduceIte, evalPoly]
        have ha0 : a.num = 0 := beq_iff_eq.mp ha
        have hof : (ofQ a : F) = fZero := by
          unfold ofQ; rw [ha0]; exact fZero_mul _
        rw [hof, ← ih, fMul_zero, fZero_add]
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, evalPoly, ← ih]
    | cons b bs =>
      rw [h] at ih
      show fAdd (ofQ a) (fMul x (evalPoly (b :: bs) x)) = fAdd (ofQ a) (fMul x (evalPoly ps x))
      rw [ih]

-- Key identity: evalBern u v d 0 p = v^d * evalPoly p (u / v) (when v ≠ 0),
-- OR even better: direct polynomial identity without any division!
-- Let's prove evalBern u v d 0 (add p q) = evalBern u v d 0 p + evalBern u v d 0 q,
-- evalBern u v d 0 (scale s p) = ofQ s * evalBern u v d 0 p,
-- and evalBern u v (d1 + d2) 0 (mul p q) = evalBern u v d1 0 p * evalBern u v d2 0 q (when len p ≤ d1+1, len q ≤ d2+1)!

theorem evalBern_add (u v : F) (d j : Nat) (p q : PolyQ) :
    evalBern u v d j (PolyQ.add p q) = fAdd (evalBern u v d j p) (evalBern u v d j q) := by
  induction p generalizing q j with
  | nil => simp [PolyQ.add, evalBern, fZero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp [PolyQ.add, evalBern, fAdd_zero]
    | cons b qs =>
      simp only [PolyQ.add, evalBern, ofQ_add, fRight_distrib, ih (j + 1) qs]
      calc fAdd (fAdd (fMul (ofQ a) _) (fMul (ofQ b) _)) (fAdd (evalBern u v d (j + 1) ps) (evalBern u v d (j + 1) qs))
          = fAdd (fMul (ofQ a) _) (fAdd (fMul (ofQ b) _) (fAdd (evalBern u v d (j + 1) ps) (evalBern u v d (j + 1) qs))) := fAdd_assoc _ _ _
        _ = fAdd (fMul (ofQ a) _) (fAdd (evalBern u v d (j + 1) ps) (fAdd (fMul (ofQ b) _) (evalBern u v d (j + 1) qs))) := by
            rw [← fAdd_assoc (fMul (ofQ b) _), fAdd_comm (fMul (ofQ b) _) (evalBern _ _ _ _ ps), fAdd_assoc]
        _ = fAdd (fAdd (fMul (ofQ a) _) (evalBern u v d (j + 1) ps)) (fAdd (fMul (ofQ b) _) (evalBern u v d (j + 1) qs)) := (fAdd_assoc _ _ _).symm

theorem evalBern_scale (u v : F) (d j : Nat) (s : Q) (p : PolyQ) :
    evalBern u v d j (PolyQ.scale s p) = fMul (ofQ s) (evalBern u v d j p) := by
  induction p generalizing j with
  | nil => simp [PolyQ.scale, evalBern, fMul_zero]
  | cons a ps ih =>
    simp only [PolyQ.scale, evalBern, ofQ_mul, ih (j + 1), fLeft_distrib, fMul_assoc]

theorem evalBern_mulX_aux (u v : F) (d j : Nat) (p : PolyQ) :
    evalBern u v (d + 1) (j + 1) p = fMul u (evalBern u v d j p) := by
  induction p generalizing j with
  | nil => simp [evalBern, fMul_zero]
  | cons a ps ih =>
    simp only [evalBern, ih (j + 1), fLeft_distrib]
    have hpow : fPow u (j + 1) = fMul u (fPow u j) := rfl
    have hsub : d + 1 - (j + 1) = d - j := Nat.succ_sub_succ d j
    rw [hpow, hsub]
    congr 1
    calc fMul (ofQ a) (fMul (fMul u (fPow u j)) (fPow v (d - j)))
        = fMul (ofQ a) (fMul u (fMul (fPow u j) (fPow v (d - j)))) := by rw [fMul_assoc u]
      _ = fMul u (fMul (ofQ a) (fMul (fPow u j) (fPow v (d - j)))) := by
          rw [← fMul_assoc, fMul_comm (ofQ a) u, fMul_assoc]

theorem evalBern_mulX (u v : F) (d j : Nat) (p : PolyQ) :
    evalBern u v (d + 1) j (PolyQ.mulX p) = fMul u (evalBern u v d j p) := by
  show fAdd (fMul (ofQ 0) (fMul (fPow u j) (fPow v (d + 1 - j)))) (evalBern u v (d + 1) (j + 1) p) = _
  rw [ofQ_zero, fZero_mul, fZero_add]
  exact evalBern_mulX_aux u v d j p

theorem evalBern_step_v (u v : F) (d j : Nat) (p : PolyQ) (hlen : j + p.length ≤ d + 1) :
    evalBern u v (d + 1) j p = fMul v (evalBern u v d j p) := by
  induction p generalizing j with
  | nil => simp [evalBern, fMul_zero]
  | cons a ps ih =>
    simp only [List.length_cons] at hlen
    simp only [evalBern, ih (j + 1) (by omega), fLeft_distrib]
    have hsub : d + 1 - j = (d - j) + 1 := by omega
    rw [hsub, fPow]
    congr 1
    calc fMul (ofQ a) (fMul (fPow u j) (fMul v (fPow v (d - j))))
        = fMul (ofQ a) (fMul v (fMul (fPow u j) (fPow v (d - j)))) := by
          rw [← fMul_assoc (fPow u j), fMul_comm (fPow u j) v, fMul_assoc]
      _ = fMul v (fMul (ofQ a) (fMul (fPow u j) (fPow v (d - j)))) := by
          rw [← fMul_assoc, fMul_comm (ofQ a) v, fMul_assoc]

theorem poly_add_len (p q : PolyQ) : (PolyQ.add p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [PolyQ.add]
  | cons a ps ih =>
    cases q with
    | nil => simp [PolyQ.add]
    | cons b qs =>
      simp only [PolyQ.add, List.length_cons]
      have h := ih qs
      omega

theorem poly_scale_len (s : Q) (p : PolyQ) : (PolyQ.scale s p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ ps ih => simp [PolyQ.scale, ih]

theorem poly_mulX_len (p : PolyQ) : (PolyQ.mulX p).length = p.length + 1 := rfl

theorem powLinear_len (a b : Q) (k : Nat) : (PolyQ.powLinear a b k).length ≤ k + 1 := by
  induction k with
  | zero => simp [PolyQ.powLinear]
  | succ n ih =>
    simp only [PolyQ.powLinear, PolyQ.mulLinear]
    have h1 := poly_add_len (PolyQ.scale a (PolyQ.powLinear a b n)) (PolyQ.mulX (PolyQ.scale b (PolyQ.powLinear a b n)))
    rw [poly_scale_len, poly_mulX_len, poly_scale_len] at h1
    omega

theorem evalBern_powLinear (a b : Q) (u v : F) (k : Nat) :
    evalBern u v k 0 (PolyQ.powLinear a b k) = fPow (fAdd (fMul (ofQ a) v) (fMul (ofQ b) u)) k := by
  induction k with
  | zero =>
    simp [PolyQ.powLinear, evalBern, fPow, ofQ_one, fOne_mul, fAdd_zero]
  | succ n ih =>
    simp only [PolyQ.powLinear, PolyQ.mulLinear]
    rw [evalBern_add, evalBern_scale, evalBern_mulX, evalBern_scale]
    rw [evalBern_step_v u v n 0 _ (by have := powLinear_len a b n; omega)]
    rw [ih, fPow, fRight_distrib]
    congr 1
    · rw [← fMul_assoc]
    · rw [← fMul_assoc, fMul_comm u (ofQ b)]

theorem evalBern_mul (u v : F) (d1 d2 : Nat) (p q : PolyQ)
    (hp : p.length ≤ d1 + 1) (hq : q.length ≤ d2 + 1) :
    evalBern u v (d1 + d2) 0 (PolyQ.mul p q) = fMul (evalBern u v d1 0 p) (evalBern u v d2 0 q) := by
  -- Prove generalized for any starting index j
  suffices ∀ (j : Nat) (p : PolyQ), j + p.length ≤ d1 + 1 →
      evalBern u v (d1 + d2) j (PolyQ.mul p q) = fMul (evalBern u v d1 j p) (evalBern u v d2 0 q) from
    this 0 p (by omega)
  intro j p
  induction p generalizing j with
  | nil =>
    intro _; simp [PolyQ.mul, evalBern, fZero_mul]
  | cons a ps ih =>
    intro hlen
    simp only [List.length_cons] at hlen
    -- First show evalBern u v (d1 + d2) j (scale a q) = a * u^j * v^(d1 - j) * evalBern u v d2 0 q
    have hhead : evalBern u v (d1 + d2) j (PolyQ.scale a q) =
        fMul (fMul (ofQ a) (fMul (fPow u j) (fPow v (d1 - j)))) (evalBern u v d2 0 q) := by
      rw [evalBern_scale]
      suffices ∀ (i : Nat) (r : PolyQ), i + r.length ≤ d2 + 1 →
          evalBern u v (d1 + d2) (j + i) r = fMul (fMul (fPow u j) (fPow v (d1 - j))) (evalBern u v d2 i r) by
        have h0 := this 0 q (by omega)
        simp only [Nat.add_zero] at h0
        rw [h0, ← fMul_assoc]
      intro i r hr
      induction r generalizing i with
      | nil => simp [evalBern, fMul_zero]
      | cons c rs ihr =>
        simp only [List.length_cons] at hr
        simp only [evalBern, fLeft_distrib]
        have hnext := ihr (i + 1) (by omega)
        rw [show j + (i + 1) = (j + i) + 1 by omega] at hnext
        rw [hnext]
        congr 1
        have hsub : d1 + d2 - (j + i) = (d1 - j) + (d2 - i) := by omega
        rw [hsub, fPow_add u j i, fPow_add v (d1 - j) (d2 - i)]
        calc fMul (ofQ c) (fMul (fMul (fPow u j) (fPow u i)) (fMul (fPow v (d1 - j)) (fPow v (d2 - i))))
            = fMul (ofQ c) (fMul (fMul (fPow u j) (fPow v (d1 - j))) (fMul (fPow u i) (fPow v (d2 - i)))) := by
              congr 1
              rw [fMul_assoc (fPow u j), fMul_assoc (fPow u j)]
              congr 1
              rw [← fMul_assoc (fPow u i), fMul_comm (fPow u i) (fPow v (d1 - j)), fMul_assoc]
          _ = fMul (fMul (fPow u j) (fPow v (d1 - j))) (fMul (ofQ c) (fMul (fPow u i) (fPow v (d2 - i)))) := by
              rw [← fMul_assoc, fMul_comm (ofQ c), fMul_assoc]
    -- Now combine head and tail
    simp only [PolyQ.mul, evalBern_add, evalBern, fRight_distrib]
    rw [hhead]
    congr 1
    have hmx : evalBern u v (d1 + d2) j (PolyQ.mulX (PolyQ.mul ps q)) = evalBern u v (d1 + d2) (j + 1) (PolyQ.mul ps q) := by
      show fAdd (fMul (ofQ 0) _) _ = _
      rw [ofQ_zero, fZero_mul, fZero_add]
    rw [hmx]
    exact ih (j + 1) (by omega)

/-- Fundamental Exact Bernstein Expansion Theorem in any OrderedField F:
    For u = x - a, v = b - x (so u + v = b - a),
    (b - a)^d * P(x) = ∑_{j=0}^d bernstein(P, a, b)_j * u^j * v^{d - j}. -/
theorem bernstein_eval_eq (p : PolyQ) (a b : Q) (x : F) :
    let d := (PolyQ.trim p).length - 1
    let u := fSub x (ofQ a)
    let v := fSub (ofQ b) x
    evalBern u v d 0 (PolyQ.bernstein p a b) = fMul (fPow (fSub (ofQ b) (ofQ a)) d) (evalPoly p x) := by
  intro d u v
  rw [← evalPoly_trim p x]
  unfold PolyQ.bernstein
  change evalBern u v d 0 (PolyQ.bernsteinAux a b d 0 (PolyQ.trim p)) = fMul (fPow (fSub (ofQ b) (ofQ a)) d) (evalPoly (PolyQ.trim p) x)
  have huv : fAdd u v = fSub (ofQ b) (ofQ a) := by
    show fAdd (fSub x (ofQ a)) (fSub (ofQ b) x) = fSub (ofQ b) (ofQ a)
    unfold fSub
    calc fAdd (fAdd x (fNeg (ofQ a))) (fAdd (ofQ b) (fNeg x))
        = fAdd (fAdd (fNeg x) x) (fAdd (ofQ b) (fNeg (ofQ a))) := by
          rw [fAdd_comm x (fNeg (ofQ a)), fAdd_assoc, fAdd_comm (ofQ b) (fNeg x),
              ← fAdd_assoc x (fNeg x), fAdd_comm x (fNeg x), fAdd_comm (fNeg (ofQ a)),
              fAdd_assoc (fAdd (fNeg x) x)]
      _ = fAdd (ofQ b) (fNeg (ofQ a)) := by rw [fAdd_left_neg, fZero_add]
  have hlin : fAdd (fMul (ofQ a) v) (fMul (ofQ b) u) = fMul (fSub (ofQ b) (ofQ a)) x := by
    show fAdd (fMul (ofQ a) (fSub (ofQ b) x)) (fMul (ofQ b) (fSub x (ofQ a))) = fMul (fSub (ofQ b) (ofQ a)) x
    rw [fMul_sub, fMul_sub, fSub_mul]
    unfold fSub
    calc fAdd (fAdd (fMul (ofQ a) (ofQ b)) (fNeg (fMul (ofQ a) x))) (fAdd (fMul (ofQ b) x) (fNeg (fMul (ofQ b) (ofQ a))))
        = fAdd (fAdd (fMul (ofQ a) (ofQ b)) (fNeg (fMul (ofQ a) (ofQ b)))) (fAdd (fMul (ofQ b) x) (fNeg (fMul (ofQ a) x))) := by
          rw [fMul_comm (ofQ b) (ofQ a)]
          rw [fAdd_assoc (fMul (ofQ a) (ofQ b)), fAdd_comm (fNeg (fMul (ofQ a) x)),
              fAdd_assoc (fMul (ofQ b) x), fAdd_comm (fNeg (fMul (ofQ a) (ofQ b))),
              ← fAdd_assoc (fMul (ofQ b) x), fAdd_comm (fAdd (fMul (ofQ b) x) _),
              ← fAdd_assoc (fMul (ofQ a) (ofQ b))]
      _ = fAdd (fMul (ofQ b) x) (fNeg (fMul (ofQ a) x)) := by rw [fAdd_right_neg, fZero_add]
  have h11 : fAdd (fMul (ofQ 1) v) (fMul (ofQ 1) u) = fSub (ofQ b) (ofQ a) := by
    rw [ofQ_one, fOne_mul, fOne_mul, fAdd_comm, huv]
  -- Prove generalized for any k and suffix r with k + r.length ≤ d + 1
  suffices ∀ (k : Nat) (r : PolyQ), k + r.length ≤ d + 1 →
      evalBern u v d 0 (PolyQ.bernsteinAux a b d k r) =
      fMul (fPow (fSub (ofQ b) (ofQ a)) d) (fMul (fPow x k) (evalPoly r x)) by
    have h0 := this 0 (PolyQ.trim p) (by dsimp [d]; omega)
    simp only [fPow, fOne_mul] at h0
    exact h0
  intro k r
  induction r generalizing k with
  | nil =>
    intro _; simp [PolyQ.bernsteinAux, evalBern, evalPoly, fMul_zero]
  | cons pk rest ih =>
    intro hlen
    simp only [List.length_cons] at hlen
    have ih' := ih (k + 1) (by omega)
    simp only [PolyQ.bernsteinAux]
    by_cases hpk : pk.num == 0
    · simp only [hpk, ↓reduceIte]
      rw [ih']
      have hp0 : (ofQ pk : F) = fZero := by
        unfold ofQ; rw [beq_iff_eq.mp hpk]; exact fZero_mul _
      simp only [evalPoly, hp0, fZero_add]
      rw [← fMul_assoc (fPow x k) x, fMul_comm (fPow x k) x]; rfl
    · simp only [hpk, Bool.false_eq_true, ↓reduceIte]
      rw [evalBern_add, evalBern_scale, ih']
      have hk : k ≤ d := by omega
      have hkd : k + (d - k) = d := Nat.add_sub_of_le hk
      have hmul : evalBern u v d 0 (PolyQ.mul (PolyQ.powLinear a b k) (PolyQ.powLinear 1 1 (d - k))) =
          fMul (fPow (fSub (ofQ b) (ofQ a)) d) (fPow x k) := by
        have hstep := evalBern_mul u v k (d - k) (PolyQ.powLinear a b k) (PolyQ.powLinear 1 1 (d - k)) (powLinear_len a b k) (powLinear_len 1 1 (d - k))
        rw [hkd] at hstep
        rw [hstep]
        rw [evalBern_powLinear, evalBern_powLinear, hlin, h11]
        have hpow_mul : ∀ n : Nat, fPow (fMul (fSub (ofQ b) (ofQ a)) x) n = fMul (fPow (fSub (ofQ b) (ofQ a)) n) (fPow x n) := by
          intro n; induction n with
          | zero => simp [fPow, fOne_mul]
          | succ m ihm =>
            simp only [fPow, ihm]
            rw [fMul_assoc, ← fMul_assoc x, fMul_comm x (fPow _ m), fMul_assoc, ← fMul_assoc]
        rw [hpow_mul k]
        calc fMul (fMul (fPow (fSub (ofQ b) (ofQ a)) k) (fPow x k)) (fPow (fSub (ofQ b) (ofQ a)) (d - k))
            = fMul (fMul (fPow (fSub (ofQ b) (ofQ a)) k) (fPow (fSub (ofQ b) (ofQ a)) (d - k))) (fPow x k) := by
              rw [fMul_assoc, fMul_comm (fPow x k), ← fMul_assoc]
          _ = fMul (fPow (fSub (ofQ b) (ofQ a)) d) (fPow x k) := by rw [← fPow_add, hkd]
      rw [hmul]
      simp only [evalPoly, fLeft_distrib]
      congr 1
      · rw [← fMul_assoc, fMul_comm (ofQ pk), fMul_assoc, fMul_comm (ofQ pk)]
      · rw [← fMul_assoc (fPow x k) x, fMul_comm (fPow x k) x]; rfl

theorem evalBern_nonneg_of_all {u v : F} (hu : fLe fZero u) (hv : fLe fZero v) (d : Nat) :
    ∀ (j : Nat) (cs : PolyQ), cs.all Q.isNonneg = true → fLe fZero (evalBern u v d j cs) := by
  intro j cs
  induction cs generalizing j with
  | nil => intro _; exact fLe_refl fZero
  | cons c rest ih =>
    intro hall
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [evalBern]
    exact fAdd_nonneg
      (fMul_nonneg (ofQ_nonneg hall.1) (fMul_nonneg (fPow_nonneg hu j) (fPow_nonneg hv (d - j))))
      (ih (j + 1) hall.2)

theorem evalBern_pos_of_all {u v : F} (hu : fLe fZero u) (hv : fLe fZero v)
    (huv : fLt fZero (fAdd u v)) (d : Nat) (cs : PolyQ)
    (hlen : cs.length = d + 1) (hall : cs.all Q.isPos = true) :
    fLt fZero (evalBern u v d 0 cs) := by
  -- Either u > 0 or v > 0 (since u + v > 0)
  have hor : fLt fZero u ∨ fLt fZero v := by
    by_cases hu0 : fLt fZero u
    · exact Or.inl hu0
    · right
      apply fLt_of_not_le
      intro hv0
      have hu_le : fLe u fZero := by
        rcases fLe_total u fZero with h | h
        · exact h
        · exfalso; exact hu0 (fLt_iff.mpr ⟨h, fun h2 => by
            -- if u = 0 then v ≤ 0 implies u + v ≤ 0
            exact fNot_le_of_lt huv (by have := fAdd_le_add h2 hv0; rw [fZero_add] at this; exact this)⟩)
      have hsum := fAdd_le_add hu_le hv0
      rw [fZero_add] at hsum
      exact fNot_le_of_lt huv hsum
  have hnonneg : ∀ (j : Nat) (r : PolyQ), r.all Q.isPos = true → fLe fZero (evalBern u v d j r) := by
    intro j r hr
    apply evalBern_nonneg_of_all hu hv d j r
    induction r with
    | nil => rfl
    | cons c rs ihr =>
      simp only [List.all_cons, Bool.and_eq_true] at hr ⊢
      refine ⟨?_, ihr hr.2⟩
      unfold Q.isPos at hr; unfold Q.isNonneg
      exact decide_eq_true (Int.le_of_lt (of_decide_eq_true hr.1))
  cases hor with
  | inr hv_pos =>
    -- First term (j = 0) is c_0 * 1 * v^d > 0!
    cases cs with
    | nil => simp at hlen
    | cons c0 rest =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simp only [evalBern, fPow, fOne_mul, Nat.sub_zero]
      exact fAdd_pos_of_pos_of_nonneg (fMul_pos (ofQ_pos hall.1) (fPow_pos hv_pos d)) (hnonneg 1 rest hall.2)
  | inl hu_pos =>
    -- Last term (j = d) is c_d * u^d * 1 > 0!
    suffices ∀ (r : PolyQ) (j : Nat), r ≠ [] → j + r.length = d + 1 → r.all Q.isPos = true →
        fLt fZero (evalBern u v d j r) from this cs 0 (by cases cs <;> simp at hlen ⊢) (by omega) hall
    intro r
    induction r with
    | nil => intro j hne; exact absurd rfl hne
    | cons c rest ih =>
      intro j _ hlenr hallr
      simp only [List.all_cons, Bool.and_eq_true] at hallr
      cases rest with
      | nil =>
        simp only [List.length_cons, List.length_nil] at hlenr
        have hjd : j = d := by omega
        subst hjd
        simp only [evalBern, Nat.sub_self, fPow, fMul_one, fAdd_zero]
        exact fMul_pos (ofQ_pos hallr.1) (fPow_pos hu_pos j)
      | cons c2 rest2 =>
        simp only [evalBern]
        have hterm := fMul_nonneg (fLe_of_lt (ofQ_pos hallr.1)) (fMul_nonneg (fPow_nonneg hu j) (fPow_nonneg hv (d - j)))
        exact fAdd_pos_of_nonneg_of_pos hterm (ih (j + 1) (by simp) (by simp only [List.length_cons] at hlenr ⊢; omega) hallr.2)

theorem evalPoly_pos_on_interval {p : PolyQ} {a b : Q} {x : F}
    (hab : Q.ltQ a b = true)
    (hax : fLe (ofQ a) x) (hxb : fLe x (ofQ b))
    (hne : 0 < (PolyQ.trim p).length)
    (hlen : (PolyQ.bernstein p a b).length = (PolyQ.trim p).length)
    (hpos : (PolyQ.bernstein p a b).all Q.isPos = true) :
    fLt fZero (evalPoly p x) := by
  have heq := bernstein_eval_eq p a b x
  dsimp only at heq
  let d := (PolyQ.trim p).length - 1
  have hu : fLe fZero (fSub x (ofQ a)) := fSub_nonneg_of_le hax
  have hv : fLe fZero (fSub (ofQ b) x) := fSub_nonneg_of_le hxb
  have hba : fLt fZero (fSub (ofQ b : F) (ofQ a)) := fSub_pos_of_lt (ofQ_lt hab)
  have huv_eq : fAdd (fSub x (ofQ a)) (fSub (ofQ b) x) = fSub (ofQ b) (ofQ a) := by
    unfold fSub
    calc fAdd (fAdd x (fNeg (ofQ a))) (fAdd (ofQ b) (fNeg x))
        = fAdd (fAdd (fNeg x) x) (fAdd (ofQ b) (fNeg (ofQ a))) := by
          rw [fAdd_comm x (fNeg (ofQ a)), fAdd_assoc, fAdd_comm (ofQ b) (fNeg x),
              ← fAdd_assoc x (fNeg x), fAdd_comm x (fNeg x), fAdd_comm (fNeg (ofQ a)),
              fAdd_assoc (fAdd (fNeg x) x)]
      _ = fAdd (ofQ b) (fNeg (ofQ a)) := by rw [fAdd_left_neg, fZero_add]
  have hlen_ne : (PolyQ.trim p).length > 0 := hne
  have hb_pos : fLt fZero (evalBern (fSub x (ofQ a)) (fSub (ofQ b) x) d 0 (PolyQ.bernstein p a b)) :=
    evalBern_pos_of_all hu hv (by rw [huv_eq]; exact hba) d _ (by omega) hpos
  rw [heq] at hb_pos
  have hpow_pos := fPow_pos hba d
  -- If (b - a)^d * evalPoly p x > 0 and (b - a)^d > 0 then evalPoly p x > 0
  have hres := fMul_pos (fInv_pos hpow_pos) hb_pos
  rw [← fMul_assoc, fInv_mul_cancel (Ne.symm (fNe_of_lt hpow_pos)), fOne_mul] at hres
  exact hres

theorem evalPoly_nonneg_on_interval {p : PolyQ} {a b : Q} {x : F}
    (hab : Q.ltQ a b = true)
    (hax : fLe (ofQ a) x) (hxb : fLe x (ofQ b))
    (hnn : (PolyQ.bernstein p a b).all Q.isNonneg = true) :
    fLe fZero (evalPoly p x) := by
  have heq := bernstein_eval_eq p a b x
  dsimp only at heq
  let d := (PolyQ.trim p).length - 1
  have hu : fLe fZero (fSub x (ofQ a)) := fSub_nonneg_of_le hax
  have hv : fLe fZero (fSub (ofQ b) x) := fSub_nonneg_of_le hxb
  have hba : fLt fZero (fSub (ofQ b : F) (ofQ a)) := fSub_pos_of_lt (ofQ_lt hab)
  have hb_nn := evalBern_nonneg_of_all hu hv d 0 (PolyQ.bernstein p a b) hnn
  rw [heq] at hb_nn
  have hpow_pos := fPow_pos hba d
  have hres := fMul_nonneg (fLe_of_lt (fInv_pos hpow_pos)) hb_nn
  rw [← fMul_assoc, fInv_mul_cancel (Ne.symm (fNe_of_lt hpow_pos)), fOne_mul] at hres
  exact hres

end PolyEval

-- ============================================================================
-- Certificate Data Structures & Decidable Checkers (Pure Kernel)
-- ============================================================================

structure DualTermQ where
  weight : Q
  isEven : Bool
  vec : List Q
deriving Repr

structure SubintervalCertQ where
  a : Q
  b : Q
  terms : List DualTermQ
deriving Repr

structure QMCertQ where
  mu : Q
  g : Q
  hg : 0 < g.num
  e_tail : Q
  e_lb : Q
  k_max : Nat
  subintervals : List SubintervalCertQ

structure MMCertQ where
  g : Q
  hg : 0 < g.num
  t2_lb : Q
  t2_ub : Q
  k_max : Nat
  lower_subintervals : List SubintervalCertQ
  upper_subintervals : List SubintervalCertQ

def qmInvDen (g : Q) (hg : 0 < g.num) (m : Nat) : Q :=
  Q.mul (Q.divPos 1 g hg) (Q.mk 1 (4 * (2 * m + 1)) (by omega))

-- Clean recursive functions for proofs (matching array version on every k)
def qmPolyA (mu g : Q) (hg : 0 < g.num) : Nat → PolyQ
  | 0 => [1]
  | 1 => []
  | 2 =>
    let invD := qmInvDen g hg 1
    PolyQ.scale invD (PolyQ.scale (Q.ofNat 4) (PolyQ.mulX [1]))
  | m + 3 =>
    let mm := m + 2
    let cE := Q.ofNat (4 * (2 * mm - 1))
    let cMu := Q.neg (Q.mul (Q.ofNat (4 * (2 * mm))) mu)
    let c3 := Q.ofNat ((2 * mm - 1) * (2 * mm - 2) * (2 * mm - 3))
    let num := PolyQ.add
      (PolyQ.add (PolyQ.scale cE (PolyQ.mulX (qmPolyA mu g hg (m + 1)))) (PolyQ.scale cMu (qmPolyA mu g hg (m + 2))))
      (PolyQ.scale c3 (qmPolyA mu g hg m))
    PolyQ.trim (PolyQ.scale (qmInvDen g hg mm) num)

def qmPolyB (mu g : Q) (hg : 0 < g.num) : Nat → PolyQ
  | 0 => []
  | 1 => [1]
  | 2 =>
    let invD := qmInvDen g hg 1
    PolyQ.scale invD (PolyQ.scale (Q.neg (Q.mul (Q.ofNat 8) mu)) [1])
  | m + 3 =>
    let mm := m + 2
    let cE := Q.ofNat (4 * (2 * mm - 1))
    let cMu := Q.neg (Q.mul (Q.ofNat (4 * (2 * mm))) mu)
    let c3 := Q.ofNat ((2 * mm - 1) * (2 * mm - 2) * (2 * mm - 3))
    let num := PolyQ.add
      (PolyQ.add (PolyQ.scale cE (PolyQ.mulX (qmPolyB mu g hg (m + 1)))) (PolyQ.scale cMu (qmPolyB mu g hg (m + 2))))
      (PolyQ.scale c3 (qmPolyB mu g hg m))
    PolyQ.trim (PolyQ.scale (qmInvDen g hg mm) num)

-- Sum of -w * v_i * v_j * poly(i + j + off)
def dualRowPoly (polyAt : Nat → PolyQ) (off : Nat) (i : Nat) (wvi : Q) : Nat → List Q → PolyQ
  | _, [] => []
  | j, vj :: rest =>
    PolyQ.add (PolyQ.scale (Q.neg (Q.mul wvi vj)) (polyAt (i + j + off))) (dualRowPoly polyAt off i wvi (j + 1) rest)

def dualQuadPolyAux (polyAt : Nat → PolyQ) (off : Nat) (w : Q) (allV : List Q) : Nat → List Q → PolyQ
  | _, [] => []
  | i, vi :: rest =>
    PolyQ.add (dualRowPoly polyAt off i (Q.mul w vi) 0 allV) (dualQuadPolyAux polyAt off w allV (i + 1) rest)

def dualSumPoly (polyAt : Nat → PolyQ) : List DualTermQ → PolyQ
  | [] => []
  | t :: rest =>
    let off := if t.isEven then 0 else 1
    PolyQ.add (dualQuadPolyAux polyAt off t.weight t.vec 0 t.vec) (dualSumPoly polyAt rest)

def checkBernsteinPos (p : PolyQ) (a b : Q) : Bool :=
  let pt := PolyQ.trim p
  let bern := PolyQ.bernstein p a b
  (pt.length > 0) && (bern.length == pt.length) && bern.all Q.isPos

def checkBernsteinNonneg (p : PolyQ) (a b : Q) : Bool :=
  (PolyQ.bernstein p a b).all Q.isNonneg

def checkQMSubinterval (mu g : Q) (hg : 0 < g.num) (sub : SubintervalCertQ) : Bool :=
  Q.ltQ sub.a sub.b &&
  sub.terms.all (fun t => Q.isPos t.weight) &&
  let p0 := dualSumPoly (qmPolyA mu g hg) sub.terms
  let p1 := dualSumPoly (qmPolyB mu g hg) sub.terms
  checkBernsteinPos p0 sub.a sub.b && checkBernsteinNonneg p1 sub.a sub.b

def checkContiguous : Q → Q → List SubintervalCertQ → Bool
  | _, _, [] => false
  | start, target, [sub] => Q.eqQ start sub.a && Q.eqQ sub.b target
  | start, target, sub :: rest =>
    Q.eqQ start sub.a && checkContiguous sub.b target rest

def checkQMCert (cert : QMCertQ) : Bool :=
  let tailOk :=
    if Q.isNonneg cert.mu then Q.leQ cert.e_tail 0
    else
      let negMu2 := Q.neg (Q.mul cert.mu cert.mu)
      let den3g := Q.mul (Q.ofNat 3) cert.g
      -- e_tail <= -mu^2 / (3g)  <=>  e_tail * (3g) <= -mu^2
      Q.leQ (Q.mul cert.e_tail den3g) negMu2
  tailOk &&
  checkContiguous cert.e_tail cert.e_lb cert.subintervals &&
  cert.subintervals.all (checkQMSubinterval cert.mu cert.g cert.hg)

-- Exact Matrix Model planar moments t_{2k}(t_2)
def sumPoly (f : Nat → PolyQ) : Nat → PolyQ
  | 0 => []
  | n + 1 => PolyQ.add (sumPoly f n) (f n)

def sumPolyBounded (n : Nat) (f : (k : Nat) → k < n → PolyQ) : (r : Nat) → r ≤ n → PolyQ
  | 0, _ => []
  | r + 1, hr => PolyQ.add (sumPolyBounded n f r (by omega)) (f r (by omega))

def mmPolyStep (g : Q) (hg : 0 < g.num) (prev : List PolyQ) (m : Nat) : PolyQ :=
  let rhs := sumPolyBounded (m + 1) (fun k _ => PolyQ.mul (prev.getD k []) (prev.getD (m - k) [])) (m + 1) (Nat.le_refl _)
  let num := PolyQ.add rhs (PolyQ.scale (Q.ofInt (-1)) (prev.getD (m + 1) []))
  PolyQ.trim (PolyQ.scale (Q.divPos 1 g hg) num)

def mmPolyTable (g : Q) (hg : 0 < g.num) : Nat → List PolyQ
  | 0 => [[1]]
  | 1 => [[1], [0, 1]]
  | m + 2 =>
    let prev := mmPolyTable g hg (m + 1)
    prev ++ [mmPolyStep g hg prev m]

def mmPoly (g : Q) (hg : 0 < g.num) (n : Nat) : PolyQ :=
  (mmPolyTable g hg n).getD n []

theorem list_getD_append_left {α : Type} (xs ys : List α) (d : α) (i : Nat) (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih j (Nat.lt_of_succ_lt_succ hi)

theorem list_getD_append_right {α : Type} (xs : List α) (y d : α) :
    (xs ++ [y]).getD xs.length d = y := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, List.getD_cons_succ]
    exact ih

theorem mmPolyTable_length (g : Q) (hg : 0 < g.num) (n : Nat) :
    (mmPolyTable g hg n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      simp only [mmPolyTable, List.length_append, List.length_singleton]
      omega

theorem mmPolyTable_getD (g : Q) (hg : 0 < g.num) :
    ∀ (n j : Nat), j ≤ n → (mmPolyTable g hg n).getD j [] = mmPoly g hg j := by
  intro n
  induction n with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | succ n ih =>
    intro j hj
    by_cases hlt : j ≤ n
    · cases n with
      | zero =>
        have hj0 : j = 0 := by omega
        subst hj0; rfl
      | succ m =>
        simp only [mmPolyTable]
        rw [list_getD_append_left _ _ _ _ (by rw [mmPolyTable_length]; omega)]
        exact ih j hlt
    · have hjeq : j = n + 1 := by omega
      subst hjeq; rfl

theorem mmPoly_zero (g : Q) (hg : 0 < g.num) : mmPoly g hg 0 = [1] := rfl
theorem mmPoly_one (g : Q) (hg : 0 < g.num) : mmPoly g hg 1 = [0, 1] := rfl

theorem mmPoly_succ_succ (g : Q) (hg : 0 < g.num) (m : Nat) :
    mmPoly g hg (m + 2) =
      let rhs := sumPolyBounded (m + 1) (fun k _ => PolyQ.mul (mmPoly g hg k) (mmPoly g hg (m - k))) (m + 1) (Nat.le_refl _)
      let num := PolyQ.add rhs (PolyQ.scale (Q.ofInt (-1)) (mmPoly g hg (m + 1)))
      PolyQ.trim (PolyQ.scale (Q.divPos 1 g hg) num) := by
  have hlen : (mmPolyTable g hg (m + 1)).length = m + 2 := mmPolyTable_length g hg (m + 1)
  have hstep : mmPoly g hg (m + 2) = mmPolyStep g hg (mmPolyTable g hg (m + 1)) m := by
    unfold mmPoly
    simp only [mmPolyTable]
    rw [← hlen]
    exact list_getD_append_right _ _ _
  rw [hstep]
  unfold mmPolyStep
  have h1 : (mmPolyTable g hg (m + 1)).getD (m + 1) [] = mmPoly g hg (m + 1) :=
    mmPolyTable_getD g hg (m + 1) (m + 1) (Nat.le_refl _)
  rw [h1]
  have hsum : ∀ (r : Nat) (hr : r ≤ m + 1),
      sumPolyBounded (m + 1) (fun k _ => PolyQ.mul ((mmPolyTable g hg (m + 1)).getD k []) ((mmPolyTable g hg (m + 1)).getD (m - k) [])) r hr =
      sumPolyBounded (m + 1) (fun k _ => PolyQ.mul (mmPoly g hg k) (mmPoly g hg (m - k))) r hr := by
    intro r hr
    induction r with
    | zero => rfl
    | succ q ihq =>
      simp only [sumPolyBounded]
      rw [ihq (by omega), mmPolyTable_getD g hg (m + 1) q (by omega), mmPolyTable_getD g hg (m + 1) (m - q) (by omega)]
  rw [hsum (m + 1) (Nat.le_refl _)]

def checkMMSubinterval (g : Q) (hg : 0 < g.num) (sub : SubintervalCertQ) : Bool :=
  Q.ltQ sub.a sub.b &&
  sub.terms.all (fun t => Q.isPos t.weight) &&
  let p := dualSumPoly (mmPoly g hg) sub.terms
  checkBernsteinPos p sub.a sub.b

def checkMMCert (cert : MMCertQ) : Bool :=
  Q.ltQ 0 cert.t2_lb &&
  Q.ltQ cert.t2_lb cert.t2_ub &&
  Q.ltQ cert.t2_ub 1 &&
  checkContiguous 0 cert.t2_lb cert.lower_subintervals &&
  cert.lower_subintervals.all (checkMMSubinterval cert.g cert.hg) &&
  checkContiguous cert.t2_ub 1 cert.upper_subintervals &&
  cert.upper_subintervals.all (checkMMSubinterval cert.g cert.hg)

-- ============================================================================
-- FULL SOUNDNESS PROOFS (Zero sorry, Zero native_decide)
-- ============================================================================

section Soundness

variable {F : Type} [OrderedField F]

theorem qmInvDen_mul (g : Q) (hg : 0 < g.num) (m : Nat) :
    fMul (ofQ (qmInvDen g hg m) : F) (fMul (ofNatF (4 * (2 * m + 1))) (ofQ g)) = fOne := by
  unfold qmInvDen
  rw [ofQ_Q_mul, ofQ_divPos, ofQ_one]
  have hg_pos : fLt (fZero : F) (ofQ g) := ofQ_pos (decide_eq_true hg)
  have hn_pos : fLt (fZero : F) (ofNatF (4 * (2 * m + 1))) := ofNatF_pos (by omega)
  have h1 : (ofQ (Q.mk 1 (4 * (2 * m + 1)) (by omega)) : F) = fDiv fOne (ofNatF (4 * (2 * m + 1))) := by
    unfold ofQ; rw [show ofIntF 1 = fOne from fZero_add fOne]
  rw [h1]
  calc fMul (fMul (fDiv fOne (ofQ g)) (fDiv fOne (ofNatF (4 * (2 * m + 1))))) (fMul (ofNatF (4 * (2 * m + 1))) (ofQ g))
      = fMul (fMul (fDiv fOne (ofQ g)) (ofQ g)) (fMul (fDiv fOne (ofNatF (4 * (2 * m + 1)))) (ofNatF (4 * (2 * m + 1)))) := by
        rw [fMul_comm (ofNatF _) (ofQ g), fMul_assoc, ← fMul_assoc (fDiv fOne (ofNatF _)),
            fMul_comm (fDiv fOne (ofNatF _)) (ofQ g), fMul_assoc (ofQ g), ← fMul_assoc]
    _ = fMul fOne fOne := by
        rw [fDiv_mul_cancel (Ne.symm (fNe_of_lt hg_pos)), fDiv_mul_cancel (Ne.symm (fNe_of_lt hn_pos))]
    _ = fOne := fOne_mul fOne

theorem qm_moment_eq {mu g : Q} (hg : 0 < g.num) {E : F} (st : QMMomentState F mu g E) :
    ∀ k : Nat, st.t k = fAdd (evalPoly (qmPolyA mu g hg k) E) (fMul (st.t 1) (evalPoly (qmPolyB mu g hg k) E)) := by
  intro k
  -- Strong induction on k
  suffices ∀ n : Nat, ∀ j ≤ n,
      st.t j = fAdd (evalPoly (qmPolyA mu g hg j) E) (fMul (st.t 1) (evalPoly (qmPolyB mu g hg j) E)) from
    this k k (Nat.le_refl k)
  intro n
  induction n with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [qmPolyA, qmPolyB, evalPoly, ofQ_one, fMul_zero, fAdd_zero, st.norm]
  | succ n ih =>
    intro j hj
    by_cases hle : j ≤ n
    · exact ih j hle
    · have hjeq : j = n + 1 := by omega
      subst hjeq
      match n with
      | 0 =>
        simp [qmPolyA, qmPolyB, evalPoly, ofQ_one, fMul_zero, fAdd_zero, fZero_add, fMul_one]
      | 1 =>
        -- k = 2: from st.hhk_one
        have hstep := st.hhk_one
        rw [st.norm, fMul_one] at hstep
        have hmul := congrArg (fMul (ofQ (qmInvDen g hg 1))) hstep
        rw [← fMul_assoc, show (12 : Nat) = 4 * (2 * 1 + 1) from rfl, qmInvDen_mul g hg 1, fOne_mul] at hmul
        rw [hmul]
        have hA2 : evalPoly (qmPolyA mu g hg 2) E = fMul (ofQ (qmInvDen g hg 1)) (fMul (ofNatF 4) E) := by
          unfold qmPolyA
          simp only [evalPoly_scale, evalPoly_mulX, evalPoly, ofQ_ofNat, ofQ_one, fMul_zero, fAdd_zero, fMul_one]
        have hB2 : evalPoly (qmPolyB mu g hg 2) E = fMul (ofQ (qmInvDen g hg 1)) (fNeg (fMul (ofNatF 8) (ofQ mu))) := by
          unfold qmPolyB
          simp only [evalPoly_scale, evalPoly, ofQ_Q_neg, ofQ_Q_mul, ofQ_ofNat, ofQ_one, fMul_zero, fAdd_zero, fMul_one]
        change fMul (ofQ (qmInvDen g hg 1)) (fSub (fMul (ofNatF 4) E) (fMul (fMul (ofNatF 8) (ofQ mu)) (st.t 1))) =
               fAdd (evalPoly (qmPolyA mu g hg 2) E) (fMul (st.t 1) (evalPoly (qmPolyB mu g hg 2) E))
        rw [hA2, hB2, fMul_sub]
        unfold fSub
        congr 1
        rw [fMul_neg (ofQ (qmInvDen g hg 1)), fMul_neg (st.t 1)]; congr 1; rw [← fMul_assoc (st.t 1), fMul_comm (st.t 1) (ofQ (qmInvDen g hg 1)), fMul_assoc (ofQ (qmInvDen g hg 1)) (st.t 1), fMul_comm (st.t 1)]
      | m + 2 =>
        -- k = m + 3 = (m + 1) + 2; mm = m + 2 ≥ 2
        have hstep := st.hhk_step (m + 2) (by omega)
        have hmul := congrArg (fMul (ofQ (qmInvDen g hg (m + 2)))) hstep
        rw [← fMul_assoc, qmInvDen_mul g hg (m + 2), fOne_mul] at hmul
        rw [hmul]
        have hm1 := ih (m + 1) (by omega)
        have hm2 := ih (m + 2) (by omega)
        have hm0 := ih m (by omega)
        rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        rw [hm1, hm2, hm0]
        have hA3_def : qmPolyA mu g hg (m + 3) =
            PolyQ.trim (PolyQ.scale (qmInvDen g hg (m + 2))
              (PolyQ.add (PolyQ.add (PolyQ.scale (Q.ofNat (4 * (2 * (m + 2) - 1))) (PolyQ.mulX (qmPolyA mu g hg (m + 1))))
                                    (PolyQ.scale (Q.neg (Q.mul (Q.ofNat (4 * (2 * (m + 2)))) mu)) (qmPolyA mu g hg (m + 2))))
                         (PolyQ.scale (Q.ofNat ((2 * (m + 2) - 1) * (2 * (m + 2) - 2) * (2 * (m + 2) - 3))) (qmPolyA mu g hg m)))) := rfl
        have hB3_def : qmPolyB mu g hg (m + 3) =
            PolyQ.trim (PolyQ.scale (qmInvDen g hg (m + 2))
              (PolyQ.add (PolyQ.add (PolyQ.scale (Q.ofNat (4 * (2 * (m + 2) - 1))) (PolyQ.mulX (qmPolyB mu g hg (m + 1))))
                                    (PolyQ.scale (Q.neg (Q.mul (Q.ofNat (4 * (2 * (m + 2)))) mu)) (qmPolyB mu g hg (m + 2))))
                         (PolyQ.scale (Q.ofNat ((2 * (m + 2) - 1) * (2 * (m + 2) - 2) * (2 * (m + 2) - 3))) (qmPolyB mu g hg m)))) := rfl
        have hA3 : evalPoly (qmPolyA mu g hg (m + 3)) E =
            fMul (ofQ (qmInvDen g hg (m + 2)))
              (fAdd (fAdd (fMul (ofNatF (4 * (2 * (m + 2) - 1))) (fMul E (evalPoly (qmPolyA mu g hg (m + 1)) E)))
                          (fMul (fNeg (fMul (ofNatF (4 * (2 * (m + 2)))) (ofQ mu))) (evalPoly (qmPolyA mu g hg (m + 2)) E)))
                    (fMul (ofNatF ((2 * (m + 2) - 1) * (2 * (m + 2) - 2) * (2 * (m + 2) - 3))) (evalPoly (qmPolyA mu g hg m) E))) := by
          rw [hA3_def]
          simp only [evalPoly_trim, evalPoly_scale, evalPoly_add, evalPoly_mulX, ofQ_ofNat, ofQ_Q_neg, ofQ_Q_mul]
        have hB3 : evalPoly (qmPolyB mu g hg (m + 3)) E =
            fMul (ofQ (qmInvDen g hg (m + 2)))
              (fAdd (fAdd (fMul (ofNatF (4 * (2 * (m + 2) - 1))) (fMul E (evalPoly (qmPolyB mu g hg (m + 1)) E)))
                          (fMul (fNeg (fMul (ofNatF (4 * (2 * (m + 2)))) (ofQ mu))) (evalPoly (qmPolyB mu g hg (m + 2)) E)))
                    (fMul (ofNatF ((2 * (m + 2) - 1) * (2 * (m + 2) - 2) * (2 * (m + 2) - 3))) (evalPoly (qmPolyB mu g hg m) E))) := by
          rw [hB3_def]
          simp only [evalPoly_trim, evalPoly_scale, evalPoly_add, evalPoly_mulX, ofQ_ofNat, ofQ_Q_neg, ofQ_Q_mul]
        change _ = fAdd (evalPoly (qmPolyA mu g hg (m + 3)) E) (fMul (st.t 1) (evalPoly (qmPolyB mu g hg (m + 3)) E))
        rw [hA3, hB3]
        let invD : F := ofQ (qmInvDen g hg (m + 2))
        let cE : F := ofNatF (4 * (2 * (m + 2) - 1))
        let cMu : F := fMul (ofNatF (4 * (2 * (m + 2)))) (ofQ mu)
        let c3 : F := ofNatF ((2 * (m + 2) - 1) * (2 * (m + 2) - 2) * (2 * (m + 2) - 3))
        let a1 : F := evalPoly (qmPolyA mu g hg (m + 1)) E
        let b1 : F := evalPoly (qmPolyB mu g hg (m + 1)) E
        let a2 : F := evalPoly (qmPolyA mu g hg (m + 2)) E
        let b2 : F := evalPoly (qmPolyB mu g hg (m + 2)) E
        let a0 : F := evalPoly (qmPolyA mu g hg m) E
        let b0 : F := evalPoly (qmPolyB mu g hg m) E
        let t2 : F := st.t 1
        show fMul invD (fAdd (fSub (fMul cE (fMul E (fAdd a1 (fMul t2 b1)))) (fMul cMu (fAdd a2 (fMul t2 b2)))) (fMul c3 (fAdd a0 (fMul t2 b0)))) =
             fAdd (fMul invD (fAdd (fAdd (fMul cE (fMul E a1)) (fMul (fNeg cMu) a2)) (fMul c3 a0)))
                  (fMul t2 (fMul invD (fAdd (fAdd (fMul cE (fMul E b1)) (fMul (fNeg cMu) b2)) (fMul c3 b0))))
        rw [← fMul_assoc t2 invD, fMul_comm t2 invD, fMul_assoc invD t2, ← fLeft_distrib invD]
        congr 1
        unfold fSub
        rw [fLeft_distrib E, fLeft_distrib cE, fLeft_distrib cMu, fNeg_add, fLeft_distrib c3]
        rw [fLeft_distrib t2, fLeft_distrib t2]
        have hneg1 : fNeg (fMul cMu a2) = fMul (fNeg cMu) a2 := (fNeg_mul cMu a2).symm
        have hneg2 : fNeg (fMul cMu (fMul t2 b2)) = fMul t2 (fMul (fNeg cMu) b2) := by
          rw [← fMul_assoc, fMul_comm cMu t2, fMul_assoc, ← fMul_neg, ← fNeg_mul]
        have h1 : fMul cE (fMul E (fMul t2 b1)) = fMul t2 (fMul cE (fMul E b1)) := by
          rw [← fMul_assoc E t2 b1, fMul_comm E t2, fMul_assoc t2 E b1, ← fMul_assoc cE t2, fMul_comm cE t2, fMul_assoc]
        have h3 : fMul c3 (fMul t2 b0) = fMul t2 (fMul c3 b0) := by
          rw [← fMul_assoc, fMul_comm c3 t2, fMul_assoc]
        rw [hneg1, hneg2, h1, h3]
        -- Reassociate 6-term sum: ((X1 + Y1) + (X2 + Y2)) + (X3 + Y3) = ((X1 + X2) + X3) + ((Y1 + Y2) + Y3)
        have h6 : ∀ x1 y1 x2 y2 x3 y3 : F,
            fAdd (fAdd (fAdd x1 y1) (fAdd x2 y2)) (fAdd x3 y3) =
            fAdd (fAdd (fAdd x1 x2) x3) (fAdd (fAdd y1 y2) y3) := by
          intro x1 y1 x2 y2 x3 y3
          have h4 : ∀ p q r s : F, fAdd (fAdd p q) (fAdd r s) = fAdd (fAdd p r) (fAdd q s) := by
            intro p q r s
            rw [fAdd_assoc p q, ← fAdd_assoc q r s, fAdd_comm q r, fAdd_assoc r q s, ← fAdd_assoc p r]
          rw [h4 x1 y1 x2 y2, h4 (fAdd x1 x2) (fAdd y1 y2) x3 y3]
        exact h6 _ _ _ _ _ _

theorem hankel_t1_nonneg {t : Nat → F} (hodd : ∀ v : List F, fLe fZero (hankelQuad t 1 v)) :
    fLe fZero (t 1) := by
  have h := hodd [fOne]
  simp only [hankelQuad, hankelQuadAux, hankelRow, Nat.add_zero, Nat.zero_add, fOne_mul, fAdd_zero] at h
  exact h

theorem hankel_t2_nonneg {t : Nat → F} (heven : ∀ v : List F, fLe fZero (hankelQuad t 0 v)) :
    fLe fZero (t 2) := by
  have h := heven [fZero, fOne]
  simp only [hankelQuad, hankelQuadAux, hankelRow, fZero_mul, fMul_zero, fOne_mul, fZero_add, fAdd_zero] at h
  exact h

theorem hankel_t2_ge_t1_sq {t : Nat → F} (h0 : t 0 = fOne)
    (heven : ∀ v : List F, fLe fZero (hankelQuad t 0 v)) :
    fLe (fMul (t 1) (t 1)) (t 2) := by
  have h := heven [fNeg (t 1), fOne]
  simp only [hankelQuad, hankelQuadAux, hankelRow, h0, fMul_one, fOne_mul, fAdd_zero, fNeg_mul, fMul_neg, fNeg_neg] at h
  rw [fAdd_right_neg, fZero_add, fAdd_comm] at h
  exact fLe_of_sub_nonneg h

theorem qm_tail_nonneg_mu {mu g : Q} (hmu : Q.isNonneg mu = true) (hg : 0 < g.num) {E : F}
    (st : QMMomentState F mu g E) : fLe fZero E := by
  have h1 := st.hhk_one
  rw [st.norm, fMul_one] at h1
  -- 4 E = 12 g t2 + 8 mu t1 ≥ 0
  have h4E : fMul (ofNatF 4) E = fAdd (fMul (fMul (ofNatF 12) (ofQ g)) (st.t 2)) (fMul (fMul (ofNatF 8) (ofQ mu)) (st.t 1)) := by
    have := congrArg (fun z => fAdd z (fMul (fMul (ofNatF 8) (ofQ mu)) (st.t 1))) h1
    rw [fSub_add_cancel] at this; exact this.symm
  have ht1 := hankel_t1_nonneg st.hankel_odd_psd
  have ht2 := hankel_t2_nonneg st.hankel_even_psd
  have hgpos := fLe_of_lt (ofQ_pos (F := F) (decide_eq_true hg))
  have hmupos : fLe (fZero : F) (ofQ mu) := ofQ_nonneg hmu
  have h4pos := ofNatF_pos (F := F) (by omega : 0 < 4)
  have h12nn := fLe_of_lt (ofNatF_pos (F := F) (by omega : 0 < 12))
  have h8nn := fLe_of_lt (ofNatF_pos (F := F) (by omega : 0 < 8))
  have hrhs : fLe fZero (fMul (ofNatF 4) E) := by
    rw [h4E]
    exact fAdd_nonneg (fMul_nonneg (fMul_nonneg h12nn hgpos) ht2) (fMul_nonneg (fMul_nonneg h8nn hmupos) ht1)
  have hE := fMul_nonneg (fLe_of_lt (fInv_pos h4pos)) hrhs
  rw [← fMul_assoc, fInv_mul_cancel (Ne.symm (fNe_of_lt h4pos)), fOne_mul] at hE
  exact hE

theorem qm_tail_general {mu g : Q} (hg : 0 < g.num) {E : F}
    (st : QMMomentState F mu g E) :
    fLe (ofQ (Q.neg (Q.mul mu mu))) (fMul E (ofQ (Q.mul (Q.ofNat 3) g))) := by
  -- 3 g * (4 E) + 4 mu^2 = 36 g^2 (t2 - t1^2) + (6 g t1 + 2 mu)^2 >= 0!
  have h1 := st.hhk_one
  rw [st.norm, fMul_one] at h1
  have h4E : fMul (ofNatF 4) E = fAdd (fMul (fMul (ofNatF 12) (ofQ g)) (st.t 2)) (fMul (fMul (ofNatF 8) (ofQ mu)) (st.t 1)) := by
    have := congrArg (fun z => fAdd z (fMul (fMul (ofNatF 8) (ofQ mu)) (st.t 1))) h1
    rw [fSub_add_cancel] at this; exact this.symm
  have hsq : fLe fZero (fSub (st.t 2) (fMul (st.t 1) (st.t 1))) :=
    fSub_nonneg_of_le (hankel_t2_ge_t1_sq st.norm st.hankel_even_psd)
  have hsq2 : fLe fZero (fMul (fAdd (fMul (fMul (ofNatF 6) (ofQ g)) (st.t 1)) (fMul (ofNatF 2) (ofQ mu)))
                              (fAdd (fMul (fMul (ofNatF 6) (ofQ g)) (st.t 1)) (fMul (ofNatF 2) (ofQ mu)))) := by
    let z := fAdd (fMul (fMul (ofNatF 6) (ofQ g)) (st.t 1)) (fMul (ofNatF 2) (ofQ mu))
    rcases fLe_total fZero z with h | h
    · exact fMul_nonneg h h
    · have hnz := fSub_nonneg_of_le h
      rw [fZero_sub] at hnz
      have hp := fMul_nonneg hnz hnz
      rw [fNeg_mul, fMul_neg, fNeg_neg] at hp
      exact hp
  have hgpos := fLe_of_lt (ofQ_pos (F := F) (decide_eq_true hg))
  have h36 : fLe (fZero : F) (fMul (ofNatF 36) (fMul (ofQ g) (ofQ g))) :=
    fMul_nonneg (fLe_of_lt (ofNatF_pos (F := F) (by omega : 0 < 36))) (fMul_nonneg hgpos hgpos)
  have htot := fAdd_nonneg (fMul_nonneg h36 hsq) hsq2
  -- Show htot equals 4 * (E * (3g) - (-mu^2))!
  have hid : fAdd (fMul (fMul (ofNatF 36) (fMul (ofQ g) (ofQ g))) (fSub (st.t 2) (fMul (st.t 1) (st.t 1))))
                  (fMul (fAdd (fMul (fMul (ofNatF 6) (ofQ g)) (st.t 1)) (fMul (ofNatF 2) (ofQ mu)))
                        (fAdd (fMul (fMul (ofNatF 6) (ofQ g)) (st.t 1)) (fMul (ofNatF 2) (ofQ mu)))) =
             fMul (ofNatF 4) (fSub (fMul E (ofQ (Q.mul (Q.ofNat 3) g))) (ofQ (Q.neg (Q.mul mu mu)))) := by
    rw [ofQ_Q_mul, ofQ_ofNat, ofQ_Q_neg, ofQ_Q_mul]
    let G : F := ofQ g
    let M : F := ofQ mu
    let t1 : F := st.t 1
    let t2 : F := st.t 2
    have h4_3 : fMul (ofNatF 4) (fMul E (fMul (ofNatF 3) G)) = fMul (fMul (ofNatF 3) G) (fMul (ofNatF 4) E) := by
      rw [← fMul_assoc (ofNatF 4) E, fMul_comm (fMul (ofNatF 4) E)]
    rw [fMul_sub (ofNatF 4)]
    change fAdd (fMul (fMul (ofNatF 36) (fMul G G)) (fSub t2 (fMul t1 t1)))
                (fMul (fAdd (fMul (fMul (ofNatF 6) G) t1) (fMul (ofNatF 2) M))
                      (fAdd (fMul (fMul (ofNatF 6) G) t1) (fMul (ofNatF 2) M))) =
           fSub (fMul (ofNatF 4) (fMul E (fMul (ofNatF 3) G))) (fMul (ofNatF 4) (fNeg (fMul M M)))
    rw [h4_3, h4E]
    unfold fSub; rw [fMul_neg, fNeg_neg]
    rw [fLeft_distrib (fMul (ofNatF 3) G)]
    have h3_12 : fMul (fMul (ofNatF 3) G) (fMul (fMul (ofNatF 12) G) t2) = fMul (fMul (ofNatF 36) (fMul G G)) t2 := by
      rw [show (36 : Nat) = 3 * 12 from rfl, ofNatF_mul]
      calc fMul (fMul (ofNatF 3) G) (fMul (fMul (ofNatF 12) G) t2)
          = fMul (fMul (fMul (ofNatF 3) G) (fMul (ofNatF 12) G)) t2 := (fMul_assoc _ _ _).symm
        _ = fMul (fMul (fMul (ofNatF 3) (ofNatF 12)) (fMul G G)) t2 := by
            congr 1; rw [fMul_assoc (ofNatF 3), ← fMul_assoc G (ofNatF 12) G, fMul_comm G (ofNatF 12), fMul_assoc (ofNatF 12), ← fMul_assoc]
    have h3_8 : fMul (fMul (ofNatF 3) G) (fMul (fMul (ofNatF 8) M) t1) = fMul (fMul (ofNatF 24) (fMul G M)) t1 := by
      rw [show (24 : Nat) = 3 * 8 from rfl, ofNatF_mul]
      calc fMul (fMul (ofNatF 3) G) (fMul (fMul (ofNatF 8) M) t1)
          = fMul (fMul (fMul (ofNatF 3) G) (fMul (ofNatF 8) M)) t1 := (fMul_assoc _ _ _).symm
        _ = fMul (fMul (fMul (ofNatF 3) (ofNatF 8)) (fMul G M)) t1 := by
            congr 1; rw [fMul_assoc (ofNatF 3), ← fMul_assoc G (ofNatF 8) M, fMul_comm G (ofNatF 8), fMul_assoc (ofNatF 8), ← fMul_assoc]
    rw [h3_12, h3_8]
    -- Expand LHS
    rw [fLeft_distrib (fMul (ofNatF 36) (fMul G G)), fMul_neg]
    rw [fRight_distrib, fLeft_distrib, fLeft_distrib]
    have h66 : fMul (fMul (fMul (ofNatF 6) G) t1) (fMul (fMul (ofNatF 6) G) t1) =
        fMul (fMul (ofNatF 36) (fMul G G)) (fMul t1 t1) := by
      rw [show (36 : Nat) = 6 * 6 from rfl, ofNatF_mul]
      have hswap : fMul (fMul (ofNatF 6) G) (fMul (ofNatF 6) G) = fMul (fMul (ofNatF 6) (ofNatF 6)) (fMul G G) := by
        rw [fMul_assoc (ofNatF 6), ← fMul_assoc G (ofNatF 6) G, fMul_comm G (ofNatF 6), fMul_assoc (ofNatF 6), ← fMul_assoc]
      calc fMul (fMul (fMul (ofNatF 6) G) t1) (fMul (fMul (ofNatF 6) G) t1)
          = fMul (fMul (fMul (ofNatF 6) G) (fMul (ofNatF 6) G)) (fMul t1 t1) := by
            rw [fMul_assoc (fMul (ofNatF 6) G), ← fMul_assoc t1, fMul_comm t1 (fMul (ofNatF 6) G), fMul_assoc (fMul (ofNatF 6) G), ← fMul_assoc]
        _ = fMul (fMul (fMul (ofNatF 6) (ofNatF 6)) (fMul G G)) (fMul t1 t1) := by rw [hswap]
    have h62 : fMul (fMul (fMul (ofNatF 6) G) t1) (fMul (ofNatF 2) M) = fMul (fMul (ofNatF 12) (fMul G M)) t1 := by
      rw [show (12 : Nat) = 6 * 2 from rfl, ofNatF_mul]
      calc fMul (fMul (fMul (ofNatF 6) G) t1) (fMul (ofNatF 2) M)
          = fMul (fMul (fMul (ofNatF 6) G) (fMul (ofNatF 2) M)) t1 := by
            rw [fMul_assoc, fMul_comm t1, ← fMul_assoc]
        _ = fMul (fMul (fMul (ofNatF 6) (ofNatF 2)) (fMul G M)) t1 := by
            congr 1; rw [fMul_assoc (ofNatF 6), ← fMul_assoc G (ofNatF 2) M, fMul_comm G (ofNatF 2), fMul_assoc (ofNatF 2), ← fMul_assoc]
    have h26 : fMul (fMul (ofNatF 2) M) (fMul (fMul (ofNatF 6) G) t1) = fMul (fMul (ofNatF 12) (fMul G M)) t1 := by
      rw [fMul_comm, h62]
    have h22 : fMul (fMul (ofNatF 2) M) (fMul (ofNatF 2) M) = fMul (ofNatF 4) (fMul M M) := by
      rw [show (4 : Nat) = 2 * 2 from rfl, ofNatF_mul]
      rw [fMul_assoc (ofNatF 2), ← fMul_assoc M (ofNatF 2) M, fMul_comm M (ofNatF 2), fMul_assoc (ofNatF 2), ← fMul_assoc]
    have h1212 : fAdd (fMul (fMul (ofNatF 12) (fMul G M)) t1) (fMul (fMul (ofNatF 12) (fMul G M)) t1) =
        fMul (fMul (ofNatF 24) (fMul G M)) t1 := by
      rw [← fRight_distrib, ← fRight_distrib, ← ofNatF_add]
    rw [h66, h62, h26, h22]
    let X := fMul (fMul (ofNatF 36) (fMul G G)) t2
    let Y := fMul (fMul (ofNatF 36) (fMul G G)) (fMul t1 t1)
    let Z := fMul (fMul (ofNatF 12) (fMul G M)) t1
    let W := fMul (ofNatF 4) (fMul M M)
    calc fAdd (fAdd X (fNeg Y)) (fAdd (fAdd Y Z) (fAdd Z W))
        = fAdd X (fAdd (fAdd (fNeg Y) Y) (fAdd Z (fAdd Z W))) := by
          rw [fAdd_assoc X, ← fAdd_assoc (fNeg Y) (fAdd Y Z), ← fAdd_assoc (fNeg Y) Y Z, fAdd_assoc (fAdd (fNeg Y) Y)]
      _ = fAdd X (fAdd (fAdd Z Z) W) := by rw [fAdd_left_neg, fZero_add, ← fAdd_assoc Z Z W]
      _ = fAdd (fAdd X (fAdd Z Z)) W := (fAdd_assoc _ _ _).symm
      _ = fAdd (fAdd X (fMul (fMul (ofNatF 24) (fMul G M)) t1)) W := by rw [h1212]
  rw [hid] at htot
  have h4pos := ofNatF_pos (F := F) (by omega : 0 < 4)
  have hsub := fMul_nonneg (fLe_of_lt (fInv_pos h4pos)) htot
  rw [← fMul_assoc, fInv_mul_cancel (Ne.symm (fNe_of_lt h4pos)), fOne_mul] at hsub
  exact fLe_of_sub_nonneg hsub

-- Bridge from dualSumPoly to Hankel quadratic forms
theorem dualRow_eval_qm {mu g : Q} (hg : 0 < g.num) {E : F} (st : QMMomentState F mu g E)
    (off i : Nat) (w vi : Q) (j : Nat) (vs : List Q) :
    fAdd (evalPoly (dualRowPoly (qmPolyA mu g hg) off i (Q.mul w vi) j vs) E)
         (fMul (st.t 1) (evalPoly (dualRowPoly (qmPolyB mu g hg) off i (Q.mul w vi) j vs) E)) =
    fNeg (fMul (ofQ w) (hankelRow st.t off i (ofQ vi) j (vs.map ofQ))) := by
  induction vs generalizing j with
  | nil => simp [dualRowPoly, evalPoly, hankelRow, fMul_zero, fAdd_zero, fNeg_zero]
  | cons vj rest ih =>
    simp only [dualRowPoly, List.map_cons, hankelRow, evalPoly_add, evalPoly_scale, ofQ_Q_neg, ofQ_Q_mul]
    rw [fLeft_distrib (st.t 1), fLeft_distrib (ofQ w), fNeg_add]
    have hcomb : ∀ a b c d : F, fAdd (fAdd a b) (fAdd c d) = fAdd (fAdd a c) (fAdd b d) := by
      intro a b c d
      rw [fAdd_assoc a b, ← fAdd_assoc b c d, fAdd_comm b c, fAdd_assoc c b d, ← fAdd_assoc a c]
    rw [hcomb, ih (j + 1)]
    congr 1
    rw [qm_moment_eq hg st (i + j + off)]
    let c : F := fMul (fMul (ofQ w) (ofQ vi)) (ofQ vj)
    let pA : F := evalPoly (qmPolyA mu g hg (i + j + off)) E
    let pB : F := evalPoly (qmPolyB mu g hg (i + j + off)) E
    calc fAdd (fMul (fNeg c) pA) (fMul (st.t 1) (fMul (fNeg c) pB))
        = fAdd (fMul (fNeg c) pA) (fMul (fNeg c) (fMul (st.t 1) pB)) := by
          congr 1; rw [← fMul_assoc, fMul_comm (st.t 1) (fNeg c), fMul_assoc]
      _ = fMul (fNeg c) (fAdd pA (fMul (st.t 1) pB)) := (fLeft_distrib _ _ _).symm
      _ = fNeg (fMul c (fAdd pA (fMul (st.t 1) pB))) := fNeg_mul _ _
      _ = fNeg (fMul (ofQ w) (fMul (fMul (ofQ vi) (ofQ vj)) (fAdd pA (fMul (st.t 1) pB)))) := by
          congr 1; dsimp [c]; rw [fMul_assoc (ofQ w), fMul_assoc (ofQ w)]

theorem dualQuad_eval_qm {mu g : Q} (hg : 0 < g.num) {E : F} (st : QMMomentState F mu g E)
    (off : Nat) (w : Q) (allV : List Q) (i : Nat) (vs : List Q) :
    fAdd (evalPoly (dualQuadPolyAux (qmPolyA mu g hg) off w allV i vs) E)
         (fMul (st.t 1) (evalPoly (dualQuadPolyAux (qmPolyB mu g hg) off w allV i vs) E)) =
    fNeg (fMul (ofQ w) (hankelQuadAux st.t off (allV.map ofQ) i (vs.map ofQ))) := by
  induction vs generalizing i with
  | nil => simp [dualQuadPolyAux, evalPoly, hankelQuadAux, fMul_zero, fAdd_zero, fNeg_zero]
  | cons vi rest ih =>
    simp only [dualQuadPolyAux, List.map_cons, hankelQuadAux, evalPoly_add]
    rw [fLeft_distrib (st.t 1), fLeft_distrib (ofQ w), fNeg_add]
    have hcomb : ∀ a b c d : F, fAdd (fAdd a b) (fAdd c d) = fAdd (fAdd a c) (fAdd b d) := by
      intro a b c d
      rw [fAdd_assoc a b, ← fAdd_assoc b c d, fAdd_comm b c, fAdd_assoc c b d, ← fAdd_assoc a c]
    rw [hcomb, dualRow_eval_qm hg st off i w vi 0 allV, ih (i + 1)]

theorem dualSum_nonpos_qm {mu g : Q} (hg : 0 < g.num) {E : F} (st : QMMomentState F mu g E)
    (terms : List DualTermQ) (hw : terms.all (fun t => Q.isPos t.weight) = true) :
    fLe (fAdd (evalPoly (dualSumPoly (qmPolyA mu g hg) terms) E)
              (fMul (st.t 1) (evalPoly (dualSumPoly (qmPolyB mu g hg) terms) E))) fZero := by
  induction terms with
  | nil => simp [dualSumPoly, evalPoly, fMul_zero, fAdd_zero]; exact fLe_refl fZero
  | cons t rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hw
    simp only [dualSumPoly, evalPoly_add]
    rw [fLeft_distrib (st.t 1)]
    have hcomb : ∀ a b c d : F, fAdd (fAdd a b) (fAdd c d) = fAdd (fAdd a c) (fAdd b d) := by
      intro a b c d
      rw [fAdd_assoc a b, ← fAdd_assoc b c d, fAdd_comm b c, fAdd_assoc c b d, ← fAdd_assoc a c]
    rw [hcomb, dualQuad_eval_qm hg st (if t.isEven then 0 else 1) t.weight t.vec 0 t.vec]
    have hpsd : fLe fZero (hankelQuad st.t (if t.isEven then 0 else 1) (t.vec.map ofQ)) := by
      cases t.isEven
      · exact st.hankel_odd_psd (t.vec.map ofQ)
      · exact st.hankel_even_psd (t.vec.map ofQ)
    have hterm : fLe (fNeg (fMul (ofQ t.weight) (hankelQuad st.t (if t.isEven then 0 else 1) (t.vec.map ofQ)))) fZero :=
      fNeg_nonpos_of_nonneg (fMul_nonneg (fLe_of_lt (ofQ_pos hw.1)) hpsd)
    have hsum := fAdd_le_add hterm (ih hw.2)
    rw [fZero_add] at hsum; exact hsum

theorem qm_subinterval_contradiction {mu g : Q} (hg : 0 < g.num) {E : F}
    (st : QMMomentState F mu g E) (sub : SubintervalCertQ)
    (hchk : checkQMSubinterval mu g hg sub = true)
    (hlo : fLe (ofQ sub.a) E) (hhi : fLe E (ofQ sub.b)) : False := by
  unfold checkQMSubinterval checkBernsteinPos checkBernsteinNonneg at hchk
  have h1 := Bool.and_eq_true _ _ |>.mp hchk
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  have h3 := Bool.and_eq_true _ _ |>.mp h1.2
  have h4 := Bool.and_eq_true _ _ |>.mp h3.1
  have h5 := Bool.and_eq_true _ _ |>.mp h4.1
  have hab := h2.1
  have hw := h2.2
  have hne : 0 < (PolyQ.trim (dualSumPoly (qmPolyA mu g hg) sub.terms)).length := of_decide_eq_true h5.1
  have hlen := beq_iff_eq.mp h5.2
  have hpos := h4.2
  have hnn := h3.2
  have hp0 : fLt fZero (evalPoly (dualSumPoly (qmPolyA mu g hg) sub.terms) E) :=
    evalPoly_pos_on_interval hab hlo hhi hne hlen hpos
  have hp1 : fLe fZero (evalPoly (dualSumPoly (qmPolyB mu g hg) sub.terms) E) :=
    evalPoly_nonneg_on_interval hab hlo hhi hnn
  have ht1 : fLe fZero (st.t 1) := hankel_t1_nonneg st.hankel_odd_psd
  have hpos_sum : fLt fZero (fAdd (evalPoly (dualSumPoly (qmPolyA mu g hg) sub.terms) E)
                                  (fMul (st.t 1) (evalPoly (dualSumPoly (qmPolyB mu g hg) sub.terms) E))) :=
    fAdd_pos_of_pos_of_nonneg hp0 (fMul_nonneg ht1 hp1)
  have hle_sum := dualSum_nonpos_qm hg st sub.terms hw
  exact fNot_le_of_lt hpos_sum hle_sum

theorem qm_cover_contradiction {mu g : Q} (hg : 0 < g.num) {E : F}
    (st : QMMomentState F mu g E) :
    ∀ (subs : List SubintervalCertQ) (start target : Q),
      checkContiguous start target subs = true →
      subs.all (checkQMSubinterval mu g hg) = true →
      fLe (ofQ start) E → fLe E (ofQ target) → False := by
  intro subs
  induction subs with
  | nil =>
    intro start target hcont
    simp [checkContiguous] at hcont
  | cons sub rest ih =>
    intro start target hcont hall hlo hhi
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases rest with
    | nil =>
      simp only [checkContiguous, Bool.and_eq_true] at hcont
      rw [ofQ_eq hcont.1] at hlo
      rw [← ofQ_eq hcont.2] at hhi
      exact qm_subinterval_contradiction hg st sub hall.1 hlo hhi
    | cons sub2 rest2 =>
      simp only [checkContiguous, Bool.and_eq_true] at hcont
      rw [ofQ_eq hcont.1] at hlo
      rcases fLe_total E (ofQ sub.b) with hle | hge
      · exact qm_subinterval_contradiction hg st sub hall.1 hlo hle
      · exact ih sub.b target hcont.2 hall.2 hge hhi

/-- Main General Soundness Theorem for 1D Quantum Mechanics (H = p^2 + μ x^2 + g x^4):
    If `checkQMCert cert = true`, then EVERY QMMomentState over ANY OrderedField F (e.g. ℝ)
    satisfies the strict ground-state energy lower bound `ofQ cert.e_lb < E`. -/
theorem qm_cert_sound (cert : QMCertQ) (hchk : checkQMCert cert = true)
    {E : F} (st : QMMomentState F cert.mu cert.g E) :
    fLt (ofQ cert.e_lb) E := by
  unfold checkQMCert at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨htail, hcont⟩, hall⟩
  -- First prove ofQ cert.e_tail ≤ E
  have hlo : fLe (ofQ cert.e_tail) E := by
    by_cases hmu : Q.isNonneg cert.mu = true
    · simp only [hmu, ↓reduceIte] at htail
      have h1 : fLe (ofQ cert.e_tail : F) (ofQ 0) := ofQ_le htail
      rw [ofQ_zero] at h1
      exact fLe_trans h1 (qm_tail_nonneg_mu hmu cert.hg st)
    · simp only [hmu, Bool.false_eq_true, ↓reduceIte] at htail
      have h1 := ofQ_le (F := F) htail
      rw [ofQ_Q_mul] at h1
      have h2 := fLe_trans h1 (qm_tail_general cert.hg st)
      have h3g_pos : fLt (fZero : F) (ofQ (Q.mul (Q.ofNat 3) cert.g)) := by
        rw [ofQ_Q_mul, ofQ_ofNat]
        exact fMul_pos (ofNatF_pos (by omega)) (ofQ_pos (decide_eq_true cert.hg))
      have h3 := fMul_le_mul_of_nonneg_right h2 (fLe_of_lt (fInv_pos h3g_pos))
      rw [fMul_assoc, fMul_assoc, fMul_inv_cancel (Ne.symm (fNe_of_lt h3g_pos)), fMul_one, fMul_one] at h3
      exact h3
  -- Now prove E > ofQ cert.e_lb by contradiction
  apply fLt_of_not_le
  intro hle
  exact qm_cover_contradiction cert.hg st cert.subintervals cert.e_tail cert.e_lb hcont hall hlo hle

-- ============================================================================
-- Model 2: 0D Hermitian One-Matrix Model Soundness
-- ============================================================================

theorem evalPoly_sumPolyBounded (n : Nat) (f : (k : Nat) → k < n → PolyQ) (r : Nat) (hr : r ≤ n) (x : F) :
    evalPoly (sumPolyBounded n f r hr) x = sumF (fun k => if hk : k < n then evalPoly (f k hk) x else fZero) r := by
  induction r with
  | zero => rfl
  | succ q ih =>
    simp only [sumPolyBounded, sumF, evalPoly_add, ih (by omega)]
    congr 1
    have hq : q < n := by omega
    simp [hq]

theorem mm_moment_eq {g : Q} (hg : 0 < g.num) (st : MatrixModelPlanarState F g) :
    ∀ k : Nat, st.t k = evalPoly (mmPoly g hg k) (st.t 1) := by
  intro k
  suffices ∀ n : Nat, ∀ j ≤ n, st.t j = evalPoly (mmPoly g hg j) (st.t 1) from
    this k k (Nat.le_refl k)
  intro n
  induction n with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [mmPoly_zero, evalPoly, ofQ_one, fMul_zero, fAdd_zero, st.norm]
  | succ n ih =>
    intro j hj
    by_cases hle : j ≤ n
    · exact ih j hle
    · have hjeq : j = n + 1 := by omega
      subst hjeq
      match n with
      | 0 =>
        simp [mmPoly_one, evalPoly, ofQ_zero, ofQ_one, fZero_add, fMul_zero, fAdd_zero, fMul_one]
      | m + 1 =>
        -- j = m + 2 = (m + 1) + 1; loop_eq at (m + 1) ≥ 1:
        -- t (m + 1) + g * t (m + 2) = sumF (fun k => t k * t (m - k)) (m + 1)
        have hloop := st.loop_eq (m + 1) (by omega)
        have hgt : fMul (ofQ g) (st.t (m + 2)) =
            fAdd (sumF (fun k => fMul (st.t k) (st.t (m - k))) (m + 1)) (fNeg (st.t (m + 1))) := by
          have := congrArg (fun z => fAdd z (fNeg (st.t (m + 1)))) hloop
          rw [fAdd_comm (st.t (m + 1)), fAdd_assoc, fAdd_right_neg, fAdd_zero] at this
          exact this
        have hg_pos : fLt (fZero : F) (ofQ g) := ofQ_pos (decide_eq_true hg)
        have hdiv := congrArg (fMul (fInv (ofQ g))) hgt
        rw [← fMul_assoc, fInv_mul_cancel (Ne.symm (fNe_of_lt hg_pos)), fOne_mul] at hdiv
        rw [hdiv]
        rw [mmPoly_succ_succ]
        simp only [evalPoly_trim, evalPoly_scale, evalPoly_add, evalPoly_sumPolyBounded, ofQ_divPos, ofQ_one]
        have hinv_eq : fDiv (fOne : F) (ofQ g) = fInv (ofQ g) := by
          unfold fDiv; exact fOne_mul _
        rw [hinv_eq]
        congr 1
        congr 1
        · have hsum_eq : ∀ r ≤ m + 1,
              sumF (fun k => fMul (st.t k) (st.t (m - k))) r =
              sumF (fun k => if hk : k < m + 1 then evalPoly (PolyQ.mul (mmPoly g hg k) (mmPoly g hg (m - k))) (st.t 1) else fZero) r := by
            intro r hr
            induction r with
            | zero => rfl
            | succ q ihq =>
              have hq : q < m + 1 := by omega
              simp only [sumF, ihq (by omega), hq, ↓reduceDIte, evalPoly_mul]
              congr 1
              rw [ih q (by omega), ih (m - q) (by omega)]
          exact hsum_eq (m + 1) (Nat.le_refl _)
        · -- -t(m+1)
          rw [ih (m + 1) (by omega), ofQ_ofInt]
          show fNeg (evalPoly (mmPoly g hg (m + 1)) (st.t 1)) = fMul (fNeg (ofNatF 1)) _
          rw [show (ofNatF 1 : F) = fOne from fZero_add fOne, fNeg_mul, fOne_mul]

theorem mm_bounds_0_1 {g : Q} (hg : 0 < g.num) (st : MatrixModelPlanarState F g) :
    fLe fZero (st.t 1) ∧ fLe (st.t 1) fOne := by
  refine ⟨hankel_t1_nonneg st.hankel_odd_psd, ?_⟩
  -- From loop_eq at m = 1: t 1 + g * t 2 = t 0 * t 0 = 1
  have h1 := st.loop_eq 1 (by omega)
  simp only [sumF, Nat.sub_self, st.norm, fZero_add, fOne_mul] at h1
  have ht2 := hankel_t2_nonneg st.hankel_even_psd
  have hgpos := fLe_of_lt (ofQ_pos (F := F) (decide_eq_true hg))
  have hgt2 : fLe fZero (fMul (ofQ g) (st.t 2)) := fMul_nonneg hgpos ht2
  have hle := fAdd_le_add_left hgt2 (st.t 1)
  rw [fAdd_zero, h1] at hle
  exact hle

theorem dualRow_eval_mm {g : Q} (hg : 0 < g.num) (st : MatrixModelPlanarState F g)
    (off i : Nat) (w vi : Q) (j : Nat) (vs : List Q) :
    evalPoly (dualRowPoly (mmPoly g hg) off i (Q.mul w vi) j vs) (st.t 1) =
    fNeg (fMul (ofQ w) (hankelRow st.t off i (ofQ vi) j (vs.map ofQ))) := by
  induction vs generalizing j with
  | nil => simp [dualRowPoly, evalPoly, hankelRow, fMul_zero, fNeg_zero]
  | cons vj rest ih =>
    simp only [dualRowPoly, List.map_cons, hankelRow, evalPoly_add, evalPoly_scale, ofQ_Q_neg, ofQ_Q_mul]
    rw [ih (j + 1), fLeft_distrib (ofQ w), fNeg_add]
    congr 1
    rw [mm_moment_eq hg st (i + j + off), fNeg_mul, fMul_assoc (ofQ w), fMul_assoc (ofQ w)]

theorem dualQuad_eval_mm {g : Q} (hg : 0 < g.num) (st : MatrixModelPlanarState F g)
    (off : Nat) (w : Q) (allV : List Q) (i : Nat) (vs : List Q) :
    evalPoly (dualQuadPolyAux (mmPoly g hg) off w allV i vs) (st.t 1) =
    fNeg (fMul (ofQ w) (hankelQuadAux st.t off (allV.map ofQ) i (vs.map ofQ))) := by
  induction vs generalizing i with
  | nil => simp [dualQuadPolyAux, evalPoly, hankelQuadAux, fMul_zero, fNeg_zero]
  | cons vi rest ih =>
    simp only [dualQuadPolyAux, List.map_cons, hankelQuadAux, evalPoly_add]
    rw [dualRow_eval_mm hg st off i w vi 0 allV, ih (i + 1), fLeft_distrib (ofQ w), fNeg_add]

theorem dualSum_nonpos_mm {g : Q} (hg : 0 < g.num) (st : MatrixModelPlanarState F g)
    (terms : List DualTermQ) (hw : terms.all (fun t => Q.isPos t.weight) = true) :
    fLe (evalPoly (dualSumPoly (mmPoly g hg) terms) (st.t 1)) fZero := by
  induction terms with
  | nil => simp [dualSumPoly, evalPoly]; exact fLe_refl fZero
  | cons t rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hw
    simp only [dualSumPoly, evalPoly_add]
    rw [dualQuad_eval_mm hg st (if t.isEven then 0 else 1) t.weight t.vec 0 t.vec]
    have hpsd : fLe fZero (hankelQuad st.t (if t.isEven then 0 else 1) (t.vec.map ofQ)) := by
      cases t.isEven
      · exact st.hankel_odd_psd (t.vec.map ofQ)
      · exact st.hankel_even_psd (t.vec.map ofQ)
    have hterm := fNeg_nonpos_of_nonneg (fMul_nonneg (fLe_of_lt (ofQ_pos hw.1)) hpsd)
    have hsum := fAdd_le_add hterm (ih hw.2)
    rw [fZero_add] at hsum; exact hsum

theorem mm_subinterval_contradiction {g : Q} (hg : 0 < g.num)
    (st : MatrixModelPlanarState F g) (sub : SubintervalCertQ)
    (hchk : checkMMSubinterval g hg sub = true)
    (hlo : fLe (ofQ sub.a) (st.t 1)) (hhi : fLe (st.t 1) (ofQ sub.b)) : False := by
  unfold checkMMSubinterval checkBernsteinPos at hchk
  have h1 := Bool.and_eq_true _ _ |>.mp hchk
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  have h3 := Bool.and_eq_true _ _ |>.mp h1.2
  have h4 := Bool.and_eq_true _ _ |>.mp h3.1
  have hab := h2.1
  have hw := h2.2
  have hne : 0 < (PolyQ.trim (dualSumPoly (mmPoly g hg) sub.terms)).length := of_decide_eq_true h4.1
  have hlen := beq_iff_eq.mp h4.2
  have hpos := h3.2
  have hp : fLt fZero (evalPoly (dualSumPoly (mmPoly g hg) sub.terms) (st.t 1)) :=
    evalPoly_pos_on_interval hab hlo hhi hne hlen hpos
  have hle := dualSum_nonpos_mm hg st sub.terms hw
  exact fNot_le_of_lt hp hle

theorem mm_cover_contradiction {g : Q} (hg : 0 < g.num)
    (st : MatrixModelPlanarState F g) :
    ∀ (subs : List SubintervalCertQ) (start target : Q),
      checkContiguous start target subs = true →
      subs.all (checkMMSubinterval g hg) = true →
      fLe (ofQ start) (st.t 1) → fLe (st.t 1) (ofQ target) → False := by
  intro subs
  induction subs with
  | nil =>
    intro start target hcont
    simp [checkContiguous] at hcont
  | cons sub rest ih =>
    intro start target hcont hall hlo hhi
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases rest with
    | nil =>
      simp only [checkContiguous, Bool.and_eq_true] at hcont
      rw [ofQ_eq hcont.1] at hlo
      rw [← ofQ_eq hcont.2] at hhi
      exact mm_subinterval_contradiction hg st sub hall.1 hlo hhi
    | cons sub2 rest2 =>
      simp only [checkContiguous, Bool.and_eq_true] at hcont
      rw [ofQ_eq hcont.1] at hlo
      rcases fLe_total (st.t 1) (ofQ sub.b) with hle | hge
      · exact mm_subinterval_contradiction hg st sub hall.1 hlo hle
      · exact ih sub.b target hcont.2 hall.2 hge hhi

/-- Main General Soundness Theorem for the 0D Hermitian One-Matrix Model
    V(X) = (1/2) X^2 + (g/4) X^4 in the large-N planar limit:
    If `checkMMCert cert = true`, then EVERY MatrixModelPlanarState over ANY OrderedField F (e.g. ℝ)
    satisfies strict two-sided bounds `ofQ cert.t2_lb < st.t 1 ∧ st.t 1 < ofQ cert.t2_ub`. -/
theorem mm_cert_sound (cert : MMCertQ) (hchk : checkMMCert cert = true)
    (st : MatrixModelPlanarState F cert.g) :
    fLt (ofQ cert.t2_lb) (st.t 1) ∧ fLt (st.t 1) (ofQ cert.t2_ub) := by
  unfold checkMMCert at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hcontL⟩, hallL⟩, hcontU⟩, hallU⟩
  have ⟨ht1_ge0, ht1_le1⟩ := mm_bounds_0_1 cert.hg st
  rw [← ofQ_zero] at ht1_ge0
  rw [← ofQ_one] at ht1_le1
  constructor
  · apply fLt_of_not_le
    intro hle
    exact mm_cover_contradiction cert.hg st cert.lower_subintervals 0 cert.t2_lb hcontL hallL ht1_ge0 hle
  · apply fLt_of_not_le
    intro hge
    exact mm_cover_contradiction cert.hg st cert.upper_subintervals cert.t2_ub 1 hcontU hallU hge ht1_le1

end Soundness

end BootstrapSOS
