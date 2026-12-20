import Statements
import Certificates

/-!
# Proofs.lean — Pure-Kernel Lean 4 Proofs of All 15 `nlin.PS` Certified Energy Bounds

Zero `sorry`, zero `native_decide`, zero custom axioms, zero Mathlib.
Uses a single unified exact polynomial reflection engine (`evalSparse3` + `poly3EqCheck`)
to bridge exact integer SOS identities (checked by kernel reduction `by decide`) to all 15
universal lattice energy lower-bound theorems in `Statements.lean` over any `OrderedCommRing R`.
-/

namespace NlinPsSos

open OrderedCommRing

-- ============================================================================
-- Section 1: Elementary `OrderedCommRing` Algebra & Sum Lemmas
-- ============================================================================

section RingLemmas

variable {R : Type} [OrderedCommRing R]

private theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

private theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

private theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

private theorem neg_add_cancel (a : R) : add (neg a) a = zero := by
  rw [add_comm, add_neg_cancel]

private theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

private theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

private theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

private theorem neg_eq_of_add_eq_zero {a b : R} (h : add a b = zero) : b = neg a := by
  have h1 : add a b = add a (neg a) := by rw [h, add_neg_cancel]
  exact add_left_cancel h1

private theorem neg_zero : neg (zero : R) = zero :=
  (neg_eq_of_add_eq_zero (zero_add zero)).symm

private theorem neg_neg (a : R) : neg (neg a) = a :=
  (neg_eq_of_add_eq_zero (neg_add_cancel a)).symm

private theorem neg_add (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b, add_comm b (neg a), add_assoc (neg a), add_neg_cancel,
      add_zero, add_neg_cancel]

private theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg_cancel, mul_zero]

private theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

private theorem sub_self (a : R) : sub a a = zero := add_neg_cancel a

private theorem sub_zero (a : R) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

private theorem add_sub_cancel (a b : R) : sub (add a b) b = a := by
  unfold sub; rw [add_assoc, add_neg_cancel, add_zero]

private theorem sub_add_cancel (a b : R) : add (sub a b) b = a := by
  unfold sub; rw [add_assoc, neg_add_cancel, add_zero]

private theorem add_le_add_right {a b : R} (c : R) (h : le a b) : le (add a c) (add b c) := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left a b c h

private theorem add_nonneg {a b : R} (ha : le zero a) (hb : le zero b) : le zero (add a b) := by
  have h1 : le (add a zero) (add a b) := add_le_add_left zero b a hb
  rw [add_zero] at h1
  exact le_trans zero a (add a b) ha h1

private theorem le_of_sub_nonneg {a b : R} (h : le zero (sub b a)) : le a b := by
  have h1 : le (add zero a) (add (sub b a) a) := add_le_add_right a h
  rw [zero_add, sub_add_cancel] at h1
  exact h1

private theorem ofNat_zero : (ofNat 0 : R) = zero := rfl
private theorem ofNat_succ (n : Nat) : (ofNat (n + 1) : R) = add (ofNat n) one := rfl
private theorem ofNat_one : (ofNat 1 : R) = one := zero_add one

private theorem ofNat_add (m n : Nat) : (ofNat (m + n) : R) = add (ofNat m) (ofNat n) := by
  induction n with
  | zero => simp [ofNat_zero, add_zero]
  | succ k ih => rw [Nat.add_succ, ofNat_succ, ih, ofNat_succ, add_assoc]

private theorem ofNat_mul (m n : Nat) : (ofNat (m * n) : R) = mul (ofNat m) (ofNat n) := by
  induction n with
  | zero => simp [ofNat_zero, mul_zero]
  | succ k ih => rw [Nat.mul_succ, ofNat_add, ih, ofNat_succ, left_distrib, mul_one]

private theorem ofNat_nonneg (n : Nat) : le (zero : R) (ofNat n) := by
  induction n with
  | zero => exact le_refl zero
  | succ k ih => exact add_nonneg ih zero_le_one

private theorem ofInt_ofNat (n : Nat) : (ofInt (Int.ofNat n) : R) = ofNat n := rfl
private theorem ofInt_zero : (ofInt 0 : R) = zero := rfl
private theorem ofInt_one : (ofInt 1 : R) = one := ofNat_one
private theorem ofInt_neg_one : (ofInt (-1) : R) = neg one := by
  show neg (ofNat 1) = neg one
  rw [ofNat_one]

private theorem ofInt_neg (k : Int) : (ofInt (-k) : R) = neg (ofInt k) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero.symm
    | succ m => rfl
  | negSucc m =>
    show (ofNat (m + 1) : R) = neg (neg (ofNat (m + 1)))
    exact (neg_neg _).symm

private theorem ofInt_add (a b : Int) : (ofInt (a + b) : R) = add (ofInt a) (ofInt b) := by
  have hnat_sub : ∀ m n : Nat, (ofInt ((m : Int) - (n : Int)) : R) = sub (ofNat m) (ofNat n) := by
    intro m n
    by_cases h : n ≤ m
    · have hk : (m - n) + n = m := Nat.sub_add_cancel h
      have heq : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
      rw [heq]
      show (ofNat (m - n) : R) = sub (ofNat m) (ofNat n)
      have hsub : sub (ofNat ((m - n) + n) : R) (ofNat n) = ofNat (m - n) := by
        rw [ofNat_add, add_sub_cancel]
      rw [hk] at hsub
      exact hsub.symm
    · have hgt : m < n := Nat.lt_of_not_le h
      have hk : (n - m) + m = n := Nat.sub_add_cancel (Nat.le_of_lt hgt)
      have heq : (m : Int) - (n : Int) = -((n - m : Nat) : Int) := by omega
      rw [heq, ofInt_neg]
      show neg (ofNat (n - m) : R) = sub (ofNat m) (ofNat n)
      have hsub : sub (ofNat m : R) (ofNat ((n - m) + m)) = neg (ofNat (n - m)) := by
        unfold sub
        rw [ofNat_add, neg_add, add_comm (neg (ofNat (n - m))), ← add_assoc, add_neg_cancel, zero_add]
      rw [hk] at hsub
      exact hsub.symm
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      show (ofNat (m + n) : R) = add (ofNat m) (ofNat n)
      exact ofNat_add m n
    | negSucc n =>
      have heq : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [heq, hnat_sub]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [heq, hnat_sub, add_comm]; rfl
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = -(((m + 1) + (n + 1) : Nat) : Int) := by
        simp only [Int.negSucc_eq]; omega
      rw [heq, ofInt_neg]
      show neg (ofNat ((m + 1) + (n + 1)) : R) = add (neg (ofNat (m + 1))) (neg (ofNat (n + 1)))
      rw [ofNat_add, neg_add]

private theorem ofInt_mul (a b : Int) : (ofInt (a * b) : R) = mul (ofInt a) (ofInt b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_mul m n
    | negSucc n =>
      have heq : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) :=
        Int.ofNat_mul_negSucc m n
      rw [heq, ofInt_neg, ofInt_ofNat, ofNat_mul, ← mul_neg]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) :=
        Int.negSucc_mul_ofNat m n
      rw [heq, ofInt_neg, ofInt_ofNat, ofNat_mul, ← neg_mul]; rfl
    | negSucc n =>
      have heq : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) :=
        Int.negSucc_mul_negSucc m n
      rw [heq, ofInt_ofNat, ofNat_mul]
      show mul (ofNat (m + 1)) (ofNat (n + 1)) = mul (neg (ofNat (m + 1))) (neg (ofNat (n + 1)))
      rw [neg_mul, mul_neg, neg_neg]

private theorem pow_add (x : R) (a b : Nat) : pow x (a + b) = mul (pow x a) (pow x b) := by
  induction b with
  | zero => simp [pow, mul_one]
  | succ k ih => rw [Nat.add_succ, pow, ih, pow, mul_assoc]

private theorem pow_zero (x : R) : pow x 0 = one := rfl
private theorem pow_one (x : R) : pow x 1 = x := one_mul x

private theorem pow_one_val (k : Nat) : pow (one : R) k = one := by
  induction k with
  | zero => rfl
  | succ m ih => rw [pow, ih, mul_one]

private theorem neg_one_sq : mul (neg (one : R)) (neg one) = one := by
  rw [neg_mul, mul_neg, neg_neg, one_mul]

private theorem pow_neg_one_odd (k : Nat) : pow (neg (one : R)) (2 * k + 1) = neg one := by
  induction k with
  | zero => exact pow_one (neg one)
  | succ m ih =>
    have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [heq, pow_add, ih]
    show mul (neg one) (mul (mul one (neg one)) (neg one)) = neg one
    rw [one_mul, neg_one_sq, mul_one]

private theorem sumNat_zero (f : Nat → R) : sumNat 0 f = zero := rfl
private theorem sumNat_succ (n : Nat) (f : Nat → R) : sumNat (n + 1) f = add (sumNat n f) (f n) := rfl

private theorem sumNat_congr {n : Nat} {f g : Nat → R} (h : ∀ k, k < n → f k = g k) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumNat_succ, sumNat_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private theorem sumNat_add (n : Nat) (f g : Nat → R) :
    sumNat n (fun k => add (f k) (g k)) = add (sumNat n f) (sumNat n g) := by
  induction n with
  | zero => exact (zero_add zero).symm
  | succ m ih =>
    rw [sumNat_succ, sumNat_succ, sumNat_succ, ih]
    rw [add_assoc, ← add_assoc (sumNat m g), add_comm (sumNat m g) (f m), add_assoc (f m), ← add_assoc]

private theorem sumNat_sub (n : Nat) (f g : Nat → R) :
    sumNat n (fun k => sub (f k) (g k)) = sub (sumNat n f) (sumNat n g) := by
  induction n with
  | zero => exact (sub_self zero).symm
  | succ m ih =>
    rw [sumNat_succ, sumNat_succ, sumNat_succ, ih]
    unfold sub
    rw [neg_add, add_assoc, ← add_assoc (neg (sumNat m g)), add_comm (neg (sumNat m g)) (f m),
        add_assoc (f m), ← add_assoc]

private theorem sumNat_mul_left (n : Nat) (c : R) (f : Nat → R) :
    sumNat n (fun k => mul c (f k)) = mul c (sumNat n f) := by
  induction n with
  | zero => exact (mul_zero c).symm
  | succ m ih => rw [sumNat_succ, sumNat_succ, ih, left_distrib]

private theorem sumNat_const (n : Nat) (c : R) : sumNat n (fun _ => c) = mul c (ofNat n) := by
  induction n with
  | zero => exact (mul_zero c).symm
  | succ m ih => rw [sumNat_succ, ih, ofNat_succ, left_distrib, mul_one]

private theorem sumNat_nonneg (n : Nat) (f : Nat → R) (h : ∀ k, k < n → le zero (f k)) :
    le zero (sumNat n f) := by
  induction n with
  | zero => exact le_refl zero
  | succ m ih =>
    rw [sumNat_succ]
    exact add_nonneg (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))

private theorem sumNat_swap (m n : Nat) (f : Nat → Nat → R) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
    sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumNat_zero]
    rw [sumNat_const, zero_mul]
  | succ k ih =>
    rw [sumNat_succ, ih, ← sumNat_add]
    apply sumNat_congr
    intro j _
    rw [sumNat_succ]

private theorem sumNat_shift (n : Nat) (f : Nat → R) :
    sumNat (n + 1) f = add (f 0) (sumNat n (fun k => f (k + 1))) := by
  induction n with
  | zero => simp [sumNat_succ, sumNat_zero, zero_add, add_zero]
  | succ m ih =>
    rw [sumNat_succ, ih, sumNat_succ, add_assoc]

private theorem sumNat_telescope (n : Nat) (g : Nat → R) :
    sumNat n (fun k => sub (g (k + 1)) (g k)) = sub (g n) (g 0) := by
  induction n with
  | zero => exact (sub_self (g 0)).symm
  | succ m ih =>
    rw [sumNat_succ, ih]
    unfold sub
    rw [add_comm (add (g m) (neg (g 0))), add_assoc, ← add_assoc (neg (g m)),
        neg_add_cancel, zero_add]

private theorem sumNat_telescope_rev (n : Nat) (g : Nat → R) :
    sumNat n (fun k => sub (g k) (g (k + 1))) = sub (g 0) (g n) := by
  induction n with
  | zero => exact (sub_self (g 0)).symm
  | succ m ih =>
    rw [sumNat_succ, ih]
    unfold sub
    rw [add_assoc, ← add_assoc (neg (g m)), neg_add_cancel, zero_add]

private theorem sumNat_periodic_zero (N : Nat) (hN : 0 < N) (f : Fin N → R) :
    sumNat N (fun j => sub (f ⟨(j + 1) % N, Nat.mod_lt _ hN⟩) (f ⟨j % N, Nat.mod_lt _ hN⟩)) = zero := by
  let g : Nat → R := fun k => f ⟨k % N, Nat.mod_lt _ hN⟩
  have h1 := sumNat_telescope N g
  have h2 : g N = g 0 := by simp [g]
  rw [h2, sub_self] at h1
  exact h1

private theorem sumNat_periodic_zero_prev (N : Nat) (hN : 0 < N) (f : Fin N → R) :
    sumNat N (fun j => sub (f ⟨(j + N - 1) % N, Nat.mod_lt _ hN⟩) (f ⟨j % N, Nat.mod_lt _ hN⟩)) = zero := by
  let g : Nat → R := fun k => f ⟨(k + N - 1) % N, Nat.mod_lt _ hN⟩
  have hcongr : sumNat N (fun j => sub (f ⟨(j + N - 1) % N, Nat.mod_lt _ hN⟩) (f ⟨j % N, Nat.mod_lt _ hN⟩)) =
      sumNat N (fun j => sub (g j) (g (j + 1))) := by
    apply sumNat_congr
    intro j _
    have hidx : (j + 1 + N - 1) % N = j % N := by
      have : j + 1 + N - 1 = j + N := by omega
      rw [this, Nat.add_mod_right]
    simp only [g, hidx]
  rw [hcongr, sumNat_telescope_rev]
  have h0N : g N = g 0 := by
    have h1 : (N + N - 1) % N = (0 + N - 1) % N := by
      have : N + N - 1 = (N - 1) + N := by omega
      rw [this, Nat.add_mod_right]; simp
    simp only [g, h1]
  rw [h0N, sub_self]

private theorem nat_cancel_ofNat {n : Nat} (hn : 0 < n) {a b : R}
    (h : le (mul (ofNat n) a) (mul (ofNat n) b)) : le a b := by
  have hrec : ∀ k : Nat, (ofNat k : R) = Nat.rec zero (fun _ acc => add acc one) k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih => exact congrArg (fun x => add x one) ih
  rw [hrec n] at h
  exact nat_cancel_le n hn a b h

private theorem ofNat_ofInt_nonneg (n : Nat) (x : R) (hx : le zero x) :
    le zero (mul (ofInt (Int.ofNat n)) x) :=
  mul_nonneg (ofNat n) x (ofNat_nonneg n) hx

-- ============================================================================
-- Section 2: Unified Exact Polynomial Reflection Engine (3-Variable Degree ≤ 4)
-- ============================================================================

abbrev Poly3Sparse := List ((Nat × Nat × Nat) × Int)

def evalMono3 (x y z : R) (m : Nat × Nat × Nat) : R :=
  mul (mul (pow x m.1) (pow y m.2.1)) (pow z m.2.2)

def evalSparse3 (x y z : R) : Poly3Sparse → R
  | [] => zero
  | (m, c) :: rest => add (mul (ofInt c) (evalMono3 x y z m)) (evalSparse3 x y z rest)

def scaleSparse3 (k : Int) : Poly3Sparse → Poly3Sparse
  | [] => []
  | (m, c) :: rest => (m, k * c) :: scaleSparse3 k rest

def mulTermSparse3 (m1 : Nat × Nat × Nat) (c1 : Int) : Poly3Sparse → Poly3Sparse
  | [] => []
  | (m2, c2) :: rest =>
    ((m1.1 + m2.1, m1.2.1 + m2.2.1, m1.2.2 + m2.2.2), c1 * c2) :: mulTermSparse3 m1 c1 rest

def mulSparse3 : Poly3Sparse → Poly3Sparse → Poly3Sparse
  | [], _ => []
  | (m1, c1) :: rest, q => mulTermSparse3 m1 c1 q ++ mulSparse3 rest q

private theorem evalMono3_add (x y z : R) (m1 m2 : Nat × Nat × Nat) :
    evalMono3 x y z (m1.1 + m2.1, m1.2.1 + m2.2.1, m1.2.2 + m2.2.2) =
    mul (evalMono3 x y z m1) (evalMono3 x y z m2) := by
  unfold evalMono3
  rw [pow_add, pow_add, pow_add]
  rw [mul_assoc (pow x m1.1), ← mul_assoc (pow x m2.1), mul_comm (pow x m2.1) (pow y m1.2.1),
      mul_assoc (pow y m1.2.1), ← mul_assoc (pow x m1.1)]
  rw [mul_assoc (mul (pow x m1.1) (pow y m1.2.1)), ← mul_assoc (mul (pow x m2.1) (pow y m2.2.1)),
      mul_comm (mul (pow x m2.1) (pow y m2.2.1)) (pow z m1.2.2),
      mul_assoc (pow z m1.2.2), ← mul_assoc (mul (pow x m1.1) (pow y m1.2.1))]

private theorem evalSparse3_append (x y z : R) (p q : Poly3Sparse) :
    evalSparse3 x y z (p ++ q) = add (evalSparse3 x y z p) (evalSparse3 x y z q) := by
  induction p with
  | nil => exact (zero_add _).symm
  | cons hd tl ih => simp only [List.cons_append, evalSparse3, ih, add_assoc]

private theorem evalSparse3_scale (x y z : R) (k : Int) (p : Poly3Sparse) :
    evalSparse3 x y z (scaleSparse3 k p) = mul (ofInt k) (evalSparse3 x y z p) := by
  induction p with
  | nil => exact (mul_zero _).symm
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [scaleSparse3, evalSparse3]
    rw [ih, ofInt_mul, mul_assoc, left_distrib]

private theorem evalSparse3_mulTerm (x y z : R) (m1 : Nat × Nat × Nat) (c1 : Int) (q : Poly3Sparse) :
    evalSparse3 x y z (mulTermSparse3 m1 c1 q) =
    mul (mul (ofInt c1) (evalMono3 x y z m1)) (evalSparse3 x y z q) := by
  induction q with
  | nil => exact (mul_zero _).symm
  | cons hd2 tl2 ih2 =>
    rcases hd2 with ⟨m2, c2⟩
    simp only [mulTermSparse3, evalSparse3]
    rw [ih2, left_distrib]
    congr 1
    rw [ofInt_mul, evalMono3_add]
    rw [mul_assoc (ofInt c1), ← mul_assoc (ofInt c2), mul_comm (ofInt c2) (evalMono3 x y z m1),
        mul_assoc (evalMono3 x y z m1), ← mul_assoc (ofInt c1)]

private theorem evalSparse3_mul (x y z : R) (p q : Poly3Sparse) :
    evalSparse3 x y z (mulSparse3 p q) = mul (evalSparse3 x y z p) (evalSparse3 x y z q) := by
  induction p with
  | nil => exact (zero_mul _).symm
  | cons hd tl ih =>
    rcases hd with ⟨m1, c1⟩
    simp only [mulSparse3, evalSparse3_append, evalSparse3]
    rw [evalSparse3_mulTerm, ih, right_distrib]

def coeffOf3 (m : Nat × Nat × Nat) : Poly3Sparse → Int
  | [] => 0
  | (m', c) :: rest => (if m' == m then c else 0) + coeffOf3 m rest

def removeMono3 (m : Nat × Nat × Nat) : Poly3Sparse → Poly3Sparse
  | [] => []
  | (m', c) :: rest => if m' == m then removeMono3 m rest else (m', c) :: removeMono3 m rest

private theorem evalSparse3_split_mono (x y z : R) (m : Nat × Nat × Nat) (p : Poly3Sparse) :
    evalSparse3 x y z p =
    add (mul (ofInt (coeffOf3 m p)) (evalMono3 x y z m)) (evalSparse3 x y z (removeMono3 m p)) := by
  induction p with
  | nil =>
    simp only [coeffOf3, removeMono3, evalSparse3]
    show zero = add (mul zero (evalMono3 x y z m)) zero
    rw [zero_mul, zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨m', c⟩
    simp only [evalSparse3, coeffOf3, removeMono3]
    cases heq : (m' == m) with
    | true =>
      have hmeq : m' = m := by cases m'; cases m; simp_all
      simp only [↓reduceIte, hmeq, ih, ofInt_add, right_distrib, add_assoc]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, evalSparse3, ih]
      rw [← add_assoc, add_comm (mul (ofInt c) (evalMono3 x y z m')), add_assoc]

private theorem coeffOf3_remove_ne {m m0 : Nat × Nat × Nat} (hne : m ≠ m0) (p : Poly3Sparse) :
    coeffOf3 m (removeMono3 m0 p) = coeffOf3 m p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨m', c⟩
    simp only [removeMono3, coeffOf3]
    cases h0 : (m' == m0) with
    | true =>
      have hm' : m' = m0 := by cases m'; cases m0; simp_all
      have hmne : (m' == m) = false := by
        rw [hm']
        exact beq_false_of_ne (Ne.symm hne)
      simp only [↓reduceIte, hmne, Bool.false_eq_true, Int.zero_add, ih]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, coeffOf3, ih]

private theorem coeffOf3_remove_eq (m : Nat × Nat × Nat) (p : Poly3Sparse) :
    coeffOf3 m (removeMono3 m p) = 0 := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨m', c⟩
    simp only [removeMono3]
    cases h0 : (m' == m) with
    | true => simp only [↓reduceIte]; exact ih
    | false => simp only [Bool.false_eq_true, ↓reduceIte, coeffOf3, h0, Int.zero_add]; exact ih

private theorem evalSparse3_eq_zero_of_all_removed (x y z : R) (basis : List (Nat × Nat × Nat)) :
    ∀ p : Poly3Sparse,
      (p.all (fun (m, _) => basis.contains m)) = true →
      (basis.all (fun m => coeffOf3 m p == 0)) = true →
      evalSparse3 x y z p = zero := by
  induction basis with
  | nil =>
    intro p hall _
    cases p with
    | nil => rfl
    | cons hd _ => simp at hall
  | cons b bs ih =>
    intro p hall hzero
    rw [evalSparse3_split_mono x y z b p]
    have hb0 : coeffOf3 b p = 0 := by
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hzero
      exact hzero.1
    rw [hb0]
    show add (mul zero (evalMono3 x y z b)) (evalSparse3 x y z (removeMono3 b p)) = zero
    rw [zero_mul, zero_add]
    apply ih (removeMono3 b p)
    · clear ih hzero hb0
      induction p with
      | nil => rfl
      | cons hd tl iht =>
        rcases hd with ⟨m', c⟩
        simp only [List.all_cons, Bool.and_eq_true] at hall
        simp only [removeMono3]
        cases h0 : (m' == b) with
        | true => simp only [↓reduceIte]; exact iht hall.2
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.all_cons, Bool.and_eq_true]
          refine ⟨?_, iht hall.2⟩
          have hmem := hall.1
          simp only [List.contains_cons, Bool.or_eq_true] at hmem
          cases hmem with
          | inl h =>
            have : (m' == b) = true := by cases m'; cases b; simp_all
            rw [this] at h0; cases h0
          | inr h => exact h
    · simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hzero
      have hbs := hzero.2
      rw [List.all_eq_true] at hbs ⊢
      intro m hm
      have hm0 := hbs m hm
      simp only [beq_iff_eq] at hm0 ⊢
      by_cases hmb : m = b
      · subst hmb; exact coeffOf3_remove_eq m p
      · rw [coeffOf3_remove_ne hmb, hm0]

def monos3Deg4 : List (Nat × Nat × Nat) :=
  [ (0,0,0),
    (1,0,0), (0,1,0), (0,0,1),
    (2,0,0), (1,1,0), (1,0,1), (0,2,0), (0,1,1), (0,0,2),
    (3,0,0), (2,1,0), (2,0,1), (1,2,0), (1,1,1), (1,0,2), (0,3,0), (0,2,1), (0,1,2), (0,0,3),
    (4,0,0), (3,1,0), (3,0,1), (2,2,0), (2,1,1), (2,0,2), (1,3,0), (1,2,1), (1,1,2), (1,0,3),
    (0,4,0), (0,3,1), (0,2,2), (0,1,3), (0,0,4) ]

/-- Fast canonical normalizer into the 35-monomial basis (eliminates duplicate terms before checking). -/
def coeffOf3Acc (m : Nat × Nat × Nat) : Poly3Sparse → Int → Int
  | [], acc => acc
  | (m', c) :: rest, acc => coeffOf3Acc m rest (if m' == m then acc + c else acc)

private theorem coeffOf3Acc_eq (m : Nat × Nat × Nat) (p : Poly3Sparse) (acc : Int) :
    coeffOf3Acc m p acc = acc + coeffOf3 m p := by
  induction p generalizing acc with
  | nil => simp [coeffOf3Acc, coeffOf3]
  | cons hd tl ih =>
    rcases hd with ⟨m', c⟩
    simp only [coeffOf3Acc, coeffOf3]
    cases h : (m' == m) with
    | true => simp only [↓reduceIte, ih]; omega
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ih]; omega

private theorem coeffOf3_append (m : Nat × Nat × Nat) (p q : Poly3Sparse) :
    coeffOf3 m (p ++ q) = coeffOf3 m p + coeffOf3 m q := by
  induction p with
  | nil => simp [coeffOf3]
  | cons hd tl ih =>
    rcases hd with ⟨m', c⟩
    simp only [List.cons_append, coeffOf3, ih]; omega

private theorem coeffOf3_scale (m : Nat × Nat × Nat) (k : Int) (p : Poly3Sparse) :
    coeffOf3 m (scaleSparse3 k p) = k * coeffOf3 m p := by
  induction p with
  | nil => simp [scaleSparse3, coeffOf3]
  | cons hd tl ih =>
    rcases hd with ⟨m', c⟩
    simp only [scaleSparse3, coeffOf3, ih]
    cases h : (m' == m) with
    | true => simp only [↓reduceIte, Int.mul_add]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]

def poly3Deg2ToSparse (p : Poly3Deg2) : Poly3Sparse :=
  ([ ((0,0,0), p.c0), ((1,0,0), p.c1), ((0,1,0), p.c2), ((0,0,1), p.c3),
     ((2,0,0), p.c4), ((1,1,0), p.c5), ((1,0,1), p.c6), ((0,2,0), p.c7),
     ((0,1,1), p.c8), ((0,0,2), p.c9) ]).filter (fun (_, c) => c != 0)

def sos3ToSparse : List (Nat × Poly3Deg2) → Poly3Sparse
  | [] => []
  | (w, p) :: rest =>
    let ps := poly3Deg2ToSparse p
    scaleSparse3 (Int.ofNat w) (mulSparse3 ps ps) ++ sos3ToSparse rest

private theorem evalSparse3_sos_nonneg (x y z : R) (terms : List (Nat × Poly3Deg2)) :
    le zero (evalSparse3 x y z (sos3ToSparse terms)) := by
  induction terms with
  | nil => exact le_refl zero
  | cons hd tl ih =>
    rcases hd with ⟨w, p⟩
    simp only [sos3ToSparse, evalSparse3_append, evalSparse3_scale, evalSparse3_mul]
    apply add_nonneg _ ih
    exact ofNat_ofInt_nonneg w _ (sq_nonneg _)

/-- Tail-recursive O(10)-depth coefficient evaluator for product of two degree-2 polynomials. -/
def coeffOfMulTerm3Acc (m m1 : Nat × Nat × Nat) (c1 : Int) : Poly3Sparse → Int → Int
  | [], acc => acc
  | (m2, c2) :: rest, acc =>
    let acc' := if (m1.1 + m2.1, m1.2.1 + m2.2.1, m1.2.2 + m2.2.2) == m then acc + c1 * c2 else acc
    coeffOfMulTerm3Acc m m1 c1 rest acc'

private theorem coeffOfMulTerm3Acc_eq (m m1 : Nat × Nat × Nat) (c1 : Int) (q : Poly3Sparse) (acc : Int) :
    coeffOfMulTerm3Acc m m1 c1 q acc = acc + coeffOf3 m (mulTermSparse3 m1 c1 q) := by
  induction q generalizing acc with
  | nil => simp [coeffOfMulTerm3Acc, mulTermSparse3, coeffOf3]
  | cons hd tl ih =>
    rcases hd with ⟨m2, c2⟩
    simp only [coeffOfMulTerm3Acc, mulTermSparse3, coeffOf3]
    cases h : ((m1.1 + m2.1, m1.2.1 + m2.2.1, m1.2.2 + m2.2.2) == m) with
    | true => simp only [↓reduceIte, ih]; omega
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ih]; omega

def coeffOfMul3Acc (m : Nat × Nat × Nat) : Poly3Sparse → Poly3Sparse → Int → Int
  | [], _, acc => acc
  | (m1, c1) :: rest, q, acc => coeffOfMul3Acc m rest q (coeffOfMulTerm3Acc m m1 c1 q acc)

private theorem coeffOfMul3Acc_eq (m : Nat × Nat × Nat) (p q : Poly3Sparse) (acc : Int) :
    coeffOfMul3Acc m p q acc = acc + coeffOf3 m (mulSparse3 p q) := by
  induction p generalizing acc with
  | nil => simp [coeffOfMul3Acc, mulSparse3, coeffOf3]
  | cons hd tl ih =>
    rcases hd with ⟨m1, c1⟩
    simp only [coeffOfMul3Acc, mulSparse3, coeffOf3_append, ih, coeffOfMulTerm3Acc_eq]
    omega

/-- Fast O(10)-depth coefficient evaluator for SOS terms (zero intermediate product lists in kernel). -/
def coeffOfSos3 (m : Nat × Nat × Nat) : List (Nat × Poly3Deg2) → Int
  | [] => 0
  | (w, p) :: rest =>
    let ps := poly3Deg2ToSparse p
    Int.ofNat w * coeffOfMul3Acc m ps ps 0 + coeffOfSos3 m rest

private theorem coeffOfSos3_eq (m : Nat × Nat × Nat) (terms : List (Nat × Poly3Deg2)) :
    coeffOfSos3 m terms = coeffOf3 m (sos3ToSparse terms) := by
  induction terms with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, p⟩
    simp only [coeffOfSos3, sos3ToSparse, coeffOf3_append, coeffOf3_scale, coeffOfMul3Acc_eq, Int.zero_add, ih]

private theorem all_in_basis_append {p q : Poly3Sparse}
    (hp : p.all (fun (m, _) => monos3Deg4.contains m) = true)
    (hq : q.all (fun (m, _) => monos3Deg4.contains m) = true) :
    (p ++ q).all (fun (m, _) => monos3Deg4.contains m) = true := by
  rw [List.all_append, hp, hq]; rfl

private theorem all_in_basis_scale (k : Int) {p : Poly3Sparse}
    (hp : p.all (fun (m, _) => monos3Deg4.contains m) = true) :
    (scaleSparse3 k p).all (fun (m, _) => monos3Deg4.contains m) = true := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [scaleSparse3, List.all_cons, Bool.and_eq_true]
    exact ⟨hp.1, ih hp.2⟩

private theorem deg2_in_deg4 (p : Poly3Deg2) :
    (mulSparse3 (poly3Deg2ToSparse p) (poly3Deg2ToSparse p)).all
      (fun (m, _) => monos3Deg4.contains m) = true := by
  have hdeg : ∀ (q : Poly3Sparse),
      (∀ t ∈ q, t.1.1 + t.1.2.1 + t.1.2.2 ≤ 2) →
      ∀ (r : Poly3Sparse),
      (∀ t ∈ r, t.1.1 + t.1.2.1 + t.1.2.2 ≤ 2) →
      (mulSparse3 q r).all (fun (m, _) => monos3Deg4.contains m) = true := by
    have hmem4 : ∀ a b c : Nat, a + b + c ≤ 4 → monos3Deg4.contains (a, b, c) = true := by
      intro a b c h
      match a with
      | 0 | 1 | 2 | 3 | 4 =>
        match b with
        | 0 | 1 | 2 | 3 | 4 =>
          match c with
          | 0 | 1 | 2 | 3 | 4 => first | rfl | omega
          | _ + 5 => omega
        | _ + 5 => omega
      | _ + 5 => omega
    intro q hq r hr
    induction q with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨m1, c1⟩
      simp only [mulSparse3]
      apply all_in_basis_append
      · have hm1 : m1.1 + m1.2.1 + m1.2.2 ≤ 2 := hq (m1, c1) (by simp)
        clear ih hq
        induction r with
        | nil => rfl
        | cons hd2 tl2 ih2 =>
          rcases hd2 with ⟨m2, c2⟩
          have hm2 : m2.1 + m2.2.1 + m2.2.2 ≤ 2 := hr (m2, c2) (by simp)
          simp only [mulTermSparse3, List.all_cons, Bool.and_eq_true]
          refine ⟨hmem4 _ _ _ (by omega), ih2 (fun t ht => hr t (by simp [ht]))⟩
      · exact ih (fun t ht => hq t (by simp [ht]))
  have hle2 : ∀ t ∈ poly3Deg2ToSparse p, t.1.1 + t.1.2.1 + t.1.2.2 ≤ 2 := by
    intro t ht
    unfold poly3Deg2ToSparse at ht
    simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact hdeg _ hle2 _ hle2

private theorem sos3_in_deg4 (terms : List (Nat × Poly3Deg2)) :
    (sos3ToSparse terms).all (fun (m, _) => monos3Deg4.contains m) = true := by
  induction terms with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, p⟩
    simp only [sos3ToSparse]
    exact all_in_basis_append (all_in_basis_scale _ (deg2_in_deg4 p)) ih

def poly3SosEqCheck (lhs : Poly3Sparse) (terms : List (Nat × Poly3Deg2)) : Bool :=
  lhs.all (fun (m, _) => monos3Deg4.contains m) &&
  monos3Deg4.all (fun m => coeffOf3 m lhs == coeffOfSos3 m terms)

private theorem evalSparse3_eq_sos_of_check (x y z : R) (lhs : Poly3Sparse) (terms : List (Nat × Poly3Deg2))
    (h : poly3SosEqCheck lhs terms = true) :
    evalSparse3 x y z lhs = evalSparse3 x y z (sos3ToSparse terms) := by
  unfold poly3SosEqCheck at h
  simp only [Bool.and_eq_true] at h
  have hall : (lhs ++ scaleSparse3 (-1) (sos3ToSparse terms)).all
      (fun (m, _) => monos3Deg4.contains m) = true :=
    all_in_basis_append h.1 (all_in_basis_scale (-1) (sos3_in_deg4 terms))
  have hzero : monos3Deg4.all
      (fun m => coeffOf3 m (lhs ++ scaleSparse3 (-1) (sos3ToSparse terms)) == 0) = true := by
    have h2 := h.2
    rw [List.all_eq_true] at h2 ⊢
    intro m hm
    have heq := h2 m hm
    simp only [beq_iff_eq] at heq ⊢
    rw [coeffOf3_append, coeffOf3_scale, ← coeffOfSos3_eq, heq]
    omega
  have hz := evalSparse3_eq_zero_of_all_removed x y z monos3Deg4 _ hall hzero
  rw [evalSparse3_append, evalSparse3_scale, ofInt_neg_one, neg_mul, one_mul] at hz
  have h2 := congrArg (fun t => add t (evalSparse3 x y z (sos3ToSparse terms))) hz
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h2
  exact h2

-- ============================================================================
-- Section 3: Model 1A (1D Discrete Swift–Hohenberg) Bridge Theorem
-- ============================================================================

def tMonos14 : List (Nat × Nat) :=
  [ (0,1), (1,0),
    (0,2), (1,1), (2,0),
    (0,3), (1,2), (2,1), (3,0),
    (0,4), (1,3), (2,2), (3,1), (4,0) ]

def evalT2 (tCoeffs : List Int) (a b : R) : R :=
  let rec go : List (Nat × Nat) → List Int → R
    | [], _ => zero
    | _, [] => zero
    | (i, j) :: ms, c :: cs => add (mul (ofInt c) (mul (pow a i) (pow b j))) (go ms cs)
  go tMonos14 tCoeffs

def tDiffSparse (tCoeffs : List Int) : Poly3Sparse :=
  let rec go : List (Nat × Nat) → List Int → Poly3Sparse
    | [], _ => []
    | _, [] => []
    | (i, j) :: ms, c :: cs => ((i, j, 0), c) :: ((0, i, j), -c) :: go ms cs
  go tMonos14 tCoeffs

private theorem evalSparse3_tDiff (tCoeffs : List Int) (x y z : R) :
    evalSparse3 x y z (tDiffSparse tCoeffs) = sub (evalT2 tCoeffs x y) (evalT2 tCoeffs y z) := by
  unfold tDiffSparse evalT2
  suffices ∀ (ms : List (Nat × Nat)) (cs : List Int),
      evalSparse3 x y z (tDiffSparse.go ms cs) = sub (evalT2.go x y ms cs) (evalT2.go y z ms cs) from
    this tMonos14 tCoeffs
  intro ms
  induction ms with
  | nil => intro cs; exact (sub_self zero).symm
  | cons hd tl ih =>
    intro cs
    cases cs with
    | nil => exact (sub_self zero).symm
    | cons c cs' =>
      rcases hd with ⟨i, j⟩
      simp only [tDiffSparse.go, evalT2.go, evalSparse3]
      rw [ih cs']
      unfold evalMono3 sub
      dsimp only
      rw [pow_zero, mul_one, pow_zero, one_mul, ofInt_neg, neg_mul, neg_add]
      rw [add_assoc, ← add_assoc (neg (mul (ofInt c) (mul (pow y i) (pow z j)))),
          add_comm (neg (mul (ofInt c) (mul (pow y i) (pow z j)))) (evalT2.go x y tl cs'),
          add_assoc (evalT2.go x y tl cs'), ← add_assoc]

def sh1dLocalSparse (r_num r_den : Int) : Poly3Sparse :=
  let s : Poly3Sparse := [((1,0,0), 1), ((0,1,0), 1), ((0,0,1), 1)]
  scaleSparse3 (6 * r_den) (mulSparse3 s s) ++
  [ ((0,2,0), -6 * r_num), ((0,3,0), -4 * r_den), ((0,4,0), 3 * r_den) ]

private theorem evalSparse3_sh1dLocal (r_num r_den : Int) (x y z : R) :
    evalSparse3 x y z (sh1dLocalSparse r_num r_den) = sh1dLocal r_num r_den x y z := by
  unfold sh1dLocalSparse sh1dLocal
  rw [evalSparse3_append, evalSparse3_scale, evalSparse3_mul]
  have hs : evalSparse3 x y z [((1,0,0), 1), ((0,1,0), 1), ((0,0,1), 1)] = add (add x y) z := by
    simp only [evalSparse3, evalMono3, pow_zero, pow_one, mul_one, one_mul, add_zero, ofInt_one]
    rw [add_assoc]
  rw [hs]
  simp only [evalSparse3, evalMono3, pow_zero, mul_one, one_mul, add_zero]
  rw [← add_assoc, ← add_assoc]

def sh1dCertValid (c : SH1DCert) : Bool :=
  (0 < c.scale) &&
  let lhs := scaleSparse3 (Int.ofNat c.scale)
    (scaleSparse3 c.e_den (sh1dLocalSparse c.r_num c.r_den) ++ [((0,0,0), -(12 * c.r_den * c.e_num))])
    ++ scaleSparse3 (-1) (tDiffSparse c.tCoeffs)
  poly3SosEqCheck lhs c.sosTerms

private theorem sh1d_of_cert (c : SH1DCert) (hvalid : sh1dCertValid c = true) :
    SH1DBoundStmt c.r_num c.r_den c.e_num c.e_den := by
  unfold sh1dCertValid at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  rcases hvalid with ⟨hscale_pos, hpoly⟩
  intro R _ N hN u
  have hpt : ∀ j : Nat,
      let jm : Fin N := ⟨(j + N - 1) % N, Nat.mod_lt _ hN⟩
      let jc : Fin N := ⟨j % N, Nat.mod_lt _ hN⟩
      let jp : Fin N := ⟨(j + 1) % N, Nat.mod_lt _ hN⟩
      le zero (sub
        (mul (ofNat c.scale) (sub (mul (ofInt c.e_den) (sh1dLocal c.r_num c.r_den (u jm) (u jc) (u jp)))
                                  (ofInt (12 * c.r_den * c.e_num))))
        (sub (evalT2 c.tCoeffs (u jm) (u jc)) (evalT2 c.tCoeffs (u jc) (u jp)))) := by
    intro j
    let jm : Fin N := ⟨(j + N - 1) % N, Nat.mod_lt _ hN⟩
    let jc : Fin N := ⟨j % N, Nat.mod_lt _ hN⟩
    let jp : Fin N := ⟨(j + 1) % N, Nat.mod_lt _ hN⟩
    have heq := evalSparse3_eq_sos_of_check (u jm) (u jc) (u jp) _ _ hpoly
    rw [evalSparse3_append, evalSparse3_scale, evalSparse3_append, evalSparse3_scale,
        evalSparse3_sh1dLocal, evalSparse3_scale, evalSparse3_tDiff] at heq
    simp only [evalSparse3, evalMono3, pow_zero, mul_one, add_zero] at heq
    rw [ofInt_neg_one, neg_mul, one_mul, ofInt_neg, ofInt_ofNat] at heq
    have hnn := evalSparse3_sos_nonneg (u jm) (u jc) (u jp) c.sosTerms
    rw [← heq] at hnn
    exact hnn
  have hsum := sumNat_nonneg N _ (fun j _ => hpt j)
  rw [sumNat_sub, sumNat_mul_left, sumNat_sub, sumNat_mul_left, sumNat_const] at hsum
  have htel : sumNat N (fun j =>
      sub (evalT2 c.tCoeffs (u ⟨(j + N - 1) % N, Nat.mod_lt _ hN⟩) (u ⟨j % N, Nat.mod_lt _ hN⟩))
          (evalT2 c.tCoeffs (u ⟨j % N, Nat.mod_lt _ hN⟩) (u ⟨(j + 1) % N, Nat.mod_lt _ hN⟩))) = zero := by
    let g : Nat → R := fun k =>
      evalT2 c.tCoeffs (u ⟨(k + N - 1) % N, Nat.mod_lt _ hN⟩) (u ⟨k % N, Nat.mod_lt _ hN⟩)
    have hcongr : sumNat N (fun j =>
        sub (evalT2 c.tCoeffs (u ⟨(j + N - 1) % N, Nat.mod_lt _ hN⟩) (u ⟨j % N, Nat.mod_lt _ hN⟩))
            (evalT2 c.tCoeffs (u ⟨j % N, Nat.mod_lt _ hN⟩) (u ⟨(j + 1) % N, Nat.mod_lt _ hN⟩))) =
        sumNat N (fun j => sub (g j) (g (j + 1))) := by
      apply sumNat_congr
      intro j _
      have hidx : (j + 1 + N - 1) % N = j % N := by
        have : j + 1 + N - 1 = j + N := by omega
        rw [this, Nat.add_mod_right]
      simp only [g, hidx]
    rw [hcongr, sumNat_telescope_rev]
    have h0N : g N = g 0 := by
      have h1 : (N + N - 1) % N = (0 + N - 1) % N := by
        have : N + N - 1 = (N - 1) + N := by omega
        rw [this, Nat.add_mod_right]; simp
      have h2 : N % N = 0 % N := by simp
      simp only [g, h1, h2]
    rw [h0N, sub_self]
  rw [htel, sub_zero] at hsum
  unfold sh1dTotal
  have hscaled : le (mul (ofNat c.scale) (mul (ofInt (12 * c.r_den * c.e_num)) (ofNat N)))
                    (mul (ofNat c.scale) (mul (ofInt c.e_den) (sh1dTotal N hN c.r_num c.r_den u))) := by
    apply le_of_sub_nonneg
    unfold sub
    rw [← mul_neg, ← left_distrib]
    exact hsum
  exact nat_cancel_ofNat hscale_pos hscaled

-- ============================================================================
-- Section 4: Model 1B (2D Discrete Swift–Hohenberg) Bridge Theorem
-- ============================================================================

def sh2dCertToSos3 (c : SH2DCert) : List (Nat × Poly3Deg2) :=
  let leadW : Nat := (Int.ofNat c.scale * 12 * c.r_den * c.e_den).toNat
  let leadP : Poly3Deg2 := { c0 := c.lam_num, c1 := c.lam_den, c2 := 0, c3 := 0,
                             c4 := 0, c5 := 0, c6 := 0, c7 := 0, c8 := 0, c9 := 0 }
  (leadW, leadP) :: c.sosTerms.map (fun (w, p) =>
    (w, { c0 := p.c0, c1 := 0, c2 := p.c1, c3 := 0,
          c4 := 0, c5 := 0, c6 := 0, c7 := p.c2, c8 := 0, c9 := 0 }))

def sh2dLhsSparse (c : SH2DCert) : Poly3Sparse :=
  let M : Int := Int.ofNat c.scale * (2 * c.lam_den * c.lam_den)
  let sh2d_su : Poly3Sparse :=
    [ ((2,0,0), 6 * c.r_den), ((0,2,0), -6 * c.r_num), ((0,3,0), -4 * c.r_den), ((0,4,0), 3 * c.r_den) ]
  scaleSparse3 M (scaleSparse3 c.e_den sh2d_su ++ [((0,0,0), -(12 * c.r_den * c.e_num))]) ++
  scaleSparse3 (Int.ofNat c.scale * 24 * c.r_den * c.e_den * c.lam_num * c.lam_den)
    [((1,0,0), 1), ((0,1,0), -4)]

def sh2dCertValid (c : SH2DCert) : Bool :=
  (0 < c.scale) && (0 < c.r_den) && (0 < c.e_den) && (0 < c.lam_den) &&
  poly3SosEqCheck (sh2dLhsSparse c) (sh2dCertToSos3 c)

private theorem sh2d_of_cert (c : SH2DCert) (hvalid : sh2dCertValid c = true) :
    SH2DBoundStmt c.r_num c.r_den c.e_num c.e_den := by
  unfold sh2dCertValid at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  rcases hvalid with ⟨⟨⟨⟨hscale_pos, _hr_pos⟩, _he_pos⟩, hlam_pos⟩, hpoly⟩
  intro R _ Nx Ny hNx hNy u
  let ldNat : Nat := c.lam_den.toNat
  have hld_eq : Int.ofNat ldNat = c.lam_den := Int.toNat_of_nonneg (by omega)
  let M : Nat := c.scale * (2 * ldNat * ldNat)
  have hM_pos : 0 < M := by
    have hld_pos : 0 < ldNat := by omega
    exact Nat.mul_pos hscale_pos (Nat.mul_pos (Nat.mul_pos (by omega) hld_pos) hld_pos)
  have hM_int : Int.ofNat M = Int.ofNat c.scale * (2 * c.lam_den * c.lam_den) := by
    simp only [M]
    rw [← hld_eq]
    rfl
  let K : Int := Int.ofNat c.scale * 24 * c.r_den * c.e_den * c.lam_num * c.lam_den
  have hpt : ∀ (uc ue uw un us : R),
      let s := add (add ue uw) (add un us)
      le zero (add
        (mul (ofNat M) (sub (mul (ofInt c.e_den) (sh2dLocal c.r_num c.r_den uc ue uw un us))
                            (ofInt (12 * c.r_den * c.e_num))))
        (mul (ofInt K) (sub s (mul (ofInt 4) uc)))) := by
    intro uc ue uw un us
    let s := add (add ue uw) (add un us)
    have heq := evalSparse3_eq_sos_of_check s uc (zero : R) _ _ hpoly
    have hnn := evalSparse3_sos_nonneg s uc (zero : R) (sh2dCertToSos3 c)
    rw [← heq] at hnn
    unfold sh2dLhsSparse at hnn
    rw [evalSparse3_append, evalSparse3_scale, evalSparse3_append, evalSparse3_scale, evalSparse3_scale] at hnn
    rw [← hM_int, ofInt_ofNat] at hnn
    have hsu : evalSparse3 s uc (zero : R)
        [((2,0,0), 6 * c.r_den), ((0,2,0), -6 * c.r_num), ((0,3,0), -4 * c.r_den), ((0,4,0), 3 * c.r_den)] =
        sh2dLocal c.r_num c.r_den uc ue uw un us := by
      unfold sh2dLocal
      simp only [evalSparse3, evalMono3, pow_zero, mul_one, one_mul, add_zero]
      have hs2 : pow s 2 = mul s s := by show mul (mul one s) s = mul s s; rw [one_mul]
      rw [hs2, ← add_assoc, ← add_assoc]
    have hlap : evalSparse3 s uc (zero : R) [((1,0,0), 1), ((0,1,0), -4)] = sub s (mul (ofInt 4) uc) := by
      simp only [evalSparse3, evalMono3, pow_zero, pow_one, mul_one, one_mul, add_zero, ofInt_one, ofInt_neg, neg_mul]
      rfl
    have hconst : evalSparse3 s uc (zero : R) [((0,0,0), -(12 * c.r_den * c.e_num))] =
        neg (ofInt (12 * c.r_den * c.e_num)) := by
      simp only [evalSparse3, evalMono3, pow_zero, mul_one, add_zero, ofInt_neg]
    rw [hsu, hlap, hconst] at hnn
    exact hnn
  have hsum : le zero (sumNat Nx (fun i => sumNat Ny (fun j =>
      let ic : Fin Nx := ⟨i % Nx, Nat.mod_lt _ hNx⟩
      let ie : Fin Nx := ⟨(i + 1) % Nx, Nat.mod_lt _ hNx⟩
      let iw : Fin Nx := ⟨(i + Nx - 1) % Nx, Nat.mod_lt _ hNx⟩
      let jc : Fin Ny := ⟨j % Ny, Nat.mod_lt _ hNy⟩
      let jn : Fin Ny := ⟨(j + 1) % Ny, Nat.mod_lt _ hNy⟩
      let js : Fin Ny := ⟨(j + Ny - 1) % Ny, Nat.mod_lt _ hNy⟩
      add (mul (ofNat M) (sub (mul (ofInt c.e_den) (sh2dLocal c.r_num c.r_den (u ic jc) (u ie jc) (u iw jc) (u ic jn) (u ic js)))
                              (ofInt (12 * c.r_den * c.e_num))))
          (mul (ofInt K) (sub (add (add (u ie jc) (u iw jc)) (add (u ic jn) (u ic js)))
                              (mul (ofInt 4) (u ic jc))))))) := by
    apply sumNat_nonneg
    intro i _
    apply sumNat_nonneg
    intro j _
    exact hpt _ _ _ _ _
  have hlap_zero : sumNat Nx (fun i => sumNat Ny (fun j =>
      let ic : Fin Nx := ⟨i % Nx, Nat.mod_lt _ hNx⟩
      let ie : Fin Nx := ⟨(i + 1) % Nx, Nat.mod_lt _ hNx⟩
      let iw : Fin Nx := ⟨(i + Nx - 1) % Nx, Nat.mod_lt _ hNx⟩
      let jc : Fin Ny := ⟨j % Ny, Nat.mod_lt _ hNy⟩
      let jn : Fin Ny := ⟨(j + 1) % Ny, Nat.mod_lt _ hNy⟩
      let js : Fin Ny := ⟨(j + Ny - 1) % Ny, Nat.mod_lt _ hNy⟩
      sub (add (add (u ie jc) (u iw jc)) (add (u ic jn) (u ic js)))
          (mul (ofInt 4) (u ic jc)))) = zero := by
    have h4 : ∀ a b d e x : R,
        sub (add (add a b) (add d e)) (mul (ofInt 4) x) =
        add (add (sub a x) (sub b x)) (add (sub d x) (sub e x)) := by
      intro a b d e x
      have h4x : mul (ofInt 4) x = add (add x x) (add x x) := by
        show mul (add (add (add (add zero one) one) one) one) x = add (add x x) (add x x)
        rw [zero_add, right_distrib, right_distrib, right_distrib, one_mul, add_assoc]
      have swap2 : ∀ p q r s : R, add (add p q) (add r s) = add (add p r) (add q s) := by
        intro p q r s
        rw [add_assoc, ← add_assoc q r, add_comm q r, add_assoc r q, ← add_assoc]
      unfold sub
      rw [h4x, neg_add, neg_add]
      rw [swap2 (add a b) (add d e) (add (neg x) (neg x)) (add (neg x) (neg x))]
      rw [swap2 a b (neg x) (neg x), swap2 d e (neg x) (neg x)]
    have hrew : sumNat Nx (fun i => sumNat Ny (fun j =>
        sub (add (add (u ⟨(i + 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                      (u ⟨(i + Nx - 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))
                 (add (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + 1) % Ny, Nat.mod_lt _ hNy⟩)
                      (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + Ny - 1) % Ny, Nat.mod_lt _ hNy⟩)))
            (mul (ofInt 4) (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)))) =
        add (add
              (sumNat Ny (fun j => sumNat Nx (fun i =>
                sub (u ⟨(i + 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                    (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))))
              (sumNat Ny (fun j => sumNat Nx (fun i =>
                sub (u ⟨(i + Nx - 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                    (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)))))
            (add
              (sumNat Nx (fun i => sumNat Ny (fun j =>
                sub (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + 1) % Ny, Nat.mod_lt _ hNy⟩)
                    (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))))
              (sumNat Nx (fun i => sumNat Ny (fun j =>
                sub (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + Ny - 1) % Ny, Nat.mod_lt _ hNy⟩)
                    (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))))) := by
      have h1 : ∀ i, sumNat Ny (fun j =>
          sub (add (add (u ⟨(i + 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                        (u ⟨(i + Nx - 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))
                   (add (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + 1) % Ny, Nat.mod_lt _ hNy⟩)
                        (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + Ny - 1) % Ny, Nat.mod_lt _ hNy⟩)))
              (mul (ofInt 4) (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))) =
          add (add
                (sumNat Ny (fun j => sub (u ⟨(i + 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                                         (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)))
                (sumNat Ny (fun j => sub (u ⟨(i + Nx - 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                                         (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))))
              (add
                (sumNat Ny (fun j => sub (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + 1) % Ny, Nat.mod_lt _ hNy⟩)
                                         (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)))
                (sumNat Ny (fun j => sub (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + Ny - 1) % Ny, Nat.mod_lt _ hNy⟩)
                                         (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)))) := by
        intro i
        rw [← sumNat_add, ← sumNat_add, ← sumNat_add]
        apply sumNat_congr
        intro j _
        exact h4 _ _ _ _ _
      rw [sumNat_congr (fun i _ => h1 i), sumNat_add, sumNat_add, sumNat_add]
      rw [sumNat_swap Nx Ny (fun i j => sub (u ⟨(i + 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                                           (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))]
      rw [sumNat_swap Nx Ny (fun i j => sub (u ⟨(i + Nx - 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                                           (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))]
    rw [hrew]
    have hz1 : sumNat Ny (fun j => sumNat Nx (fun i =>
        sub (u ⟨(i + 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
            (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))) = zero := by
      rw [sumNat_congr (fun j _ => sumNat_periodic_zero Nx hNx (fun i => u i ⟨j % Ny, Nat.mod_lt _ hNy⟩)),
          sumNat_const, zero_mul]
    have hz2 : sumNat Ny (fun j => sumNat Nx (fun i =>
        sub (u ⟨(i + Nx - 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
            (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))) = zero := by
      rw [sumNat_congr (fun j _ => sumNat_periodic_zero_prev Nx hNx (fun i => u i ⟨j % Ny, Nat.mod_lt _ hNy⟩)),
          sumNat_const, zero_mul]
    have hz3 : sumNat Nx (fun i => sumNat Ny (fun j =>
        sub (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + 1) % Ny, Nat.mod_lt _ hNy⟩)
            (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))) = zero := by
      rw [sumNat_congr (fun i _ => sumNat_periodic_zero Ny hNy (fun j => u ⟨i % Nx, Nat.mod_lt _ hNx⟩ j)),
          sumNat_const, zero_mul]
    have hz4 : sumNat Nx (fun i => sumNat Ny (fun j =>
        sub (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + Ny - 1) % Ny, Nat.mod_lt _ hNy⟩)
            (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))) = zero := by
      rw [sumNat_congr (fun i _ => sumNat_periodic_zero_prev Ny hNy (fun j => u ⟨i % Nx, Nat.mod_lt _ hNx⟩ j)),
          sumNat_const, zero_mul]
    rw [hz1, hz2, hz3, hz4, zero_add, zero_add]
  have hsum_rew :
      sumNat Nx (fun i => sumNat Ny (fun j =>
        add (mul (ofNat M) (sub (mul (ofInt c.e_den)
              (sh2dLocal c.r_num c.r_den
                (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                (u ⟨(i + 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                (u ⟨(i + Nx - 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + 1) % Ny, Nat.mod_lt _ hNy⟩)
                (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + Ny - 1) % Ny, Nat.mod_lt _ hNy⟩)))
              (ofInt (12 * c.r_den * c.e_num))))
            (mul (ofInt K) (sub (add (add (u ⟨(i + 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                                          (u ⟨(i + Nx - 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))
                                     (add (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + 1) % Ny, Nat.mod_lt _ hNy⟩)
                                          (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + Ny - 1) % Ny, Nat.mod_lt _ hNy⟩)))
                                (mul (ofInt 4) (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)))))) =
      mul (ofNat M) (sub (mul (ofInt c.e_den) (sh2dTotal Nx Ny hNx hNy c.r_num c.r_den u))
                         (mul (ofInt (12 * c.r_den * c.e_num)) (mul (ofNat Nx) (ofNat Ny)))) := by
    have hinner : ∀ i, sumNat Ny (fun j =>
        add (mul (ofNat M) (sub (mul (ofInt c.e_den)
              (sh2dLocal c.r_num c.r_den
                (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                (u ⟨(i + 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                (u ⟨(i + Nx - 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + 1) % Ny, Nat.mod_lt _ hNy⟩)
                (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + Ny - 1) % Ny, Nat.mod_lt _ hNy⟩)))
              (ofInt (12 * c.r_den * c.e_num))))
            (mul (ofInt K) (sub (add (add (u ⟨(i + 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                                          (u ⟨(i + Nx - 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))
                                     (add (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + 1) % Ny, Nat.mod_lt _ hNy⟩)
                                          (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + Ny - 1) % Ny, Nat.mod_lt _ hNy⟩)))
                                (mul (ofInt 4) (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))))) =
        add (mul (ofNat M) (sub (mul (ofInt c.e_den) (sumNat Ny (fun j =>
              sh2dLocal c.r_num c.r_den
                (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                (u ⟨(i + 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                (u ⟨(i + Nx - 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + 1) % Ny, Nat.mod_lt _ hNy⟩)
                (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + Ny - 1) % Ny, Nat.mod_lt _ hNy⟩))))
              (mul (ofInt (12 * c.r_den * c.e_num)) (ofNat Ny))))
            (mul (ofInt K) (sumNat Ny (fun j =>
              sub (add (add (u ⟨(i + 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩)
                            (u ⟨(i + Nx - 1) % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))
                       (add (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + 1) % Ny, Nat.mod_lt _ hNy⟩)
                            (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨(j + Ny - 1) % Ny, Nat.mod_lt _ hNy⟩)))
                  (mul (ofInt 4) (u ⟨i % Nx, Nat.mod_lt _ hNx⟩ ⟨j % Ny, Nat.mod_lt _ hNy⟩))))) := by
      intro i
      rw [sumNat_add, sumNat_mul_left, sumNat_sub, sumNat_mul_left, sumNat_const, sumNat_mul_left]
    rw [sumNat_congr (fun i _ => hinner i), sumNat_add, sumNat_mul_left, sumNat_sub,
        sumNat_mul_left, sumNat_const, sumNat_mul_left, hlap_zero, mul_zero, add_zero]
    unfold sh2dTotal
    rw [mul_assoc (ofInt (12 * c.r_den * c.e_num)), mul_comm (ofNat Ny) (ofNat Nx)]
  rw [hsum_rew] at hsum
  have hscaled : le (mul (ofNat M) (mul (ofInt (12 * c.r_den * c.e_num)) (mul (ofNat Nx) (ofNat Ny))))
                    (mul (ofNat M) (mul (ofInt c.e_den) (sh2dTotal Nx Ny hNx hNy c.r_num c.r_den u))) := by
    apply le_of_sub_nonneg
    unfold sub
    rw [← mul_neg, ← left_distrib]
    exact hsum
  exact nat_cancel_ofNat hM_pos hscaled

-- ============================================================================
-- Section 5: Model 2 (Discrete φ⁴ Kink / Polynomial Frenkel–Kontorova) Bridge
-- ============================================================================

def kinkLocal (k_num k_den : Int) (x y z : R) : R :=
  let d1 := sub y x
  let d2 := sub z y
  let vx := sub (pow x 2) one
  let vy := sub (pow y 2) one
  let vz := sub (pow z 2) one
  add (add (mul (ofInt (3 * k_num)) (mul d1 d1))
           (mul (ofInt (3 * k_num)) (mul d2 d2)))
      (add (add (mul (ofInt k_den) (mul vx vx))
                (mul (ofInt k_den) (mul vy vy)))
           (mul (ofInt k_den) (mul vz vz)))

def kinkLocalSparse (k_num k_den : Int) : Poly3Sparse :=
  let d1 : Poly3Sparse := [((0,1,0), 1), ((1,0,0), -1)]
  let d2 : Poly3Sparse := [((0,0,1), 1), ((0,1,0), -1)]
  let vx : Poly3Sparse := [((2,0,0), 1), ((0,0,0), -1)]
  let vy : Poly3Sparse := [((0,2,0), 1), ((0,0,0), -1)]
  let vz : Poly3Sparse := [((0,0,2), 1), ((0,0,0), -1)]
  scaleSparse3 (3 * k_num) (mulSparse3 d1 d1) ++
  scaleSparse3 (3 * k_num) (mulSparse3 d2 d2) ++
  scaleSparse3 k_den (mulSparse3 vx vx) ++
  scaleSparse3 k_den (mulSparse3 vy vy) ++
  scaleSparse3 k_den (mulSparse3 vz vz)

private theorem evalSparse3_kinkLocal (k_num k_den : Int) (x y z : R) :
    evalSparse3 x y z (kinkLocalSparse k_num k_den) = kinkLocal k_num k_den x y z := by
  unfold kinkLocalSparse kinkLocal
  simp only [evalSparse3_append, evalSparse3_scale, evalSparse3_mul]
  have hd1 : evalSparse3 x y z [((0,1,0), 1), ((1,0,0), -1)] = sub y x := by
    simp only [evalSparse3, evalMono3, pow_zero, pow_one, mul_one, one_mul, add_zero, ofInt_one, ofInt_neg_one, neg_mul]
    rfl
  have hd2 : evalSparse3 x y z [((0,0,1), 1), ((0,1,0), -1)] = sub z y := by
    simp only [evalSparse3, evalMono3, pow_zero, pow_one, mul_one, one_mul, add_zero, ofInt_one, ofInt_neg_one, neg_mul]
    rfl
  have hvx : evalSparse3 x y z [((2,0,0), 1), ((0,0,0), -1)] = sub (pow x 2) one := by
    simp only [evalSparse3, evalMono3, pow_zero, mul_one, add_zero, ofInt_one, ofInt_neg_one, one_mul]
    rfl
  have hvy : evalSparse3 x y z [((0,2,0), 1), ((0,0,0), -1)] = sub (pow y 2) one := by
    simp only [evalSparse3, evalMono3, pow_zero, mul_one, one_mul, add_zero, ofInt_one, ofInt_neg_one]
    rfl
  have hvz : evalSparse3 x y z [((0,0,2), 1), ((0,0,0), -1)] = sub (pow z 2) one := by
    simp only [evalSparse3, evalMono3, pow_zero, mul_one, one_mul, add_zero, ofInt_one, ofInt_neg_one]
    rfl
  rw [hd1, hd2, hvx, hvy, hvz, add_assoc (add _ _), add_assoc (add _ _), ← add_assoc (mul (ofInt k_den) _)]

def evalW (c : KinkCert) (a b : R) : R :=
  add (add (add (mul (ofInt c.w10) a) (mul (ofInt c.w01) b))
           (add (mul (ofInt c.w30) (pow a 3)) (mul (ofInt c.w21) (mul (pow a 2) b))))
      (add (mul (ofInt c.w12) (mul a (pow b 2))) (mul (ofInt c.w03) (pow b 3)))

def wDiffSparse (c : KinkCert) : Poly3Sparse :=
  [ ((0,1,0), c.w10), ((1,0,0), -c.w10),
    ((0,0,1), c.w01), ((0,1,0), -c.w01),
    ((0,3,0), c.w30), ((3,0,0), -c.w30),
    ((0,2,1), c.w21), ((2,1,0), -c.w21),
    ((0,1,2), c.w12), ((1,2,0), -c.w12),
    ((0,0,3), c.w03), ((0,3,0), -c.w03) ]

private theorem evalSparse3_wDiff (c : KinkCert) (x y z : R) :
    evalSparse3 x y z (wDiffSparse c) = sub (evalW c y z) (evalW c x y) := by
  unfold wDiffSparse evalW sub
  simp only [evalSparse3, evalMono3, pow_zero, pow_one, mul_one, one_mul, add_zero, ofInt_neg, neg_mul, neg_add]
  have h12 : ∀ a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : R,
      add a1 (add b1 (add a2 (add b2 (add a3 (add b3 (add a4 (add b4 (add a5 (add b5 (add a6 b6)))))))))) =
      add (add (add (add a1 a2) (add a3 a4)) (add a5 a6))
          (add (add (add b1 b2) (add b3 b4)) (add b5 b6)) := by
    intro a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
    have swap2 : ∀ p q r s : R, add (add p q) (add r s) = add (add p r) (add q s) := by
      intro p q r s
      rw [add_assoc, ← add_assoc q r, add_comm q r, add_assoc r q, ← add_assoc]
    have hstep : ∀ u v w : R, add u (add v w) = add (add u v) w := fun u v w => (add_assoc u v w).symm
    rw [hstep a1 b1, hstep a2 b2, hstep a3 b3, hstep a4 b4, hstep a5 b5]
    rw [swap2 a5 b5 a6 b6]
    rw [swap2 a4 b4 (add a5 a6) (add b5 b6)]
    rw [swap2 a3 b3 (add a4 (add a5 a6)) (add b4 (add b5 b6))]
    rw [swap2 a2 b2 (add a3 (add a4 (add a5 a6))) (add b3 (add b4 (add b5 b6)))]
    rw [swap2 a1 b1 (add a2 (add a3 (add a4 (add a5 a6)))) (add b2 (add b3 (add b4 (add b5 b6))))]
    congr 1 <;> simp only [add_assoc]
  exact h12 _ _ _ _ _ _ _ _ _ _ _ _

private theorem evalW_one_one (c : KinkCert) :
    evalW c (one : R) one = ofInt (c.w10 + c.w01 + c.w30 + c.w21 + c.w12 + c.w03) := by
  unfold evalW
  simp only [pow_one_val, mul_one, ofInt_add, add_assoc]

private theorem evalW_neg_one_neg_one (c : KinkCert) :
    evalW c (neg (one : R)) (neg one) = neg (ofInt (c.w10 + c.w01 + c.w30 + c.w21 + c.w12 + c.w03)) := by
  unfold evalW
  have hsq : pow (neg (one : R)) 2 = one := by
    show mul (mul one (neg one)) (neg one) = one
    rw [one_mul, neg_one_sq]
  have hcb : pow (neg (one : R)) 3 = neg one := pow_neg_one_odd 1
  rw [hsq, hcb, one_mul, mul_one, mul_neg, mul_neg, mul_neg, mul_neg, mul_neg, mul_neg,
      mul_one, mul_one, mul_one, mul_one, mul_one, mul_one]
  simp only [ofInt_add, neg_add, add_assoc]

private theorem sumNat_kinkLocal_eq_total (L : Nat) (k_num k_den : Int) (u : Nat → R)
    (h0 : u 0 = neg one) (h1 : u 1 = neg one) (hL0 : u L = one) (hL1 : u (L + 1) = one) :
    sumNat L (fun j => kinkLocal k_num k_den (u j) (u (j + 1)) (u (j + 2))) =
    phi4KinkTotal L k_num k_den u := by
  let g : Nat → R := fun j => mul (ofInt (3 * k_num)) (mul (sub (u (j + 1)) (u j)) (sub (u (j + 1)) (u j)))
  let v : Nat → R := fun j => mul (ofInt k_den) (mul (sub (pow (u j) 2) one) (sub (pow (u j) 2) one))
  have hg0 : g 0 = zero := by simp only [g, h0, h1, sub_self, mul_zero]
  have hgL : g L = zero := by simp only [g, hL0, hL1, sub_self, mul_zero]
  have hsq_neg1 : sub (pow (neg (one : R)) 2) one = zero := by
    have hsq : pow (neg (one : R)) 2 = one := by
      show mul (mul one (neg one)) (neg one) = one
      rw [one_mul, neg_one_sq]
    rw [hsq, sub_self]
  have hsq_1 : sub (pow (one : R) 2) one = zero := by rw [pow_one_val, sub_self]
  have hv0 : v 0 = zero := by simp only [v, h0, hsq_neg1, mul_zero]
  have hv1 : v 1 = zero := by simp only [v, h1, hsq_neg1, mul_zero]
  have hvL : v L = zero := by simp only [v, hL0, hsq_1, mul_zero]
  have hvL1 : v (L + 1) = zero := by simp only [v, hL1, hsq_1, mul_zero]
  have hsplit : sumNat L (fun j => kinkLocal k_num k_den (u j) (u (j + 1)) (u (j + 2))) =
      add (add (sumNat L (fun j => g j)) (sumNat L (fun j => g (j + 1))))
          (add (add (sumNat L (fun j => v j)) (sumNat L (fun j => v (j + 1))))
               (sumNat L (fun j => v (j + 2)))) := by
    unfold kinkLocal
    rw [sumNat_add, sumNat_add, sumNat_add, sumNat_add]
  rw [hsplit]
  have hgrad_eq : add (sumNat L g) (sumNat L (fun j => g (j + 1))) =
      sumNat (L + 1) (fun j => mul (ofInt (6 * k_num)) (mul (sub (u (j + 1)) (u j)) (sub (u (j + 1)) (u j)))) := by
    have ha : sumNat (L + 1) g = sumNat L g := by rw [sumNat_succ, hgL, add_zero]
    have hb : sumNat (L + 1) g = sumNat L (fun j => g (j + 1)) := by
      rw [sumNat_shift, hg0, zero_add]
    rw [← ha, ← hb, ← sumNat_add]
    apply sumNat_congr
    intro j _
    simp only [g]
    rw [← right_distrib, ← ofInt_add]
    have h6 : 3 * k_num + 3 * k_num = 6 * k_num := by omega
    rw [h6]
  have hpot_eq : add (add (sumNat L v) (sumNat L (fun j => v (j + 1)))) (sumNat L (fun j => v (j + 2))) =
      sumNat (L + 2) (fun j => mul (ofInt (3 * k_den)) (mul (sub (pow (u j) 2) one) (sub (pow (u j) 2) one))) := by
    have ha : sumNat (L + 2) v = sumNat L v := by
      rw [sumNat_succ, hvL1, add_zero, sumNat_succ, hvL, add_zero]
    have hb : sumNat (L + 2) v = sumNat L (fun j => v (j + 1)) := by
      rw [sumNat_shift, hv0, zero_add, sumNat_succ, hvL1, add_zero]
    have hc : sumNat (L + 2) v = sumNat L (fun j => v (j + 2)) := by
      rw [sumNat_shift, hv0, zero_add, sumNat_shift, hv1, zero_add]
    rw [← ha, ← hb, ← hc, ← sumNat_add, ← sumNat_add]
    apply sumNat_congr
    intro j _
    simp only [v]
    rw [← right_distrib, ← right_distrib, ← ofInt_add, ← ofInt_add]
    have h3 : k_den + k_den + k_den = 3 * k_den := by omega
    rw [h3]
  rw [hgrad_eq, hpot_eq]
  rfl

def kinkCertValid (c : KinkCert) : Bool :=
  (0 < c.scale) &&
  (2 * (c.w10 + c.w01 + c.w30 + c.w21 + c.w12 + c.w03) == Int.ofNat c.scale * (12 * c.k_den * c.e_num)) &&
  let lhs := scaleSparse3 (Int.ofNat c.scale * c.e_den) (kinkLocalSparse c.k_num c.k_den) ++
             scaleSparse3 (-1) (wDiffSparse c)
  poly3SosEqCheck lhs c.sosTerms

private theorem kink_of_cert (c : KinkCert) (hvalid : kinkCertValid c = true) :
    Phi4KinkBoundStmt c.k_num c.k_den c.e_num c.e_den := by
  unfold kinkCertValid at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
  rcases hvalid with ⟨⟨hscale_pos, hboundary⟩, hpoly⟩
  intro R _ L _hL u h0 h1 hL0 hL1
  have hpt : ∀ j : Nat,
      le zero (sub
        (mul (ofNat c.scale) (mul (ofInt c.e_den) (kinkLocal c.k_num c.k_den (u j) (u (j + 1)) (u (j + 2)))))
        (sub (evalW c (u (j + 1)) (u (j + 2))) (evalW c (u j) (u (j + 1))))) := by
    intro j
    have heq := evalSparse3_eq_sos_of_check (u j) (u (j + 1)) (u (j + 2)) _ _ hpoly
    have hnn := evalSparse3_sos_nonneg (u j) (u (j + 1)) (u (j + 2)) c.sosTerms
    rw [← heq] at hnn
    rw [evalSparse3_append, evalSparse3_scale, evalSparse3_kinkLocal, evalSparse3_scale, evalSparse3_wDiff] at hnn
    rw [ofInt_neg_one, neg_mul, one_mul, ofInt_mul, ofInt_ofNat, mul_assoc] at hnn
    exact hnn
  have hsum := sumNat_nonneg L _ (fun j _ => hpt j)
  rw [sumNat_sub, sumNat_mul_left, sumNat_mul_left,
      sumNat_kinkLocal_eq_total L c.k_num c.k_den u h0 h1 hL0 hL1] at hsum
  have htel : sumNat L (fun j => sub (evalW c (u (j + 1)) (u (j + 2))) (evalW c (u j) (u (j + 1)))) =
      mul (ofNat c.scale) (ofInt (12 * c.k_den * c.e_num)) := by
    let g : Nat → R := fun j => evalW c (u j) (u (j + 1))
    have ht := sumNat_telescope L g
    simp only [g, h0, h1, hL0, hL1, evalW_one_one, evalW_neg_one_neg_one] at ht
    rw [ht]
    unfold sub
    rw [neg_neg, ← ofInt_add]
    have h2 : (c.w10 + c.w01 + c.w30 + c.w21 + c.w12 + c.w03) +
              (c.w10 + c.w01 + c.w30 + c.w21 + c.w12 + c.w03) =
              Int.ofNat c.scale * (12 * c.k_den * c.e_num) := by omega
    rw [h2, ofInt_mul, ofInt_ofNat]
  rw [htel] at hsum
  have hscaled : le (mul (ofNat c.scale) (ofInt (12 * c.k_den * c.e_num)))
                    (mul (ofNat c.scale) (mul (ofInt c.e_den) (phi4KinkTotal L c.k_num c.k_den u))) :=
    le_of_sub_nonneg hsum
  exact nat_cancel_ofNat hscale_pos hscaled


-- ============================================================================
-- Section 5B: Model 2B Site-Centered Odd φ⁴ Kink (Peierls–Nabarro Barrier)
-- ============================================================================

private def siteBulkLocal (k_num k_den : Int) (x y : R) : R :=
  let d := sub y x
  let vx := sub (pow x 2) one
  let vy := sub (pow y 2) one
  add (mul (ofInt (12 * k_num)) (mul d d))
      (add (mul (ofInt (3 * k_den)) (mul vx vx))
           (mul (ofInt (3 * k_den)) (mul vy vy)))

private def siteOrigLocal (k_num k_den : Int) (x : R) : R :=
  let vx := sub (pow x 2) one
  add (ofInt (3 * k_den))
      (add (mul (ofInt (12 * k_num)) (mul x x))
           (mul (ofInt (3 * k_den)) (mul vx vx)))

private def siteBulkSparse (k_num k_den : Int) : Poly3Sparse :=
  let d : Poly3Sparse := [((0,1,0), 1), ((1,0,0), -1)]
  let vx : Poly3Sparse := [((2,0,0), 1), ((0,0,0), -1)]
  let vy : Poly3Sparse := [((0,2,0), 1), ((0,0,0), -1)]
  scaleSparse3 (12 * k_num) (mulSparse3 d d) ++
  scaleSparse3 (3 * k_den) (mulSparse3 vx vx) ++
  scaleSparse3 (3 * k_den) (mulSparse3 vy vy)

private def siteOrigSparse (k_num k_den : Int) : Poly3Sparse :=
  let x1 : Poly3Sparse := [((1,0,0), 1)]
  let vx : Poly3Sparse := [((2,0,0), 1), ((0,0,0), -1)]
  [((0,0,0), 3 * k_den)] ++
  scaleSparse3 (12 * k_num) (mulSparse3 x1 x1) ++
  scaleSparse3 (3 * k_den) (mulSparse3 vx vx)

private def evalSiteW (c : SiteKinkCert) (x : R) : R :=
  add (mul (ofInt c.w1) x)
      (add (mul (ofInt c.w2) (pow x 2))
           (add (mul (ofInt c.w3) (pow x 3))
                (mul (ofInt c.w4) (pow x 4))))

private def siteWDiffSparse (c : SiteKinkCert) : Poly3Sparse :=
  [ ((0,1,0), c.w1), ((0,2,0), c.w2), ((0,3,0), c.w3), ((0,4,0), c.w4),
    ((1,0,0), -c.w1), ((2,0,0), -c.w2), ((3,0,0), -c.w3), ((4,0,0), -c.w4) ]

private def siteOrigSubSparse (c : SiteKinkCert) : Poly3Sparse :=
  [ ((0,0,0), c.c0),
    ((1,0,0), c.w1), ((2,0,0), c.w2), ((3,0,0), c.w3), ((4,0,0), c.w4) ]

private theorem evalSparse3_siteBulkLocal (k_num k_den : Int) (x y z : R) :
    evalSparse3 x y z (siteBulkSparse k_num k_den) = siteBulkLocal k_num k_den x y := by
  unfold siteBulkSparse siteBulkLocal
  simp only [evalSparse3_append, evalSparse3_scale, evalSparse3_mul]
  have hd : evalSparse3 x y z [((0,1,0), 1), ((1,0,0), -1)] = sub y x := by
    simp only [evalSparse3, evalMono3, pow, one_mul, mul_one, ofInt_one, ofInt_neg_one, neg_mul, add_zero, sub]
  have hvx : evalSparse3 x y z [((2,0,0), 1), ((0,0,0), -1)] = sub (pow x 2) one := by
    simp only [evalSparse3, evalMono3, pow, one_mul, mul_one, ofInt_one, ofInt_neg_one, add_zero, sub]
  have hvy : evalSparse3 x y z [((0,2,0), 1), ((0,0,0), -1)] = sub (pow y 2) one := by
    simp only [evalSparse3, evalMono3, pow, one_mul, mul_one, ofInt_one, ofInt_neg_one, add_zero, sub]
  rw [hd, hvx, hvy, add_assoc]

private theorem evalSparse3_siteOrigLocal (k_num k_den : Int) (x y z : R) :
    evalSparse3 x y z (siteOrigSparse k_num k_den) = siteOrigLocal k_num k_den x := by
  unfold siteOrigSparse siteOrigLocal
  simp only [evalSparse3_append, evalSparse3_scale, evalSparse3_mul]
  have h0 : evalSparse3 x y z [((0,0,0), 3 * k_den)] = ofInt (3 * k_den) := by
    simp only [evalSparse3, evalMono3, pow, mul_one, add_zero]
  have hx1 : evalSparse3 x y z [((1,0,0), 1)] = x := by
    simp only [evalSparse3, evalMono3, pow, one_mul, mul_one, ofInt_one, add_zero]
  have hvx : evalSparse3 x y z [((2,0,0), 1), ((0,0,0), -1)] = sub (pow x 2) one := by
    simp only [evalSparse3, evalMono3, pow, one_mul, mul_one, ofInt_one, ofInt_neg_one, add_zero, sub]
  rw [h0, hx1, hvx, add_assoc]

private theorem evalSparse3_siteWDiff (c : SiteKinkCert) (x y z : R) :
    evalSparse3 x y z (siteWDiffSparse c) = sub (evalSiteW c y) (evalSiteW c x) := by
  unfold siteWDiffSparse evalSiteW sub
  simp only [evalSparse3, evalMono3, add_zero, ofInt_neg, neg_mul, neg_add]
  have hpow0 : ∀ a : R, pow a 0 = one := fun _ => rfl
  have hpow1 : ∀ a : R, pow a 1 = a := fun a => by show mul one a = a; exact one_mul a
  simp only [hpow0, hpow1, mul_one, one_mul]
  simp only [add_assoc]

private theorem evalSparse3_siteOrigSub (c : SiteKinkCert) (x y z : R) :
    evalSparse3 x y z (siteOrigSubSparse c) = add (ofInt c.c0) (evalSiteW c x) := by
  unfold siteOrigSubSparse evalSiteW
  have hpow0 : ∀ a : R, pow a 0 = one := fun _ => rfl
  have hpow1 : ∀ a : R, pow a 1 = a := fun a => by show mul one a = a; exact one_mul a
  simp only [evalSparse3, evalMono3, hpow0, hpow1, mul_one, add_zero]

private theorem evalSiteW_one (c : SiteKinkCert) :
    evalSiteW c (one : R) = ofInt (c.w1 + c.w2 + c.w3 + c.w4) := by
  unfold evalSiteW
  simp only [pow_one_val, mul_one, ofInt_add, add_assoc]

private theorem add_rearr_5 (A B C D E : R) :
    add (add (add A B) C) (add D (add C E)) =
    add (add (add A D) (add B (add C C))) E := by
  rw [← add_assoc (add (add A B) C) D (add C E)]
  rw [← add_assoc (add (add (add A B) C) D) C E]
  congr 1
  rw [add_assoc (add A B) C D, add_comm C D, ← add_assoc (add A B) D C]
  rw [add_assoc A B D, add_comm B D, ← add_assoc A D B]
  rw [add_assoc (add A D) B C, add_assoc (add A D) (add B C) C, add_assoc B C C]

private theorem sumNat_siteBulk_eq_total
    (M : Nat) (k_num k_den : Int) (u : Nat → R) (h0 : u 0 = zero) :
    add (siteOrigLocal k_num k_den (u 1))
        (sumNat M (fun j => siteBulkLocal k_num k_den (u (j + 1)) (u (j + 2)))) =
    add (phi4SiteTotal (M + 1) k_num k_den u)
        (mul (ofInt (3 * k_den)) (mul (sub (pow (u (M + 1)) 2) one) (sub (pow (u (M + 1)) 2) one))) := by
  induction M with
  | zero =>
    unfold siteOrigLocal phi4SiteTotal
    simp only [Nat.add_sub_cancel, sumNat, zero_add, add_zero, h0, sub_zero]
    rw [← add_assoc, add_comm (ofInt (3 * k_den)) (mul (ofInt (12 * k_num)) (mul (u 1) (u 1)))]
  | succ m ih =>
    rw [sumNat_succ, ← add_assoc, ih]
    unfold phi4SiteTotal siteBulkLocal
    simp only [Nat.add_sub_cancel]
    have h6 : ∀ a : R, add (mul (ofInt (3 * k_den)) a) (mul (ofInt (3 * k_den)) a) =
        mul (ofInt (6 * k_den)) a := by
      intro a
      rw [← right_distrib, ← ofInt_add]
      have : 3 * k_den + 3 * k_den = 6 * k_den := by omega
      rw [this]
    have h1 := add_rearr_5
      (sumNat (m + 1) (fun j => mul (ofInt (12 * k_num)) (mul (sub (u (j + 1)) (u j)) (sub (u (j + 1)) (u j)))))
      (add (ofInt (3 * k_den)) (sumNat m (fun j => mul (ofInt (6 * k_den)) (mul (sub (pow (u (j + 1)) 2) one) (sub (pow (u (j + 1)) 2) one)))))
      (mul (ofInt (3 * k_den)) (mul (sub (pow (u (m + 1)) 2) one) (sub (pow (u (m + 1)) 2) one)))
      (mul (ofInt (12 * k_num)) (mul (sub (u (m + 2)) (u (m + 1))) (sub (u (m + 2)) (u (m + 1)))))
      (mul (ofInt (3 * k_den)) (mul (sub (pow (u (m + 2)) 2) one) (sub (pow (u (m + 2)) 2) one)))
    rw [h1, h6, add_assoc (ofInt (3 * k_den))]; rfl

def siteKinkCertValid (c : SiteKinkCert) : Bool :=
  (0 < c.scale) &&
  (c.c0 + c.w1 + c.w2 + c.w3 + c.w4 == Int.ofNat c.scale * (12 * c.k_den * c.e_num)) &&
  let lhsBulk := scaleSparse3 (Int.ofNat c.scale * c.e_den) (siteBulkSparse c.k_num c.k_den) ++
                 scaleSparse3 (-1) (siteWDiffSparse c)
  let lhsOrig := scaleSparse3 (Int.ofNat c.scale * c.e_den) (siteOrigSparse c.k_num c.k_den) ++
                 scaleSparse3 (-1) (siteOrigSubSparse c)
  poly3SosEqCheck lhsBulk c.bulkSos && poly3SosEqCheck lhsOrig c.origSos

private theorem add_cancel_w (A B C D W : R) :
    add (add A (add (neg C) (neg W))) (add B (add (neg D) W)) =
    add (add A B) (add (neg C) (neg D)) := by
  rw [← add_assoc A (neg C) (neg W), ← add_assoc B (neg D) W]
  have hswap : ∀ (x y z w : R), add (add x y) (add z w) = add (add x z) (add y w) := by
    intro x y z w
    rw [add_assoc x y (add z w), ← add_assoc y z w, add_comm y z, add_assoc z y w, ← add_assoc x z (add y w)]
  rw [hswap (add A (neg C)) (neg W) (add B (neg D)) W]
  rw [add_comm (neg W) W, add_neg_cancel, add_zero]
  exact hswap A (neg C) B (neg D)

private theorem siteKink_of_cert (c : SiteKinkCert) (hvalid : siteKinkCertValid c = true) :
    Phi4SiteKinkBoundStmt c.k_num c.k_den c.e_num c.e_den := by
  unfold siteKinkCertValid at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
  have hscale_pos : 0 < c.scale := hvalid.1.1
  have hboundary : c.c0 + c.w1 + c.w2 + c.w3 + c.w4 = Int.ofNat c.scale * (12 * c.k_den * c.e_num) := hvalid.1.2
  have hbulk : poly3SosEqCheck (scaleSparse3 (Int.ofNat c.scale * c.e_den) (siteBulkSparse c.k_num c.k_den) ++ scaleSparse3 (-1) (siteWDiffSparse c)) c.bulkSos = true := hvalid.2.1
  have horig : poly3SosEqCheck (scaleSparse3 (Int.ofNat c.scale * c.e_den) (siteOrigSparse c.k_num c.k_den) ++ scaleSparse3 (-1) (siteOrigSubSparse c)) c.origSos = true := hvalid.2.2
  intro R _ L hL u h0 hL1
  have ⟨M, hLM⟩ : ∃ M : Nat, L = M + 1 := ⟨L - 1, by omega⟩
  subst hLM
  have hptOrig : le zero (sub
      (mul (ofNat c.scale) (mul (ofInt c.e_den) (siteOrigLocal c.k_num c.k_den (u 1))))
      (add (ofInt c.c0) (evalSiteW c (u 1)))) := by
    have heq := evalSparse3_eq_sos_of_check (u 1) zero zero _ _ horig
    have hnn := evalSparse3_sos_nonneg (u 1) zero zero c.origSos
    rw [← heq] at hnn
    rw [evalSparse3_append, evalSparse3_scale, evalSparse3_siteOrigLocal,
        evalSparse3_scale, evalSparse3_siteOrigSub] at hnn
    rw [ofInt_neg_one, neg_mul, one_mul, ofInt_mul, ofInt_ofNat, mul_assoc] at hnn
    exact hnn
  have hptBulk : ∀ j : Nat,
      le zero (sub
        (mul (ofNat c.scale) (mul (ofInt c.e_den) (siteBulkLocal c.k_num c.k_den (u (j + 1)) (u (j + 2)))))
        (sub (evalSiteW c (u (j + 2))) (evalSiteW c (u (j + 1))))) := by
    intro j
    have heq := evalSparse3_eq_sos_of_check (u (j + 1)) (u (j + 2)) zero _ _ hbulk
    have hnn := evalSparse3_sos_nonneg (u (j + 1)) (u (j + 2)) zero c.bulkSos
    rw [← heq] at hnn
    rw [evalSparse3_append, evalSparse3_scale, evalSparse3_siteBulkLocal,
        evalSparse3_scale, evalSparse3_siteWDiff] at hnn
    rw [ofInt_neg_one, neg_mul, one_mul, ofInt_mul, ofInt_ofNat, mul_assoc] at hnn
    exact hnn
  have hsumBulk := sumNat_nonneg M _ (fun j _ => hptBulk j)
  rw [sumNat_sub, sumNat_mul_left, sumNat_mul_left] at hsumBulk
  have htel : sumNat M (fun j => sub (evalSiteW c (u (j + 2))) (evalSiteW c (u (j + 1)))) =
      sub (evalSiteW c (u (M + 1))) (evalSiteW c (u 1)) := by
    let g : Nat → R := fun j => evalSiteW c (u (j + 1))
    exact sumNat_telescope M g
  rw [htel, hL1, evalSiteW_one] at hsumBulk
  have hcomb := add_nonneg hptOrig hsumBulk
  have htot : add (siteOrigLocal c.k_num c.k_den (u 1))
                  (sumNat M (fun j => siteBulkLocal c.k_num c.k_den (u (j + 1)) (u (j + 2)))) =
              phi4SiteTotal (M + 1) c.k_num c.k_den u := by
    rw [sumNat_siteBulk_eq_total M c.k_num c.k_den u h0, hL1, pow_one_val, sub_self, mul_zero, mul_zero, add_zero]
  have hlhs_eq :
      add (sub (mul (ofNat c.scale) (mul (ofInt c.e_den) (siteOrigLocal c.k_num c.k_den (u 1))))
               (add (ofInt c.c0) (evalSiteW c (u 1))))
          (sub (mul (ofNat c.scale) (mul (ofInt c.e_den) (sumNat M (fun j => siteBulkLocal c.k_num c.k_den (u (j + 1)) (u (j + 2))))))
               (sub (ofInt (c.w1 + c.w2 + c.w3 + c.w4)) (evalSiteW c (u 1)))) =
      sub (mul (ofNat c.scale) (mul (ofInt c.e_den) (phi4SiteTotal (M + 1) c.k_num c.k_den u)))
          (mul (ofNat c.scale) (ofInt (12 * c.k_den * c.e_num))) := by
    rw [← htot, left_distrib, left_distrib]
    have hbd : (add (ofInt c.c0) (ofInt (c.w1 + c.w2 + c.w3 + c.w4)) : R) =
        mul (ofNat c.scale) (ofInt (12 * c.k_den * c.e_num)) := by
      rw [← ofInt_add]
      have hsum_i : c.c0 + (c.w1 + c.w2 + c.w3 + c.w4) = Int.ofNat c.scale * (12 * c.k_den * c.e_num) := by omega
      rw [hsum_i, ofInt_mul, ofInt_ofNat]
    rw [← hbd]
    unfold sub
    simp only [neg_add, neg_neg]
    exact add_cancel_w _ _ _ _ _
  rw [hlhs_eq] at hcomb
  have hscaled := le_of_sub_nonneg hcomb
  exact nat_cancel_ofNat hscale_pos hscaled

end RingLemmas

-- ============================================================================
-- Section 6: All 27 Certified Main Theorems (Pure Kernel Reduction `by decide`)
-- ============================================================================

-- Model 1A: 1D Discrete Swift–Hohenberg (Brazovskii), c = 3, γ = 1
theorem sh1d_r_neg1_5_bound : stmt_sh1d_r_neg1_5 := sh1d_of_cert cert_sh1d_r_neg1_5 (by decide)
theorem sh1d_r_0_bound      : stmt_sh1d_r_0      := sh1d_of_cert cert_sh1d_r_0      (by decide)
theorem sh1d_r_1_2_bound    : stmt_sh1d_r_1_2    := sh1d_of_cert cert_sh1d_r_1_2    (by decide)
theorem sh1d_r_1_bound      : stmt_sh1d_r_1      := sh1d_of_cert cert_sh1d_r_1      (by decide)
theorem sh1d_r_2_bound      : stmt_sh1d_r_2      := sh1d_of_cert cert_sh1d_r_2      (by decide)

-- Model 1B: 2D Discrete Swift–Hohenberg (Square Lattice), c = 4, γ = 1
theorem sh2d_r_neg1_4_bound : stmt_sh2d_r_neg1_4 := sh2d_of_cert cert_sh2d_r_neg1_4 (by decide)
theorem sh2d_r_0_bound      : stmt_sh2d_r_0      := sh2d_of_cert cert_sh2d_r_0      (by decide)
theorem sh2d_r_1_2_bound    : stmt_sh2d_r_1_2    := sh2d_of_cert cert_sh2d_r_1_2    (by decide)
theorem sh2d_r_2_bound      : stmt_sh2d_r_2      := sh2d_of_cert cert_sh2d_r_2      (by decide)
theorem sh2d_r_4_bound      : stmt_sh2d_r_4      := sh2d_of_cert cert_sh2d_r_4      (by decide)

-- Model 2A: Discrete φ⁴ Kink (Global 3-site Bogomol'nyi SOS Lower Bounds)
theorem kink_kappa_1_4_bound : stmt_kink_kappa_1_4 := kink_of_cert cert_kink_kappa_1_4 (by decide)
theorem kink_kappa_1_2_bound : stmt_kink_kappa_1_2 := kink_of_cert cert_kink_kappa_1_2 (by decide)
theorem kink_kappa_1_bound   : stmt_kink_kappa_1   := kink_of_cert cert_kink_kappa_1   (by decide)
theorem kink_kappa_2_bound   : stmt_kink_kappa_2   := kink_of_cert cert_kink_kappa_2   (by decide)
theorem kink_kappa_4_bound   : stmt_kink_kappa_4   := kink_of_cert cert_kink_kappa_4   (by decide)

-- Model 2B: Site-Centered Odd φ⁴ Kink SOS Lower Bounds (3 certificates)
theorem site_kink_kappa_1_4_bound : stmt_site_kink_kappa_1_4 := siteKink_of_cert cert_site_kink_kappa_1_4 (by decide)
theorem site_kink_kappa_1_2_bound : stmt_site_kink_kappa_1_2 := siteKink_of_cert cert_site_kink_kappa_1_2 (by decide)
theorem site_kink_kappa_1_bound   : stmt_site_kink_kappa_1   := siteKink_of_cert cert_site_kink_kappa_1   (by decide)

-- Model 2C: Bond-Centered Sub-Continuum Upper Bounds E_bond^2 < (8/9) * κ (5 theorems)
theorem kink_bond_subcont_kappa_1_4 : BondSubContStmt 1 4 10000 bond_profile_kappa_1_4 := by unfold BondSubContStmt; decide
theorem kink_bond_subcont_kappa_1_2 : BondSubContStmt 1 2 10000 bond_profile_kappa_1_2 := by unfold BondSubContStmt; decide
theorem kink_bond_subcont_kappa_1   : BondSubContStmt 1 1 10000 bond_profile_kappa_1   := by unfold BondSubContStmt; decide
theorem kink_bond_subcont_kappa_2   : BondSubContStmt 2 1 10000 bond_profile_kappa_2   := by unfold BondSubContStmt; decide
theorem kink_bond_subcont_kappa_4   : BondSubContStmt 4 1 10000 bond_profile_kappa_4   := by unfold BondSubContStmt; decide

-- Model 2D: Site-Centered Kink Strictly Exceeds Continuum Bogomol'nyi Limit at κ = 1/4
theorem site_exceeds_cont_kappa_1_4 : 9 * 2361 * 2361 > 2 * 5000 * 5000 := by decide

-- Model 2E: Strictly Positive Peierls–Nabarro Barrier (E_bond_UB < E_site_LB) at κ ∈ {1/4, 1/2, 1}
theorem pn_barrier_pos_kappa_1_4 : PeierlsNabarroPosStmt 1 4 2361 5000  10000 bond_profile_kappa_1_4 := by unfold PeierlsNabarroPosStmt; decide
theorem pn_barrier_pos_kappa_1_2 : PeierlsNabarroPosStmt 1 2 6507 10000 10000 bond_profile_kappa_1_2 := by unfold PeierlsNabarroPosStmt; decide
theorem pn_barrier_pos_kappa_1   : PeierlsNabarroPosStmt 1 1 1853 2000  10000 bond_profile_kappa_1   := by unfold PeierlsNabarroPosStmt; decide

-- Axiom audit for all 27 main theorems
#print axioms sh1d_r_neg1_5_bound
#print axioms sh1d_r_0_bound
#print axioms sh1d_r_1_2_bound
#print axioms sh1d_r_1_bound
#print axioms sh1d_r_2_bound
#print axioms sh2d_r_neg1_4_bound
#print axioms sh2d_r_0_bound
#print axioms sh2d_r_1_2_bound
#print axioms sh2d_r_2_bound
#print axioms sh2d_r_4_bound
#print axioms kink_kappa_1_4_bound
#print axioms kink_kappa_1_2_bound
#print axioms kink_kappa_1_bound
#print axioms kink_kappa_2_bound
#print axioms kink_kappa_4_bound
#print axioms site_kink_kappa_1_4_bound
#print axioms site_kink_kappa_1_2_bound
#print axioms site_kink_kappa_1_bound
#print axioms kink_bond_subcont_kappa_1_4
#print axioms kink_bond_subcont_kappa_1_2
#print axioms kink_bond_subcont_kappa_1
#print axioms kink_bond_subcont_kappa_2
#print axioms kink_bond_subcont_kappa_4
#print axioms site_exceeds_cont_kappa_1_4
#print axioms pn_barrier_pos_kappa_1_4
#print axioms pn_barrier_pos_kappa_1_2
#print axioms pn_barrier_pos_kappa_1

end NlinPsSos
