/-
  Proofs.lean
  Pure-kernel Lean 4 proofs (Init only, zero Mathlib, zero sorry, zero native_decide,
  zero custom axioms) for Theorems 1-4.
-/
import Statements
import Certificates

namespace NlinSi

-- ============================================================
-- Basic Q ring & order lemmas (all pure Init)
-- ============================================================

namespace Q

theorem den_pos_int (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos
  omega

theorem eq_refl (a : Q) : eq a a := rfl
theorem eq_symm {a b : Q} (h : eq a b) : eq b a := h.symm

theorem eq_trans {a b c : Q} (hab : eq a b) (hbc : eq b c) : eq a c := by
  unfold eq at *
  have hb : (b.den : Int) ≠ 0 := Int.ne_of_gt (den_pos_int b)
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by grind
      _   = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _   = (b.num * (c.den : Int)) * (a.den : Int) := by grind
      _   = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _   = c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right hb h1

theorem add_congr {a b c d : Q} (h1 : eq a b) (h2 : eq c d) : eq (a + c) (b + d) := by
  unfold eq at *
  change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int)
       = (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have hbd : ((b.den * d.den : Nat) : Int) = (b.den : Int) * (d.den : Int) := Int.natCast_mul _ _
  have hac : ((a.den * c.den : Nat) : Int) = (a.den : Int) * (c.den : Int) := Int.natCast_mul _ _
  rw [hbd, hac]
  grind

theorem mul_congr {a b c d : Q} (h1 : eq a b) (h2 : eq c d) : eq (a * c) (b * d) := by
  unfold eq at *
  change (a.num * c.num) * ((b.den * d.den : Nat) : Int)
       = (b.num * d.num) * ((a.den * c.den : Nat) : Int)
  have hbd : ((b.den * d.den : Nat) : Int) = (b.den : Int) * (d.den : Int) := Int.natCast_mul _ _
  have hac : ((a.den * c.den : Nat) : Int) = (a.den : Int) * (c.den : Int) := Int.natCast_mul _ _
  rw [hbd, hac]
  grind

theorem le_of_eq {a b : Q} (h : eq a b) : le a b := by
  unfold le eq at *; omega

theorem le_congr_right {a b c : Q} (h1 : le a b) (h2 : eq b c) : le a c := by
  unfold le eq at *
  have hb : (0 : Int) < (b.den : Int) := den_pos_int b
  have hstep1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (den_pos_int c))
  have hlhs : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by grind
  have hrhs : b.num * (a.den : Int) * (c.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      b.num * (a.den : Int) * (c.den : Int)
          = (b.num * (c.den : Int)) * (a.den : Int) := by grind
      _   = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _   = c.num * (a.den : Int) * (b.den : Int) := by grind
  have hmul : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    rw [hlhs, ← hrhs]; exact hstep1
  exact Int.le_of_mul_le_mul_right hmul hb

theorem nonneg_iff (a : Q) : le zero a ↔ 0 ≤ a.num := by
  unfold le zero ofInt
  simp

theorem sq_nonneg (a : Q) : le zero (a * a) := by
  rw [nonneg_iff]
  change 0 ≤ a.num * a.num
  cases Int.le_total 0 a.num with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h1 : 0 ≤ -a.num := Int.neg_nonneg_of_nonpos h
    have h2 : 0 ≤ (-a.num) * (-a.num) := Int.mul_nonneg h1 h1
    simpa [Int.neg_mul_neg] using h2

theorem add_nonneg {a b : Q} (ha : le zero a) (hb : le zero b) : le zero (a + b) := by
  rw [nonneg_iff] at *
  change 0 ≤ a.num * (b.den : Int) + b.num * (a.den : Int)
  have h1 : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg ha (Int.le_of_lt (den_pos_int b))
  have h2 : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hb (Int.le_of_lt (den_pos_int a))
  exact Int.add_nonneg h1 h2

theorem mul_nonneg {a b : Q} (ha : le zero a) (hb : le zero b) : le zero (a * b) := by
  rw [nonneg_iff] at *
  change 0 ≤ a.num * b.num
  exact Int.mul_nonneg ha hb

theorem sumFin_go_add {n : Nat} (f : Fin n → Q) (k : Nat) (hk : k ≤ n) (acc1 acc2 : Q)
    (h : eq acc1 acc2) : eq (sumFin.go f k hk acc1) (sumFin.go f k hk acc2) := by
  induction k generalizing acc1 acc2 with
  | zero => exact h
  | succ k' ih =>
    simp only [sumFin.go]
    exact ih (by omega) _ _ (add_congr h (eq_refl _))

theorem sumFin_go_split {n : Nat} (f : Fin n → Q) (k : Nat) (hk : k ≤ n) (acc : Q) :
    eq (sumFin.go f k hk acc) (acc + sumFin.go f k hk zero) := by
  induction k generalizing acc with
  | zero =>
    simp only [sumFin.go]
    unfold eq zero ofInt
    change acc.num * ((acc.den * 1 : Nat) : Int) = (acc.num * (1 : Int) + 0 * (acc.den : Int)) * (acc.den : Int)
    grind
  | succ k' ih =>
    simp only [sumFin.go]
    have h1 := ih (by omega) (acc + f ⟨k', by omega⟩)
    have h2 := ih (by omega) (zero + f ⟨k', by omega⟩)
    have hstep : eq (acc + (zero + f ⟨k', by omega⟩ + sumFin.go f k' (by omega) zero))
                    ((acc + f ⟨k', by omega⟩) + sumFin.go f k' (by omega) zero) := by
      unfold eq zero ofInt
      simp only [HAdd.hAdd, Add.add, add]
      grind
    exact eq_trans h1 (eq_trans (eq_symm hstep) (add_congr (eq_refl acc) (eq_symm h2)))

theorem sumFin_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, eq (f i) (g i)) :
    eq (sumFin f) (sumFin g) := by
  unfold sumFin
  suffices ∀ (k : Nat) (hk : k ≤ n) (a b : Q), eq a b → eq (sumFin.go f k hk a) (sumFin.go g k hk b) by
    exact this n (Nat.le_refl n) zero zero (eq_refl zero)
  intro k
  induction k with
  | zero => intro _ a b hab; exact hab
  | succ k' ih =>
    intro hk a b hab
    simp only [sumFin.go]
    exact ih (by omega) _ _ (add_congr hab (h ⟨k', by omega⟩))

theorem sumFin_nonneg {n : Nat} {f : Fin n → Q} (h : ∀ i, le zero (f i)) :
    le zero (sumFin f) := by
  unfold sumFin
  suffices ∀ (k : Nat) (hk : k ≤ n) (acc : Q), le zero acc → le zero (sumFin.go f k hk acc) by
    exact this n (Nat.le_refl n) zero (le_of_eq (eq_refl zero))
  intro k
  induction k with
  | zero => intro _ acc hacc; exact hacc
  | succ k' ih =>
    intro hk acc hacc
    simp only [sumFin.go]
    exact ih (by omega) _ (add_nonneg hacc (h ⟨k', by omega⟩))

theorem sumFin_mul_left {n : Nat} (c : Q) (f : Fin n → Q) :
    eq (c * sumFin f) (sumFin (fun i => c * f i)) := by
  unfold sumFin
  suffices ∀ (k : Nat) (hk : k ≤ n) (acc : Q),
      eq (c * sumFin.go f k hk acc) (sumFin.go (fun i => c * f i) k hk (c * acc)) by
    have h0 := this n (Nat.le_refl n) zero
    have hcz : eq (c * zero) zero := by
      unfold eq zero ofInt
      change (c.num * 0) * (1 : Int) = 0 * ((c.den * 1 : Nat) : Int)
      omega
    exact eq_trans h0 (sumFin_go_add _ n (Nat.le_refl n) _ _ hcz)
  intro k
  induction k with
  | zero => intro _ acc; exact eq_refl _
  | succ k' ih =>
    intro hk acc
    simp only [sumFin.go]
    have hdist : eq (c * (acc + f ⟨k', by omega⟩)) (c * acc + c * f ⟨k', by omega⟩) := by
      unfold eq; simp only [HAdd.hAdd, Add.add, add, HMul.hMul, Mul.mul, mul]; grind
    exact eq_trans (ih (by omega) (acc + f ⟨k', by omega⟩))
      (sumFin_go_add _ k' (by omega) _ _ hdist)

theorem sumFin_mul_right {n : Nat} (f : Fin n → Q) (c : Q) :
    eq (sumFin f * c) (sumFin (fun i => f i * c)) := by
  have h1 : eq (sumFin f * c) (c * sumFin f) := by
    unfold eq; simp only [HMul.hMul, Mul.mul, mul]; grind
  have h2 := sumFin_mul_left c f
  have h3 : eq (sumFin (fun i => c * f i)) (sumFin (fun i => f i * c)) :=
    sumFin_congr (fun i => by unfold eq; simp only [HMul.hMul, Mul.mul, mul]; grind)
  exact eq_trans h1 (eq_trans h2 h3)

theorem sumFin_add {n : Nat} (f g : Fin n → Q) :
    eq (sumFin f + sumFin g) (sumFin (fun i => f i + g i)) := by
  unfold sumFin
  suffices ∀ (k : Nat) (hk : k ≤ n) (a b : Q),
      eq (sumFin.go f k hk a + sumFin.go g k hk b) (sumFin.go (fun i => f i + g i) k hk (a + b)) by
    have h0 := this n (Nat.le_refl n) zero zero
    have hzz : eq (zero + zero) zero := by
      unfold eq zero ofInt
      change (0 * 1 + 0 * 1) * (1 : Int) = 0 * ((1 * 1 : Nat) : Int)
      omega
    exact eq_trans h0 (sumFin_go_add _ n (Nat.le_refl n) _ _ hzz)
  intro k
  induction k with
  | zero => intro _ a b; exact eq_refl _
  | succ k' ih =>
    intro hk a b
    simp only [sumFin.go]
    have hrearr : eq ((a + f ⟨k', by omega⟩) + (b + g ⟨k', by omega⟩))
                     ((a + b) + (f ⟨k', by omega⟩ + g ⟨k', by omega⟩)) := by
      unfold eq; simp only [HAdd.hAdd, Add.add, add]; grind
    exact eq_trans (ih (by omega) _ _) (sumFin_go_add _ k' (by omega) _ _ hrearr)

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → Q) :
    eq (sumFin (fun i => sumFin (fun j => f i j)))
       (sumFin (fun j => sumFin (fun i => f i j))) := by
  unfold sumFin
  suffices ∀ (k : Nat) (hk : k ≤ m) (acc : Q),
      eq (sumFin.go (fun i => sumFin.go (fun j => f i j) n (Nat.le_refl n) zero) k hk acc)
         (acc + sumFin.go (fun j => sumFin.go (fun i => f i j) k hk zero) n (Nat.le_refl n) zero) by
    have h0 := this m (Nat.le_refl m) zero
    have hza : ∀ x : Q, eq (zero + x) x := fun x => by
      unfold eq zero ofInt; simp only [HAdd.hAdd, Add.add, add]; grind
    exact eq_trans h0 (hza _)
  intro k
  induction k with
  | zero =>
    intro hk acc
    simp only [sumFin.go]
    have hz : eq (sumFin.go (fun _ : Fin n => zero) n (Nat.le_refl n) zero) zero := by
      suffices ∀ (r : Nat) (hr : r ≤ n), eq (sumFin.go (fun _ : Fin n => zero) r hr zero) zero from
        this n (Nat.le_refl n)
      intro r
      induction r with
      | zero => intro _; exact eq_refl zero
      | succ r' ihr =>
        intro hr
        simp only [sumFin.go]
        have hzz : eq (zero + zero) zero := by
          unfold eq zero ofInt
          change (0 * 1 + 0 * 1) * (1 : Int) = 0 * ((1 * 1 : Nat) : Int)
          omega
        exact eq_trans (sumFin_go_add _ r' (by omega) _ _ hzz) (ihr (by omega))
    have haccz : eq (acc + zero) acc := by
      unfold eq zero ofInt; simp only [HAdd.hAdd, Add.add, add]; grind
    exact eq_symm (eq_trans (add_congr (eq_refl acc) hz) haccz)
  | succ k' ih =>
    intro hk acc
    simp only [sumFin.go]
    have h1 := ih (by omega) (acc + sumFin.go (fun j => f ⟨k', by omega⟩ j) n (Nat.le_refl n) zero)
    have hsplit : ∀ j : Fin n,
        eq (sumFin.go (fun i => f i j) k' (by omega) (zero + f ⟨k', by omega⟩ j))
           (f ⟨k', by omega⟩ j + sumFin.go (fun i => f i j) k' (by omega) zero) := by
      intro j
      have hsp := sumFin_go_split (fun i => f i j) k' (by omega) (zero + f ⟨k', by omega⟩ j)
      have hzf : eq (zero + f ⟨k', by omega⟩ j) (f ⟨k', by omega⟩ j) := by
        unfold eq zero ofInt; simp only [HAdd.hAdd, Add.add, add]; grind
      exact eq_trans hsp (add_congr hzf (eq_refl _))
    have hsum_add := sumFin_add (fun j => f ⟨k', by omega⟩ j)
      (fun j => sumFin.go (fun i => f i j) k' (by omega) zero)
    have hcongr : eq (sumFin (fun j => f ⟨k', by omega⟩ j + sumFin.go (fun i => f i j) k' (by omega) zero))
                     (sumFin (fun j => sumFin.go (fun i => f i j) k' (by omega) (zero + f ⟨k', by omega⟩ j))) :=
      sumFin_congr (fun j => eq_symm (hsplit j))
    have hassoc : eq ((acc + sumFin (fun j => f ⟨k', by omega⟩ j)) +
                      sumFin (fun j => sumFin.go (fun i => f i j) k' (by omega) zero))
                     (acc + (sumFin (fun j => f ⟨k', by omega⟩ j) +
                      sumFin (fun j => sumFin.go (fun i => f i j) k' (by omega) zero))) := by
      unfold eq; simp only [HAdd.hAdd, Add.add, add]; grind
    exact eq_trans h1 (eq_trans hassoc (add_congr (eq_refl acc) (eq_trans hsum_add hcongr)))

end Q

-- ============================================================
-- THEOREM 1: 3-Particle Periodic Toda Lattice Integrability
-- ============================================================

theorem toda_lax_equation (a1 a2 a3 b1 b2 b3 lam : Q) (i j : Fin 3) :
    Q.eq (todaLdotScaled a1 a2 a3 b1 b2 b3 lam i j)
         (comm3 (todaLScaled a1 a2 a3 b1 b2 b3 lam) (todaBScaled a1 a2 a3 lam) i j) := by
  rcases i with ⟨iv, hi⟩
  rcases j with ⟨jv, hj⟩
  match iv, jv with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    unfold todaLdotScaled comm3 matMul3 todaLScaled todaBScaled Q.eq Q.zero Q.ofInt
    simp only [HAdd.hAdd, Add.add, Q.add, HSub.hSub, Sub.sub, Q.sub,
               HMul.hMul, Mul.mul, Q.mul, Neg.neg, Q.neg]
    grind

theorem toda_involution_I1_I2 (a1 a2 a3 b1 b2 b3 : Q) :
    Q.eq (flaschkaPB a1 a2 a3
            Q.zero Q.zero Q.zero Q.one Q.one Q.one
            (Q.ofInt 2 * a1) (Q.ofInt 2 * a2) (Q.ofInt 2 * a3) b1 b2 b3)
         Q.zero := by
  unfold flaschkaPB Q.eq Q.zero Q.one Q.ofInt Q.frac
  simp only [HAdd.hAdd, Add.add, Q.add, HSub.hSub, Sub.sub, Q.sub,
             HMul.hMul, Mul.mul, Q.mul, Neg.neg, Q.neg]
  grind

theorem toda_involution_I1_I3 (a1 a2 a3 b1 b2 b3 : Q) :
    Q.eq (flaschkaPB a1 a2 a3
            Q.zero Q.zero Q.zero Q.one Q.one Q.one
            (Q.ofInt 2 * a1 * (b1 + b2)) (Q.ofInt 2 * a2 * (b2 + b3)) (Q.ofInt 2 * a3 * (b3 + b1))
            (b1 * b1 + a1 * a1 + a3 * a3) (b2 * b2 + a1 * a1 + a2 * a2) (b3 * b3 + a2 * a2 + a3 * a3))
         Q.zero := by
  unfold flaschkaPB Q.eq Q.zero Q.one Q.ofInt Q.frac
  simp only [HAdd.hAdd, Add.add, Q.add, HSub.hSub, Sub.sub, Q.sub,
             HMul.hMul, Mul.mul, Q.mul, Neg.neg, Q.neg]
  grind

theorem toda_involution_I2_I3 (a1 a2 a3 b1 b2 b3 : Q) :
    Q.eq (flaschkaPB a1 a2 a3
            (Q.ofInt 2 * a1) (Q.ofInt 2 * a2) (Q.ofInt 2 * a3) b1 b2 b3
            (Q.ofInt 2 * a1 * (b1 + b2)) (Q.ofInt 2 * a2 * (b2 + b3)) (Q.ofInt 2 * a3 * (b3 + b1))
            (b1 * b1 + a1 * a1 + a3 * a3) (b2 * b2 + a1 * a1 + a2 * a2) (b3 * b3 + a2 * a2 + a3 * a3))
         Q.zero := by
  unfold flaschkaPB Q.eq Q.zero Q.ofInt Q.frac
  simp only [HAdd.hAdd, Add.add, Q.add, HSub.hSub, Sub.sub, Q.sub,
             HMul.hMul, Mul.mul, Q.mul, Neg.neg, Q.neg]
  grind

theorem toda_casimir_invariance (a1 a2 a3 dgb1 dgb2 dgb3 : Q) :
    Q.eq (flaschkaPB a1 a2 a3
            (a2 * a3) (a1 * a3) (a1 * a2) Q.zero Q.zero Q.zero
            Q.zero Q.zero Q.zero dgb1 dgb2 dgb3)
         Q.zero := by
  unfold flaschkaPB Q.eq Q.zero Q.ofInt Q.frac
  simp only [HAdd.hAdd, Add.add, Q.add, HSub.hSub, Sub.sub, Q.sub,
             HMul.hMul, Mul.mul, Q.mul, Neg.neg, Q.neg]
  grind

theorem toda_spectral_curve (a1 a2 a3 b1 b2 b3 lam mu : Q) :
    let M : Fin 3 → Fin 3 → Q := fun i j =>
      (if i == j then lam * mu else Q.zero) - todaLScaled a1 a2 a3 b1 b2 b3 lam i j
    let I1 := todaI1 b1 b2 b3
    let I2 := todaI2 a1 a2 a3 b1 b2 b3
    let I3 := todaI3 a1 a2 a3 b1 b2 b3
    let C  := todaC a1 a2 a3
    let rhs := lam * lam * lam * (mu * mu * mu - I1 * mu * mu + (Q.frac 1 2 * I1 * I1 - I2) * mu
                 - (I3 - I1 * I2 + Q.frac 1 6 * I1 * I1 * I1))
               - C * (lam * lam * lam * lam + lam * lam)
    Q.eq (det3 M) rhs := by
  unfold det3 todaLScaled todaI1 todaI2 todaI3 todaC Q.eq Q.zero Q.ofInt Q.frac
  simp only [HAdd.hAdd, Add.add, Q.add, HSub.hSub, Sub.sub, Q.sub,
             HMul.hMul, Mul.mul, Q.mul, Neg.neg, Q.neg]
  grind

-- ============================================================
-- THEOREM 2: Non-Integrable Deformation & Sharp Toda-FPUT SOS
-- ============================================================

/-- Poisson bracket {I2 + eps*(a1^4 + a2^4 + a3^4), I3}. -/
def todaDefBracket (eps a1 a2 a3 b1 b2 b3 : Q) : Q :=
  flaschkaPB a1 a2 a3
    (Q.ofInt 2 * a1 + Q.ofInt 4 * eps * a1 * a1 * a1)
    (Q.ofInt 2 * a2 + Q.ofInt 4 * eps * a2 * a2 * a2)
    (Q.ofInt 2 * a3 + Q.ofInt 4 * eps * a3 * a3 * a3)
    b1 b2 b3
    (Q.ofInt 2 * a1 * (b1 + b2)) (Q.ofInt 2 * a2 * (b2 + b3)) (Q.ofInt 2 * a3 * (b3 + b1))
    (b1 * b1 + a1 * a1 + a3 * a3) (b2 * b2 + a1 * a1 + a2 * a2) (b3 * b3 + a2 * a2 + a3 * a3)

theorem toda_quartic_deformation_breaks_involution (eps : Q) (hne : ¬ Q.eq eps Q.zero) :
    ∃ a1 a2 a3 b1 b2 b3 : Q, ¬ Q.eq (todaDefBracket eps a1 a2 a3 b1 b2 b3) Q.zero := by
  refine ⟨Q.one, Q.zero, Q.zero, Q.one, Q.zero, Q.zero, ?_⟩
  intro hzero
  have hden : (0 : Int) < (eps.den : Int) := Q.den_pos_int eps
  apply hne
  unfold todaDefBracket flaschkaPB Q.eq Q.zero Q.one Q.ofInt Q.frac at hzero
  unfold Q.eq Q.zero Q.ofInt
  simp only [HAdd.hAdd, Add.add, Q.add, HSub.hSub, Sub.sub, Q.sub,
             HMul.hMul, Mul.mul, Q.mul, Neg.neg, Q.neg] at hzero ⊢
  have h4 : 4 * eps.num * ((eps.den : Int) * (eps.den : Int) * (eps.den : Int) * (eps.den : Int) * (eps.den : Int)) = 0 := by grind
  have hd5 : (0 : Int) < (eps.den : Int) * (eps.den : Int) * (eps.den : Int) * (eps.den : Int) * (eps.den : Int) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hden hden) hden) hden) hden
  have hnum0 : eps.num = 0 := by
    by_cases hn : eps.num = 0
    · exact hn
    · exfalso
      cases Int.lt_or_gt_of_ne hn with
      | inl hlt =>
        have h1 : 4 * eps.num < 0 := by omega
        have h2 := Int.mul_neg_of_neg_of_pos h1 hd5
        omega
      | inr hgt =>
        have h1 : 0 < 4 * eps.num := by omega
        have h2 := Int.mul_pos h1 hd5
        omega
  grind

/-- Exact 3-term rational SOS decomposition of V_{alpha,beta}(2u, v-u, -u-v). -/
def todaFputSOS (alpha beta u v : Q) : Q :=
  let q1 := u + Q.frac 1 3 * alpha * u * u - Q.frac 1 9 * alpha * v * v
  let q2 := v - Q.frac 2 3 * alpha * u * v
  let s2 := Q.ofInt 3 * u * u + v * v
  let gap := beta - Q.frac 2 27 * alpha * alpha
  Q.ofInt 3 * (q1 * q1) + q2 * q2 + Q.frac 1 2 * gap * (s2 * s2)

theorem toda_fput_sos_identity (alpha beta u v : Q) :
    Q.eq (todaFputV alpha beta (Q.ofInt 2 * u) (v - u) (-u - v))
         (todaFputSOS alpha beta u v) := by
  unfold todaFputV todaFputSOS Q.eq Q.ofInt Q.frac
  simp only [HAdd.hAdd, Add.add, Q.add, HSub.hSub, Sub.sub, Q.sub,
             HMul.hMul, Mul.mul, Q.mul, Neg.neg, Q.neg]
  grind

theorem toda_fput_sos_nonneg (alpha beta r1 r2 r3 : Q)
    (hsum : Q.eq (r1 + r2 + r3) Q.zero)
    (hbeta : Q.le (Q.frac 2 27 * alpha * alpha) beta) :
    Q.le Q.zero (todaFputV alpha beta r1 r2 r3) := by
  let u : Q := Q.frac 1 2 * r1
  let v : Q := Q.frac 1 2 * (r2 - r3)
  have hr1 : Q.eq r1 (Q.ofInt 2 * u) := by
    unfold u Q.eq Q.ofInt Q.frac
    simp only [HMul.hMul, Mul.mul, Q.mul]; grind
  have hr2 : Q.eq r2 (v - u) := by
    unfold Q.eq Q.zero Q.ofInt at hsum
    unfold u v Q.eq Q.frac
    simp only [HAdd.hAdd, Add.add, Q.add, HSub.hSub, Sub.sub, Q.sub,
               HMul.hMul, Mul.mul, Q.mul, Neg.neg, Q.neg] at hsum ⊢
    grind
  have hr3 : Q.eq r3 (-u - v) := by
    unfold Q.eq Q.zero Q.ofInt at hsum
    unfold u v Q.eq Q.frac
    simp only [HAdd.hAdd, Add.add, Q.add, HSub.hSub, Sub.sub, Q.sub,
               HMul.hMul, Mul.mul, Q.mul, Neg.neg, Q.neg] at hsum ⊢
    grind
  have hv_eq : Q.eq (todaFputV alpha beta (Q.ofInt 2 * u) (v - u) (-u - v))
                    (todaFputV alpha beta r1 r2 r3) := by
    have hsub : ∀ x y : Q, Q.eq x y →
        Q.eq (Q.frac 1 2 * (x * x) + Q.frac 1 3 * alpha * (x * x * x) + Q.frac 1 4 * beta * (x * x * x * x))
             (Q.frac 1 2 * (y * y) + Q.frac 1 3 * alpha * (y * y * y) + Q.frac 1 4 * beta * (y * y * y * y)) := by
      intro x y hxy
      have h2 := Q.mul_congr hxy hxy
      have h3 := Q.mul_congr h2 hxy
      have h4 := Q.mul_congr h3 hxy
      exact Q.add_congr (Q.add_congr (Q.mul_congr (Q.eq_refl _) h2) (Q.mul_congr (Q.eq_refl _) h3))
                        (Q.mul_congr (Q.eq_refl _) h4)
    unfold todaFputV
    exact Q.add_congr (Q.add_congr (hsub _ _ (Q.eq_symm hr1)) (hsub _ _ (Q.eq_symm hr2)))
                      (hsub _ _ (Q.eq_symm hr3))
  have hsos_eq : Q.eq (todaFputSOS alpha beta u v) (todaFputV alpha beta r1 r2 r3) :=
    Q.eq_trans (Q.eq_symm (toda_fput_sos_identity alpha beta u v)) hv_eq
  have hgap : Q.le Q.zero (beta - Q.frac 2 27 * alpha * alpha) := by
    unfold Q.le Q.frac at hbeta
    unfold Q.le Q.zero Q.ofInt Q.frac
    simp only [HSub.hSub, Sub.sub, Q.sub, HAdd.hAdd, Add.add, Q.add,
               HMul.hMul, Mul.mul, Q.mul, Neg.neg, Q.neg] at hbeta ⊢
    grind
  have hsos_nonneg : Q.le Q.zero (todaFputSOS alpha beta u v) := by
    unfold todaFputSOS
    apply Q.add_nonneg
    · apply Q.add_nonneg
      · exact Q.mul_nonneg (by unfold Q.le Q.zero Q.ofInt; simp) (Q.sq_nonneg _)
      · exact Q.sq_nonneg _
    · apply Q.mul_nonneg
      · exact Q.mul_nonneg (by unfold Q.le Q.zero Q.ofInt Q.frac; simp) hgap
      · exact Q.sq_nonneg _
  exact Q.le_congr_right hsos_nonneg hsos_eq

/-- Sharp if-and-only-if stability threshold: for alpha != 0, V_{alpha,beta} >= 0
    on {r1+r2+r3=0} iff beta >= (2/27) * alpha^2. -/
theorem toda_fput_sos_iff (alpha beta : Q) (ha : ¬ Q.eq alpha Q.zero) :
    (∀ r1 r2 r3 : Q, Q.eq (r1 + r2 + r3) Q.zero → Q.le Q.zero (todaFputV alpha beta r1 r2 r3)) ↔
    Q.le (Q.frac 2 27 * alpha * alpha) beta := by
  constructor
  · intro hall
    have hna : alpha.num ≠ 0 := by
      intro h0
      apply ha
      unfold Q.eq Q.zero Q.ofInt; simp [h0]
    let u_num : Int := if 0 < alpha.num then -(3 * (alpha.den : Int)) else 3 * (alpha.den : Int)
    let u_den : Nat := alpha.num.natAbs
    have hu_pos : 0 < u_den := Int.natAbs_pos.mpr hna
    let u : Q := ⟨u_num, u_den, hu_pos⟩
    have hsum : Q.eq (Q.ofInt 2 * u + (-u) + (-u)) Q.zero := by
      unfold Q.eq Q.zero Q.ofInt
      simp only [HAdd.hAdd, Add.add, Q.add, HMul.hMul, Mul.mul, Q.mul, Neg.neg, Q.neg]
      grind
    have hv := hall (Q.ofInt 2 * u) (-u) (-u) hsum
    have hau : Q.eq (alpha * u) (Q.ofInt (-3)) := by
      unfold u u_num u_den Q.eq Q.ofInt
      simp only [HMul.hMul, Mul.mul, Q.mul]
      split <;> grind
    have hv_val : Q.eq (todaFputV alpha beta (Q.ofInt 2 * u) (-u) (-u))
                       (Q.frac 1 2 * (beta - Q.frac 2 27 * alpha * alpha) * ((Q.ofInt 3 * u * u) * (Q.ofInt 3 * u * u))) := by
      unfold Q.eq Q.ofInt at hau
      unfold todaFputV Q.eq Q.ofInt Q.frac
      simp only [HAdd.hAdd, Add.add, Q.add, HSub.hSub, Sub.sub, Q.sub,
                 HMul.hMul, Mul.mul, Q.mul, Neg.neg, Q.neg] at hau ⊢
      grind
    have hnonneg := Q.le_congr_right hv hv_val
    rw [Q.nonneg_iff] at hnonneg
    have hu_nz : u.num ≠ 0 := by
      have hd : (0 : Int) < (alpha.den : Int) := Q.den_pos_int alpha
      change u_num ≠ 0
      unfold u_num
      split <;> omega
    have hu4_pos : (0 : Int) < (3 * u.num * u.num) * (3 * u.num * u.num) := by
      have hsq : 0 < u.num * u.num := by
        cases Int.lt_or_gt_of_ne hu_nz with
        | inl h =>
          have h1 : 0 < -u.num := by omega
          have h2 : 0 < (-u.num) * (-u.num) := Int.mul_pos h1 h1
          simpa [Int.neg_mul_neg] using h2
        | inr h => exact Int.mul_pos h h
      have h3sq : 0 < 3 * u.num * u.num := by
        have : 3 * u.num * u.num = 3 * (u.num * u.num) := by grind
        rw [this]
        exact Int.mul_pos (by omega) hsq
      exact Int.mul_pos h3sq h3sq
    unfold Q.le Q.frac
    change 0 ≤ 1 * (beta.num * ((27 * alpha.den * alpha.den : Nat) : Int) + -(2 * alpha.num * alpha.num) * (beta.den : Int)) *
               ((3 * u.num * u.num) * (3 * u.num * u.num)) at hnonneg
    have hgap_ge : 0 ≤ beta.num * ((27 * alpha.den * alpha.den : Nat) : Int) + -(2 * alpha.num * alpha.num) * (beta.den : Int) := by
      by_cases h : 0 ≤ beta.num * ((27 * alpha.den * alpha.den : Nat) : Int) + -(2 * alpha.num * alpha.num) * (beta.den : Int)
      · exact h
      · exfalso
        have h1 : 1 * (beta.num * ((27 * alpha.den * alpha.den : Nat) : Int) + -(2 * alpha.num * alpha.num) * (beta.den : Int)) < 0 := by omega
        have hprod_neg : 1 * (beta.num * ((27 * alpha.den * alpha.den : Nat) : Int) + -(2 * alpha.num * alpha.num) * (beta.den : Int)) *
                         ((3 * u.num * u.num) * (3 * u.num * u.num)) < 0 :=
          Int.mul_neg_of_neg_of_pos h1 hu4_pos
        omega
    simp only [HMul.hMul, Mul.mul, Q.mul]
    grind
  · intro hbeta r1 r2 r3 hsum
    exact toda_fput_sos_nonneg alpha beta r1 r2 r3 hsum hbeta

-- ============================================================
-- THEOREM 3: Spin-1 Yang-Baxter Equations & Temperley-Lieb
-- ============================================================

/-- Pure functional sparse bivariate integer polynomial: sorted/unsorted list of (a, b, coeff).
    Uses pure List recursion so Lean 4's pure kernel reduces it directly via `by decide`. -/
abbrev Poly2 := List (Nat × Nat × Int)

def p2Zero : Poly2 := []

def p2AddTerm (a b : Nat) (c : Int) : Poly2 → Poly2
  | [] => if c == 0 then [] else [(a, b, c)]
  | (a', b', c') :: rest =>
    if a == a' && b == b' then
      let s := c + c'
      if s == 0 then rest else (a', b', s) :: rest
    else if a < a' || (a == a' && b < b') then
      if c == 0 then (a', b', c') :: rest else (a, b, c) :: (a', b', c') :: rest
    else
      (a', b', c') :: p2AddTerm a b c rest

def p2Add (p q : Poly2) : Poly2 :=
  q.foldl (fun acc (a, b, c) => p2AddTerm a b c acc) p

def p2Scale (s : Int) (p : Poly2) : Poly2 :=
  if s == 0 then []
  else p.foldl (fun acc (a, b, c) => p2AddTerm a b (s * c) acc) []

def p2Mul (p q : Poly2) : Poly2 :=
  p.foldl (fun acc (a1, b1, c1) =>
    q.foldl (fun acc2 (a2, b2, c2) => p2AddTerm (a1 + a2) (b1 + b2) (c1 * c2) acc2) acc) []

def p2Const (c : Int) : Poly2 := if c == 0 then [] else [(0, 0, c)]
def p2U : Poly2 := [(1, 0, 1)]
def p2V : Poly2 := [(0, 1, 1)]
def p2UmV : Poly2 := [(0, 1, -1), (1, 0, 1)]

/-- Sparse 27x27 matrix of Poly2 (list of 27 rows, each a list of (col, Poly2)). -/
abbrev SparseMat27 := List (List (Nat × Poly2))

def addSparseEntry (col : Nat) (p : Poly2) : List (Nat × Poly2) → List (Nat × Poly2)
  | [] => if p.isEmpty then [] else [(col, p)]
  | (c', p') :: rest =>
    if col == c' then
      let s := p2Add p p'
      if s.isEmpty then rest else (c', s) :: rest
    else if col < c' then
      if p.isEmpty then (c', p') :: rest else (col, p) :: (c', p') :: rest
    else
      (c', p') :: addSparseEntry col p rest

def sparseMul27 (A B : SparseMat27) : SparseMat27 :=
  let getRow (M : SparseMat27) (k : Nat) : List (Nat × Poly2) := M.getD k []
  A.map (fun rowA =>
    rowA.foldl (fun accRow (k, aik) =>
      (getRow B k).foldl (fun accRow2 (j, bkj) =>
        addSparseEntry j (p2Mul aik bkj) accRow2) accRow) [])

def rLS_poly (x : Poly2) (i j : Fin 9) : Poly2 :=
  let diag := if i == j then x else []
  p2Add diag (p2Const (pSwapInt i j))

def rTB6_poly (x : Poly2) (i j : Fin 9) : Poly2 :=
  let c2 := p2Mul (p2Add x (p2Const 1)) (p2Add x (p2Const 2))
  let c1 := p2Mul (p2Add x (p2Const 1)) (p2Add x (p2Const (-2)))
  let c0 := p2Mul (p2Add x (p2Const (-1))) (p2Add x (p2Const (-2)))
  p2Add (p2Add (p2Scale (sixP2Int i j) c2) (p2Scale (sixP1Int i j) c1)) (p2Scale (sixP0Int i j) c0)

def embed12_sparse (M : Fin 9 → Fin 9 → Poly2) : SparseMat27 :=
  (List.finRange 27).map (fun i =>
    let a := i.val / 3; let c := i.val % 3
    (List.finRange 9).foldl (fun acc b =>
      addSparseEntry (b.val * 3 + c) (M ⟨a, by omega⟩ b) acc) [])

def embed23_sparse (M : Fin 9 → Fin 9 → Poly2) : SparseMat27 :=
  (List.finRange 27).map (fun i =>
    let a := i.val / 9; let c := i.val % 9
    (List.finRange 9).foldl (fun acc d =>
      addSparseEntry (a * 9 + d.val) (M ⟨c, by omega⟩ d) acc) [])

def embed13_sparse (M : Fin 9 → Fin 9 → Poly2) : SparseMat27 :=
  (List.finRange 27).map (fun i =>
    let i1 := i.val / 9; let i2 := (i.val / 3) % 3; let i3 := i.val % 3
    (List.finRange 9).foldl (fun acc bd =>
      let j1 := bd.val / 3; let j3 := bd.val % 3
      addSparseEntry (j1 * 9 + i2 * 3 + j3) (M ⟨i1 * 3 + i3, by omega⟩ bd) acc) [])

def checkYbePoly (rPoly : Poly2 → Fin 9 → Fin 9 → Poly2) : Bool :=
  let r12 := embed12_sparse (rPoly p2UmV)
  let r13 := embed13_sparse (rPoly p2U)
  let r23 := embed23_sparse (rPoly p2V)
  let lhs := sparseMul27 (sparseMul27 r12 r13) r23
  let rhs := sparseMul27 (sparseMul27 r23 r13) r12
  lhs == rhs

/-- Pure-kernel symbolic bivariate polynomial YBE certificate for SU(3) Lai-Sutherland R(u) = uI + P. -/
theorem ybe_lai_sutherland_poly_exact : checkYbePoly rLS_poly = true := by decide

/-- Pure-kernel symbolic bivariate polynomial YBE certificate for fused Spin-1 Takhtajan-Babujian R_TB(u) (degree 6 in u,v). -/
theorem ybe_takhtajan_babujian_poly_exact : checkYbePoly rTB6_poly = true := by decide

/-- Spin-1 Temperley-Lieb algebra relations: e1^2 = 3 e1, e1 e2 e1 = e1, e2 e1 e2 = e2. -/
def checkTL : Bool :=
  let e1i (i j : Fin 27) : Int :=
    let a := i.val / 3; let c := i.val % 3
    let b := j.val / 3; let d := j.val % 3
    if c == d then sdots2Int ⟨a, by omega⟩ ⟨b, by omega⟩ - eye9Int ⟨a, by omega⟩ ⟨b, by omega⟩ else 0
  let e2i (i j : Fin 27) : Int :=
    let a := i.val / 9; let c := i.val % 9
    let b := j.val / 9; let d := j.val % 9
    if a == b then sdots2Int ⟨c, by omega⟩ ⟨d, by omega⟩ - eye9Int ⟨c, by omega⟩ ⟨d, by omega⟩ else 0
  let mul (A B : Fin 27 → Fin 27 → Int) (i j : Fin 27) : Int :=
    (List.finRange 27).foldl (fun acc k => acc + A i k * B k j) 0
  let e1sq := mul e1i e1i
  let e121 := mul (mul e1i e2i) e1i
  let e212 := mul (mul e2i e1i) e2i
  (List.finRange 27).all (fun i =>
    (List.finRange 27).all (fun j =>
      e1sq i j == 3 * e1i i j && e121 i j == e1i i j && e212 i j == e2i i j))

theorem temperley_lieb_relations_exact : checkTL = true := by decide

-- ============================================================
-- THEOREM 4: Exact Rational LDL^T SOS Bridge & All 5 Bounds
-- ============================================================

/-- General algebraic bridge: if M = L * diag(D) * L^T with D >= 0,
    then for EVERY vector x : Fin 27 -> Q, x^T M x >= 0. -/
theorem ldlt_implies_psd (M L : Fin 27 → Fin 27 → Q) (D : Fin 27 → Q)
    (hD : ∀ k : Fin 27, Q.le Q.zero (D k))
    (hRecon : ∀ i j : Fin 27, Q.eq (M i j) (Q.sumFin (fun k : Fin 27 => L i k * D k * L j k))) :
    ∀ x : Fin 27 → Q, Q.le Q.zero (quadForm27 M x) := by
  intro x
  have h1 : Q.eq (quadForm27 M x)
      (Q.sumFin (fun i : Fin 27 => Q.sumFin (fun j : Fin 27 =>
        Q.sumFin (fun k : Fin 27 => x i * (L i k * D k * L j k) * x j)))) := by
    unfold quadForm27
    apply Q.sumFin_congr; intro i
    apply Q.sumFin_congr; intro j
    have hmul1 : Q.eq (x i * M i j * x j) (x i * Q.sumFin (fun k => L i k * D k * L j k) * x j) :=
      Q.mul_congr (Q.mul_congr (Q.eq_refl _) (hRecon i j)) (Q.eq_refl _)
    have hmul2 : Q.eq (x i * Q.sumFin (fun k => L i k * D k * L j k))
                      (Q.sumFin (fun k => x i * (L i k * D k * L j k))) :=
      Q.sumFin_mul_left (x i) _
    have hmul3 : Q.eq (Q.sumFin (fun k => x i * (L i k * D k * L j k)) * x j)
                      (Q.sumFin (fun k => x i * (L i k * D k * L j k) * x j)) :=
      Q.sumFin_mul_right _ (x j)
    exact Q.eq_trans hmul1 (Q.eq_trans (Q.mul_congr hmul2 (Q.eq_refl _)) hmul3)
  have h2 : Q.eq (Q.sumFin (fun i : Fin 27 => Q.sumFin (fun j : Fin 27 =>
                    Q.sumFin (fun k : Fin 27 => x i * (L i k * D k * L j k) * x j))))
                 (Q.sumFin (fun k : Fin 27 => Q.sumFin (fun i : Fin 27 =>
                    Q.sumFin (fun j : Fin 27 => x i * (L i k * D k * L j k) * x j)))) := by
    have hinner : Q.eq (Q.sumFin (fun i : Fin 27 => Q.sumFin (fun j : Fin 27 =>
                          Q.sumFin (fun k : Fin 27 => x i * (L i k * D k * L j k) * x j))))
                       (Q.sumFin (fun i : Fin 27 => Q.sumFin (fun k : Fin 27 =>
                          Q.sumFin (fun j : Fin 27 => x i * (L i k * D k * L j k) * x j)))) :=
      Q.sumFin_congr (fun i => Q.sumFin_swap (fun j k => x i * (L i k * D k * L j k) * x j))
    exact Q.eq_trans hinner (Q.sumFin_swap (fun i k => Q.sumFin (fun j => x i * (L i k * D k * L j k) * x j)))
  have h3 : Q.eq (Q.sumFin (fun k : Fin 27 => Q.sumFin (fun i : Fin 27 =>
                    Q.sumFin (fun j : Fin 27 => x i * (L i k * D k * L j k) * x j))))
                 (Q.sumFin (fun k : Fin 27 =>
                    D k * (Q.sumFin (fun i : Fin 27 => L i k * x i) *
                           Q.sumFin (fun j : Fin 27 => L j k * x j)))) := by
    apply Q.sumFin_congr; intro k
    let s : Q := Q.sumFin (fun j : Fin 27 => L j k * x j)
    have hstep1 : Q.eq (D k * (Q.sumFin (fun i => L i k * x i) * s))
                       (Q.sumFin (fun i => D k * (L i k * x i * s))) := by
      have ha := Q.sumFin_mul_right (fun i => L i k * x i) s
      have hb := Q.sumFin_mul_left (D k) (fun i => L i k * x i * s)
      exact Q.eq_trans (Q.mul_congr (Q.eq_refl _) ha) hb
    have hstep2 : Q.eq (Q.sumFin (fun i => D k * (L i k * x i * s)))
                       (Q.sumFin (fun i => Q.sumFin (fun j => x i * (L i k * D k * L j k) * x j))) := by
      apply Q.sumFin_congr; intro i
      have hc := Q.sumFin_mul_left (D k * (L i k * x i)) (fun j => L j k * x j)
      have hd : Q.eq (D k * (L i k * x i * s)) (D k * (L i k * x i) * s) := by
        unfold Q.eq; simp only [HMul.hMul, Mul.mul, Q.mul]; grind
      have he : Q.eq (Q.sumFin (fun j => D k * (L i k * x i) * (L j k * x j)))
                     (Q.sumFin (fun j => x i * (L i k * D k * L j k) * x j)) :=
        Q.sumFin_congr (fun j => by
          unfold Q.eq; simp only [HMul.hMul, Mul.mul, Q.mul]; grind)
      exact Q.eq_trans hd (Q.eq_trans hc he)
    exact Q.eq_symm (Q.eq_trans hstep1 hstep2)
  have hsum_nonneg : Q.le Q.zero (Q.sumFin (fun k : Fin 27 =>
      D k * (Q.sumFin (fun i : Fin 27 => L i k * x i) *
             Q.sumFin (fun j : Fin 27 => L j k * x j)))) := by
    apply Q.sumFin_nonneg; intro k
    exact Q.mul_nonneg (hD k) (Q.sq_nonneg _)
  exact Q.le_congr_right hsum_nonneg (Q.eq_symm (Q.eq_trans h1 (Q.eq_trans h2 h3)))

/-- Decidable exact rational checker for a 27x27 LDL^T certificate. -/
def checkLdlt27 (j1 j2 elb : Q) (c : LdltCert27) : Bool :=
  let dOk := (List.finRange 27).all (fun k => Q.leb Q.zero (c.getD k))
  let reconOk := (List.finRange 27).all (fun i =>
    (List.finRange 27).all (fun j =>
      let rhs := Q.sumFin (fun k : Fin 27 => c.getL i k * c.getD k * c.getL j k)
      Q.eqb (H3Shifted j1 j2 elb i j) rhs))
  dOk && reconOk

theorem psd_of_checkLdlt27 (j1 j2 elb : Q) (c : LdltCert27)
    (h : checkLdlt27 j1 j2 elb c = true) :
    ∀ x : Fin 27 → Q, Q.le Q.zero (quadForm27 (H3Shifted j1 j2 elb) x) := by
  unfold checkLdlt27 at h
  have hpair := Bool.and_eq_true_iff.mp h
  have hD : ∀ k : Fin 27, Q.le Q.zero (c.getD k) := fun k =>
    Q.le_of_leb (List.all_eq_true.mp hpair.1 k (List.mem_finRange k))
  have hRecon : ∀ i j : Fin 27,
      Q.eq (H3Shifted j1 j2 elb i j) (Q.sumFin (fun k : Fin 27 => c.getL i k * c.getD k * c.getL j k)) := by
    intro i j
    have hi := List.all_eq_true.mp hpair.2 i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    exact Q.eq_of_eqb hj
  exact ldlt_implies_psd (H3Shifted j1 j2 elb) c.getL c.getD hD hRecon

theorem blbq_sos_bound_tb :
    ∀ x : Fin 27 → Q, Q.le Q.zero (quadForm27 (H3Shifted Q.one (Q.ofInt (-1)) (Q.frac (-22) 5)) x) :=
  psd_of_checkLdlt27 Q.one (Q.ofInt (-1)) (Q.frac (-22) 5) certTB (by decide)

theorem blbq_sos_bound_haldane :
    ∀ x : Fin 27 → Q, Q.le Q.zero (quadForm27 (H3Shifted Q.one Q.zero (Q.frac (-3) 2)) x) :=
  psd_of_checkLdlt27 Q.one Q.zero (Q.frac (-3) 2) certHal (by decide)

theorem blbq_sos_bound_aklt :
    ∀ x : Fin 27 → Q, Q.le Q.zero (quadForm27 (H3Shifted Q.one (Q.frac 1 3) (Q.frac (-2) 3)) x) :=
  psd_of_checkLdlt27 Q.one (Q.frac 1 3) (Q.frac (-2) 3) certAKLT (by decide)

theorem blbq_sos_bound_ls :
    ∀ x : Fin 27 → Q, Q.le Q.zero (quadForm27 (H3Shifted Q.one Q.one Q.zero) x) :=
  psd_of_checkLdlt27 Q.one Q.one Q.zero certLS3 (by decide)

theorem blbq_sos_bound_tl :
    ∀ x : Fin 27 → Q, Q.le Q.zero (quadForm27 (H3Shifted Q.zero (Q.ofInt (-1)) (Q.ofInt (-3))) x) :=
  psd_of_checkLdlt27 Q.zero (Q.ofInt (-1)) (Q.ofInt (-3)) certTL (by decide)

def checkSingletKernel : Bool :=
  (List.finRange 27).all (fun i =>
    Q.eqb (Q.sumFin (fun j : Fin 27 => H3 Q.one Q.one i j * psiSinglet j)) Q.zero)

theorem ls3_singlet_in_kernel :
    ∀ i : Fin 27, Q.eq (Q.sumFin (fun j : Fin 27 => H3 Q.one Q.one i j * psiSinglet j)) Q.zero := by
  have h : checkSingletKernel = true := by decide
  intro i
  exact Q.eq_of_eqb (List.all_eq_true.mp h i (List.mem_finRange i))

end NlinSi
