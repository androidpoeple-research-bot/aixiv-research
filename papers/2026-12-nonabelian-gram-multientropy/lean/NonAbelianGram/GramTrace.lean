import NonAbelianGram.GaussianInt

/-!
# Spectral-Free Gram-Matrix Trace Inequalities (`Init`-Only)
Proves Theorem 1's core algebraic inequalities for every finite-dimensional
Gram matrix `K = M * M^dagger` over `GInt` and every positive integer power `m = k + 1 >= 1`:
1. Exact Lagrange 2x2 minor identity & `|K_{ij}|^2 <= K_{ii} * K_{jj}`.
2. Unconditional reality `Im(Tr(K^{k+1})) = 0` and non-negativity `0 <= Re(Tr(K^{k+1}))`.
3. Unconditional subgroup-index upper bound `Re(Tr(K^{k+1})) <= (Re(Tr(K)))^{k+1}`.
-/

namespace NonAbelianGram

def intSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => intSum k f + f k

def gSum : Nat → (Nat → GInt) → GInt
  | 0, _ => 0
  | k + 1, f => gSum k f + f k

theorem gSum_re (n : Nat) (f : Nat → GInt) : (gSum n f).re = intSum n (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [gSum, intSum, ih]

theorem gSum_im (n : Nat) (f : Nat → GInt) : (gSum n f).im = intSum n (fun i => (f i).im) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [gSum, intSum, ih]

theorem gSum_congr (n : Nat) {f g : Nat → GInt} (h : ∀ i, i < n → f i = g i) :
    gSum n f = gSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [gSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem intSum_congr (n : Nat) {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    intSum n f = intSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem intSum_zero (n : Nat) : intSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [intSum, ih]

theorem intSum_nonneg (n : Nat) {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ intSum n f := by
  induction n with
  | zero => simp [intSum]
  | succ k ih =>
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    simp only [intSum]
    omega

theorem intSum_le_intSum (n : Nat) {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    intSum n f ≤ intSum n g := by
  induction n with
  | zero => simp [intSum]
  | succ k ih =>
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    simp only [intSum]
    omega

theorem intSum_add (n : Nat) (f g : Nat → Int) :
    intSum n (fun i => f i + g i) = intSum n f + intSum n g := by
  induction n with
  | zero => simp [intSum]
  | succ k ih => simp only [intSum, ih]; omega

theorem intSum_sub (n : Nat) (f g : Nat → Int) :
    intSum n (fun i => f i - g i) = intSum n f - intSum n g := by
  induction n with
  | zero => simp [intSum]
  | succ k ih => simp only [intSum, ih]; omega

theorem intSum_neg (n : Nat) (f : Nat → Int) :
    intSum n (fun i => -f i) = -intSum n f := by
  induction n with
  | zero => simp [intSum]
  | succ k ih => simp only [intSum, ih]; omega

theorem intSum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    intSum n (fun i => c * f i) = c * intSum n f := by
  induction n with
  | zero => simp [intSum]
  | succ k ih => simp only [intSum, ih, Int.mul_add]

theorem intSum_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    intSum n (fun i => f i * c) = intSum n f * c := by
  induction n with
  | zero => simp [intSum]
  | succ k ih => simp only [intSum, ih, Int.add_mul]

theorem intSum_swap (m n : Nat) (f : Nat → Nat → Int) :
    intSum m (fun i => intSum n (fun j => f i j)) =
    intSum n (fun j => intSum m (fun i => f i j)) := by
  induction m with
  | zero => simp [intSum, intSum_zero]
  | succ k ih => simp only [intSum, ih, intSum_add]

theorem gSum_add (n : Nat) (f g : Nat → GInt) :
    gSum n (fun i => f i + g i) = gSum n f + gSum n g := by
  apply GInt.ext <;> simp [gSum_re, gSum_im, intSum_add]

theorem gSum_mul_left (n : Nat) (c : GInt) (f : Nat → GInt) :
    gSum n (fun i => c * f i) = c * gSum n f := by
  induction n with
  | zero => simp [gSum, GInt.mul_zero]
  | succ k ih => simp only [gSum, ih, GInt.left_distrib]

theorem gSum_mul_right (n : Nat) (f : Nat → GInt) (c : GInt) :
    gSum n (fun i => f i * c) = gSum n f * c := by
  induction n with
  | zero => simp [gSum, GInt.zero_mul]
  | succ k ih => simp only [gSum, ih, GInt.right_distrib]

theorem gSum_conj (n : Nat) (f : Nat → GInt) :
    (gSum n f).conj = gSum n (fun i => (f i).conj) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [gSum, GInt.conj_add, ih]

theorem gSum_swap (m n : Nat) (f : Nat → Nat → GInt) :
    gSum m (fun i => gSum n (fun j => f i j)) =
    gSum n (fun j => gSum m (fun i => f i j)) := by
  apply GInt.ext
  · simp only [gSum_re]; exact intSum_swap m n _
  · simp only [gSum_im]; exact intSum_swap m n _

/-! ### Matrices, Gram Matrices, and Positive Matrix Powers -/

abbrev Mat := Nat → Nat → GInt

def matMul (mid : Nat) (A B : Mat) : Mat := fun i j => gSum mid (fun k => A i k * B k j)
def matAdj (A : Mat) : Mat := fun i j => (A j i).conj
def matTrace (n : Nat) (A : Mat) : GInt := gSum n (fun i => A i i)
def gramMat (r : Nat) (M : Mat) : Mat := matMul r M (matAdj M)

/-- `matPowPos n A k` represents `A^(k+1)` (for `k = 0`, `A^1 = A`). -/
def matPowPos (n : Nat) (A : Mat) : Nat → Mat
  | 0 => A
  | k + 1 => matMul n (matPowPos n A k) A

theorem matMul_assoc (p q : Nat) (A B C : Mat) :
    matMul q (matMul p A B) C = matMul p A (matMul q B C) := by
  funext i j
  simp only [matMul]
  calc gSum q (fun l => gSum p (fun k => A i k * B k l) * C l j)
      = gSum q (fun l => gSum p (fun k => (A i k * B k l) * C l j)) := by
          apply gSum_congr; intro l _; rw [← gSum_mul_right]
    _ = gSum p (fun k => gSum q (fun l => (A i k * B k l) * C l j)) := gSum_swap q p _
    _ = gSum p (fun k => gSum q (fun l => A i k * (B k l * C l j))) := by
          apply gSum_congr; intro k _; apply gSum_congr; intro l _; exact GInt.mul_assoc _ _ _
    _ = gSum p (fun k => A i k * gSum q (fun l => B k l * C l j)) := by
          apply gSum_congr; intro k _; rw [gSum_mul_left]

theorem matAdj_matMul (mid : Nat) (A B : Mat) :
    matAdj (matMul mid A B) = matMul mid (matAdj B) (matAdj A) := by
  funext i j
  simp only [matAdj, matMul, gSum_conj]
  apply gSum_congr
  intro k _
  rw [GInt.conj_mul, GInt.mul_comm]

theorem matAdj_invol (A : Mat) : matAdj (matAdj A) = A := by
  funext i j; simp [matAdj, GInt.conj_conj]

theorem matAdj_gramMat (r : Nat) (M : Mat) : matAdj (gramMat r M) = gramMat r M := by
  unfold gramMat
  rw [matAdj_matMul, matAdj_invol]

theorem matPowPos_succ_left (n : Nat) (A : Mat) (k : Nat) :
    matPowPos n A (k + 1) = matMul n A (matPowPos n A k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc matPowPos n A (k + 2)
        = matMul n (matPowPos n A (k + 1)) A := rfl
      _ = matMul n (matMul n A (matPowPos n A k)) A := by rw [ih]
      _ = matMul n A (matMul n (matPowPos n A k) A) := matMul_assoc n n A (matPowPos n A k) A
      _ = matMul n A (matPowPos n A (k + 1)) := rfl

theorem matAdj_matPowPos (n : Nat) (A : Mat) (hA : matAdj A = A) (k : Nat) :
    matAdj (matPowPos n A k) = matPowPos n A k := by
  induction k with
  | zero => exact hA
  | succ k ih =>
    simp only [matPowPos]
    rw [matAdj_matMul, ih, hA, ← matPowPos_succ_left]; rfl

theorem matPowPos_add (n : Nat) (A : Mat) (a b : Nat) :
    matPowPos n A (a + b + 1) = matMul n (matPowPos n A a) (matPowPos n A b) := by
  induction b with
  | zero => simp [matPowPos]
  | succ b ih =>
    have hidx : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
    rw [hidx, matPowPos, ih, matMul_assoc]
    rfl

/-! ### Part 1: Unconditional Reality & Non-Negativity of `Tr(K^{k+1})` -/

theorem gram_diag_re (r : Nat) (M : Mat) (i : Nat) :
    (gramMat r M i i).re = intSum r (fun k => (M i k).normSq) := by
  simp only [gramMat, matMul, matAdj, gSum_re]
  apply intSum_congr
  intro k _
  exact GInt.re_mul_conj (M i k)

theorem gram_diag_im (r : Nat) (M : Mat) (i : Nat) :
    (gramMat r M i i).im = 0 := by
  simp only [gramMat, matMul, matAdj, gSum_im]
  have h : intSum r (fun k => (M i k * (M i k).conj).im) = intSum r (fun _ => 0) := by
    apply intSum_congr; intro k _; exact GInt.im_mul_conj (M i k)
  rw [h, intSum_zero]

theorem gram_diag_re_nonneg (r : Nat) (M : Mat) (i : Nat) :
    0 ≤ (gramMat r M i i).re := by
  rw [gram_diag_re]
  exact intSum_nonneg r (fun k _ => GInt.normSq_nonneg (M i k))

theorem matTrace_gram_re_nonneg (n r : Nat) (A : Mat) :
    0 ≤ (matTrace n (gramMat r A)).re := by
  simp only [matTrace, gSum_re]
  exact intSum_nonneg n (fun i _ => gram_diag_re_nonneg r A i)

theorem matTrace_gram_im_zero (n r : Nat) (A : Mat) :
    (matTrace n (gramMat r A)).im = 0 := by
  simp only [matTrace, gSum_im]
  have h : intSum n (fun i => (gramMat r A i i).im) = intSum n (fun _ => 0) := by
    apply intSum_congr; intro i _; exact gram_diag_im r A i
  rw [h, intSum_zero]

theorem gram_trace_pow_nonneg_and_real (n r : Nat) (M : Mat) (k : Nat) :
    0 ≤ (matTrace n (matPowPos n (gramMat r M) k)).re ∧
    (matTrace n (matPowPos n (gramMat r M) k)).im = 0 := by
  let K := gramMat r M
  have hK : matAdj K = K := matAdj_gramMat r M
  cases hk : k % 2 with
  | zero =>
    -- k = 2p => k + 1 = 2p + 1 (odd power)
    by_cases h0 : k = 0
    · subst h0
      exact ⟨matTrace_gram_re_nonneg n r M, matTrace_gram_im_zero n r M⟩
    · have hp : k = (k / 2 - 1) + (k / 2 - 1) + 2 := by omega
      let p := k / 2 - 1
      let P := matPowPos n K p
      have hP : matAdj P = P := matAdj_matPowPos n K hK p
      -- K^{2p+3} = P * K * P = P * (M * M^†) * P^† = (P * M) * (P * M)^†
      have hfac : matPowPos n K k = gramMat r (matMul n P M) := by
        have hstep1 : matPowPos n K k = matMul n (matPowPos n K (p + p + 1)) K := by
          have hk' : k = (p + p + 1) + 1 := by omega
          rw [hk', matPowPos]
        rw [hstep1, matPowPos_add]
        -- matMul n (matMul n P P) K = matMul n P (matMul n K P)? Wait: use matPowPos_succ_left!
        have hcomm : matMul n (matMul n P P) K = matMul n P (matMul n K P) := by
          rw [matMul_assoc]
          have hKP : matMul n P K = matMul n K P := by
            calc matMul n P K = matPowPos n K (p + 1) := rfl
              _ = matMul n K P := matPowPos_succ_left n K p
          rw [hKP]
        rw [hcomm]
        have hKdef : K = matMul r M (matAdj M) := rfl
        rw [hKdef]
        unfold gramMat
        rw [matAdj_matMul, hP, matMul_assoc, matMul_assoc]
      rw [hfac]
      exact ⟨matTrace_gram_re_nonneg n r (matMul n P M), matTrace_gram_im_zero n r (matMul n P M)⟩
  | succ rem =>
    -- k = 2p + 1 => k + 1 = 2p + 2 (even power): K^{2p+2} = K^{p+1} * (K^{p+1})^†
    have hp : k = (k / 2) + (k / 2) + 1 := by omega
    let p := k / 2
    let P := matPowPos n K p
    have hP : matAdj P = P := matAdj_matPowPos n K hK p
    have hfac : matPowPos n K k = gramMat n P := by
      rw [hp, matPowPos_add]
      unfold gramMat
      rw [hP]
    rw [hfac]
    exact ⟨matTrace_gram_re_nonneg n n P, matTrace_gram_im_zero n n P⟩

/-! ### Part 2: Exact Lagrange 2x2 Minor Identity & Spectral-Free Upper Bound -/

theorem lagrange_term_identity (a b c d : GInt) :
    (a * d - b * c).normSq =
      a.normSq * d.normSq + b.normSq * c.normSq - 2 * ((a * c.conj) * (b * d.conj).conj).re := by
  rw [GInt.sos_diff_identity, GInt.normSq_mul, GInt.normSq_mul]
  have hre : ((a * d) * (b * c).conj).re = ((a * c.conj) * (b * d.conj).conj).re := by
    have heq : (a * d) * (b * c).conj = (a * c.conj) * (b * d.conj).conj := by
      rw [GInt.conj_mul, GInt.conj_mul, GInt.conj_conj]
      calc (a * d) * (b.conj * c.conj) = a * (d * (b.conj * c.conj)) := GInt.mul_assoc _ _ _
        _ = a * ((b.conj * c.conj) * d) := by rw [GInt.mul_comm d]
        _ = a * (b.conj * (c.conj * d)) := by rw [GInt.mul_assoc]
        _ = a * ((c.conj * d) * b.conj) := by rw [GInt.mul_comm b.conj]
        _ = a * (c.conj * (d * b.conj)) := by rw [GInt.mul_assoc]
        _ = (a * c.conj) * (d * b.conj) := by rw [← GInt.mul_assoc]
        _ = (a * c.conj) * (b.conj * d) := by rw [GInt.mul_comm d b.conj]
    rw [heq]
  rw [hre]

theorem gram_lagrange_minor (r : Nat) (M : Mat) (i j : Nat) :
    2 * ((gramMat r M i i).re * (gramMat r M j j).re - (gramMat r M i j).normSq) =
    intSum r (fun k => intSum r (fun l => (M i k * M j l - M i l * M j k).normSq)) := by
  have h1 : intSum r (fun k => intSum r (fun l => (M i k * M j l - M i l * M j k).normSq)) =
      intSum r (fun k => intSum r (fun l =>
        (M i k).normSq * (M j l).normSq + (M i l).normSq * (M j k).normSq
        - 2 * ((M i k * (M j k).conj) * (M i l * (M j l).conj).conj).re)) := by
    apply intSum_congr; intro k _; apply intSum_congr; intro l _
    exact lagrange_term_identity (M i k) (M i l) (M j k) (M j l)
  rw [h1]
  have hsplit : ∀ k, intSum r (fun l =>
      (M i k).normSq * (M j l).normSq + (M i l).normSq * (M j k).normSq
      - 2 * ((M i k * (M j k).conj) * (M i l * (M j l).conj).conj).re) =
      intSum r (fun l => (M i k).normSq * (M j l).normSq)
      + intSum r (fun l => (M i l).normSq * (M j k).normSq)
      - 2 * intSum r (fun l => ((M i k * (M j k).conj) * (M i l * (M j l).conj).conj).re) := by
    intro k
    rw [intSum_sub, intSum_add]; congr 1; exact intSum_mul_left r 2 _
  rw [intSum_congr r (fun k _ => hsplit k), intSum_sub, intSum_add, intSum_mul_left]
  -- Term A: sum_k sum_l |M_ik|^2 |M_jl|^2 = (gram i i).re * (gram j j).re
  have hA : intSum r (fun k => intSum r (fun l => (M i k).normSq * (M j l).normSq)) =
      (gramMat r M i i).re * (gramMat r M j j).re := by
    rw [gram_diag_re, gram_diag_re]
    calc intSum r (fun k => intSum r (fun l => (M i k).normSq * (M j l).normSq))
        = intSum r (fun k => (M i k).normSq * intSum r (fun l => (M j l).normSq)) := by
            apply intSum_congr; intro k _; exact intSum_mul_left r _ _
      _ = intSum r (fun k => (M i k).normSq) * intSum r (fun l => (M j l).normSq) :=
            intSum_mul_right r _ _
  -- Term B: sum_k sum_l |M_il|^2 |M_jk|^2 = (gram i i).re * (gram j j).re
  have hB : intSum r (fun k => intSum r (fun l => (M i l).normSq * (M j k).normSq)) =
      (gramMat r M i i).re * (gramMat r M j j).re := by
    rw [intSum_swap]
    exact hA
  -- Term C: sum_k sum_l Re(u_k * u_l.conj) = (gram i j).normSq
  have hC : intSum r (fun k => intSum r (fun l =>
      ((M i k * (M j k).conj) * (M i l * (M j l).conj).conj).re)) = (gramMat r M i j).normSq := by
    let u : Nat → GInt := fun k => M i k * (M j k).conj
    have hg : gramMat r M i j = gSum r u := rfl
    rw [hg, ← GInt.re_mul_conj (gSum r u), gSum_conj, ← gSum_mul_right]
    rw [gSum_re]
    apply intSum_congr; intro k _
    rw [← gSum_mul_left, gSum_re]
  rw [hA, hB, hC]
  omega

theorem gram_minor_nonneg (r : Nat) (M : Mat) (i j : Nat) :
    (gramMat r M i j).normSq ≤ (gramMat r M i i).re * (gramMat r M j j).re := by
  have h := gram_lagrange_minor r M i j
  have hnn : 0 ≤ intSum r (fun k => intSum r (fun l => (M i k * M j l - M i l * M j k).normSq)) :=
    intSum_nonneg r (fun k _ => intSum_nonneg r (fun l _ => GInt.normSq_nonneg _))
  omega

/-- Auxiliary weighted cycle sum representing `acc * (K^(steps+1))_{cur, start}`. -/
def weightedPow (n : Nat) (K : Mat) : Nat → GInt → Nat → Nat → GInt
  | 0, acc, cur, start => acc * K cur start
  | steps + 1, acc, cur, start => gSum n (fun nxt => weightedPow n K steps (acc * K cur nxt) nxt start)

theorem weightedPow_eq_mul_matPowPos (n : Nat) (K : Mat) (steps : Nat) :
    ∀ acc cur start, weightedPow n K steps acc cur start = acc * matPowPos n K steps cur start := by
  induction steps with
  | zero => intro acc cur start; rfl
  | succ steps ih =>
    intro acc cur start
    simp only [weightedPow]
    rw [matPowPos_succ_left]
    simp only [matMul]
    rw [← gSum_mul_left]
    apply gSum_congr
    intro nxt _
    rw [ih, GInt.mul_assoc]

theorem int_pow_nonneg {a : Int} (ha : 0 ≤ a) (m : Nat) : 0 ≤ a ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih ha

theorem weightedPow_re_le (n r : Nat) (M : Mat) (steps : Nat) :
    ∀ (acc : GInt) (B : Int) (cur start : Nat),
      0 ≤ B →
      acc.normSq * (gramMat r M cur cur).re * (gramMat r M start start).re ≤ B * B →
      (weightedPow n (gramMat r M) steps acc cur start).re ≤
        B * ((matTrace n (gramMat r M)).re) ^ steps := by
  let K := gramMat r M
  let D := (matTrace n K).re
  have hD : 0 ≤ D := matTrace_gram_re_nonneg n r M
  induction steps with
  | zero =>
    intro acc B cur start hB hInv
    simp only [weightedPow, Int.pow_zero, Int.mul_one]
    have hsq : (acc * K cur start).re * (acc * K cur start).re ≤ B * B := by
      have h1 := GInt.re_sq_le_normSq (acc * K cur start)
      have h2 := GInt.normSq_mul acc (K cur start)
      have h3 := gram_minor_nonneg r M cur start
      have h4 := GInt.normSq_nonneg acc
      have h5 : acc.normSq * (K cur start).normSq ≤ acc.normSq * ((K cur cur).re * (K start start).re) :=
        Int.mul_le_mul_of_nonneg_left h3 h4
      have hassoc : acc.normSq * ((K cur cur).re * (K start start).re) =
          acc.normSq * (gramMat r M cur cur).re * (gramMat r M start start).re := by
        rw [Int.mul_assoc]
      omega
    exact GInt.int_le_of_sq_le_sq hB hsq
  | succ steps ih =>
    intro acc B cur start hB hInv
    simp only [weightedPow, gSum_re]
    have hterm : ∀ nxt, nxt < n →
        (weightedPow n K steps (acc * K cur nxt) nxt start).re ≤
          (B * (K nxt nxt).re) * D ^ steps := by
      intro nxt _
      have hKnxt : 0 ≤ (K nxt nxt).re := gram_diag_re_nonneg r M nxt
      have hB' : 0 ≤ B * (K nxt nxt).re := Int.mul_nonneg hB hKnxt
      have hInv' : (acc * K cur nxt).normSq * (K nxt nxt).re * (K start start).re ≤
          (B * (K nxt nxt).re) * (B * (K nxt nxt).re) := by
        rw [GInt.normSq_mul]
        have hmin := gram_minor_nonneg r M cur nxt
        have hacc := GInt.normSq_nonneg acc
        have hKst := gram_diag_re_nonneg r M start
        have hmul1 : acc.normSq * (K cur nxt).normSq ≤ acc.normSq * ((K cur cur).re * (K nxt nxt).re) :=
          Int.mul_le_mul_of_nonneg_left hmin hacc
        have hmul2 : acc.normSq * (K cur nxt).normSq * (K nxt nxt).re ≤
            acc.normSq * ((K cur cur).re * (K nxt nxt).re) * (K nxt nxt).re :=
          Int.mul_le_mul_of_nonneg_right hmul1 hKnxt
        have hmul3 : acc.normSq * (K cur nxt).normSq * (K nxt nxt).re * (K start start).re ≤
            acc.normSq * ((K cur cur).re * (K nxt nxt).re) * (K nxt nxt).re * (K start start).re :=
          Int.mul_le_mul_of_nonneg_right hmul2 hKst
        have hrearr : acc.normSq * ((K cur cur).re * (K nxt nxt).re) * (K nxt nxt).re * (K start start).re =
            (acc.normSq * (K cur cur).re * (K start start).re) * ((K nxt nxt).re * (K nxt nxt).re) := by
          calc acc.normSq * ((K cur cur).re * (K nxt nxt).re) * (K nxt nxt).re * (K start start).re
              = (acc.normSq * (K cur cur).re) * ((K nxt nxt).re * (K nxt nxt).re) * (K start start).re := by
                  simp [Int.mul_assoc]
            _ = (acc.normSq * (K cur cur).re) * (((K nxt nxt).re * (K nxt nxt).re) * (K start start).re) := by
                  simp [Int.mul_assoc]
            _ = (acc.normSq * (K cur cur).re) * ((K start start).re * ((K nxt nxt).re * (K nxt nxt).re)) := by
                  rw [Int.mul_comm ((K nxt nxt).re * (K nxt nxt).re) (K start start).re]
            _ = (acc.normSq * (K cur cur).re * (K start start).re) * ((K nxt nxt).re * (K nxt nxt).re) := by
                  simp [Int.mul_assoc]
        have hsq_nn : 0 ≤ (K nxt nxt).re * (K nxt nxt).re := Int.mul_nonneg hKnxt hKnxt
        have hmul4 : (acc.normSq * (K cur cur).re * (K start start).re) * ((K nxt nxt).re * (K nxt nxt).re) ≤
            (B * B) * ((K nxt nxt).re * (K nxt nxt).re) :=
          Int.mul_le_mul_of_nonneg_right hInv hsq_nn
        have hrhs : (B * B) * ((K nxt nxt).re * (K nxt nxt).re) =
            (B * (K nxt nxt).re) * (B * (K nxt nxt).re) := by
          calc (B * B) * ((K nxt nxt).re * (K nxt nxt).re)
              = B * (B * (K nxt nxt).re) * (K nxt nxt).re := by simp [Int.mul_assoc]
            _ = B * ((K nxt nxt).re * B) * (K nxt nxt).re := by rw [Int.mul_comm B (K nxt nxt).re]
            _ = (B * (K nxt nxt).re) * (B * (K nxt nxt).re) := by simp [Int.mul_assoc]
        omega
      exact ih (acc * K cur nxt) (B * (K nxt nxt).re) nxt start hB' hInv'
    have hsum := intSum_le_intSum n hterm
    have hfactor : intSum n (fun nxt => (B * (K nxt nxt).re) * D ^ steps) = B * D ^ (steps + 1) := by
      have hDdef : intSum n (fun nxt => (K nxt nxt).re) = D := (gSum_re n (fun i => K i i)).symm
      calc intSum n (fun nxt => (B * (K nxt nxt).re) * D ^ steps)
          = intSum n (fun nxt => B * (K nxt nxt).re) * D ^ steps := intSum_mul_right n _ _
        _ = (B * intSum n (fun nxt => (K nxt nxt).re)) * D ^ steps := by rw [intSum_mul_left]
        _ = (B * D) * D ^ steps := by rw [hDdef]
        _ = B * (D * D ^ steps) := by rw [Int.mul_assoc]
        _ = B * (D ^ steps * D) := by rw [Int.mul_comm D (D ^ steps)]
        _ = B * D ^ (steps + 1) := by rw [← Int.pow_succ]
    rw [hfactor] at hsum
    exact hsum

/-- **Theorem 1 Core (Spectral-Free Gram Trace Power Inequality)**:
For every `n, r : Nat`, every `n x r` matrix `M` over `GInt`, and every `k : Nat` (power `m = k + 1 >= 1`),
`0 <= Re(Tr((M M^dagger)^{k+1})) <= (Re(Tr(M M^dagger)))^{k+1}` and `Im(Tr((M M^dagger)^{k+1})) = 0`. -/
theorem gram_trace_pow_le_pow_trace (n r : Nat) (M : Mat) (k : Nat) :
    (matTrace n (matPowPos n (gramMat r M) k)).re ≤
      ((matTrace n (gramMat r M)).re) ^ (k + 1) := by
  let K := gramMat r M
  let D := (matTrace n K).re
  simp only [matTrace, gSum_re]
  have hterm : ∀ s, s < n → (matPowPos n K k s s).re ≤ (K s s).re * D ^ k := by
    intro s _
    have heq : matPowPos n K k s s = weightedPow n K k 1 s s := by
      rw [weightedPow_eq_mul_matPowPos, GInt.one_mul]
    rw [heq]
    have hKs : 0 ≤ (K s s).re := gram_diag_re_nonneg r M s
    have hInv : (1 : GInt).normSq * (K s s).re * (K s s).re ≤ (K s s).re * (K s s).re := by
      have h1 : (1 : GInt).normSq = 1 := rfl
      rw [h1, Int.one_mul]
      exact Int.le_refl _
    exact weightedPow_re_le n r M k 1 (K s s).re s s hKs hInv
  have hsum := intSum_le_intSum n hterm
  have hDdef : intSum n (fun s => (K s s).re) = D := (gSum_re n (fun i => K i i)).symm
  have hfactor : intSum n (fun s => (K s s).re * D ^ k) = D ^ (k + 1) := by
    calc intSum n (fun s => (K s s).re * D ^ k)
        = intSum n (fun s => (K s s).re) * D ^ k := intSum_mul_right n _ _
      _ = D * D ^ k := by rw [hDdef]
      _ = D ^ k * D := Int.mul_comm D (D ^ k)
      _ = D ^ (k + 1) := by rw [← Int.pow_succ]
  rw [hfactor] at hsum
  rw [hDdef]
  exact hsum

end NonAbelianGram
