import DicyclicTransfer.BlockDecomp

/-!
# Exact Binomial Expansions & Pure-Integer Bounds for P_m(u, v)
Proves without floats or rationals (100% `Init`-only `Nat`/`Int`):
- `choose` & `fact` identities (`fact_mul_choose_le`, `fact_ge_720_pow7`, `choose_two_mul_two`)
- Exact binomial trace expansion for `As^m + Aa^m` via `SD_nat` recurrence
- Exact binomial trace expansion for `2*Bp^m - 2*Bm^m` via `4`-periodic `Np, Nm` difference
- Inductive upper bound `SD_nat (3*m) 4 j ≤ 4 * (18*m)^j` for all `m ≥ 8`
- Geometric tail bound `225 * tail ≤ 112 * (9*m^2)^m` for all `m ≥ 8`
- Unconditional `P_odd_neg_ge_27`: `P_val m (3*m) 4 < 0` for all odd `m ≥ 27`
-/

namespace DicyclicTransfer

/-! ### Binomial Coefficients & Factorials -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem choose_gt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [choose, ih (by omega : n < k), ih (by omega : n < k + 1)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [choose, ih, choose_gt (by omega : n < n + 1)]

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [choose, ih]; omega

theorem two_mul_choose_two (n : Nat) : 2 * choose n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, choose_one, Nat.mul_add, ih]
    cases n with
    | zero => rfl
    | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h2 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [h1, h2]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

theorem fact_mul_choose_le (n k : Nat) : fact k * choose n k ≤ n ^ k := by
  induction k generalizing n with
  | zero => simp [fact, choose]
  | succ k ih =>
    cases n with
    | zero => simp [choose]
    | succ n =>
      -- (k+1)! * C(n+1, k+1) = (n+1) * k! * C(n, k) ≤ (n+1) * n^k ≤ (n+1)^(k+1)
      have hident : (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
        clear ih
        induction n generalizing k with
        | zero =>
          cases k with
          | zero => rfl
          | succ k => simp [choose]
        | succ n ihn =>
          cases k with
          | zero => simp [choose, choose_one]; omega
          | succ k =>
            have h1 := ihn k
            have h2 := ihn (k + 1)
            -- (k+2)*C(n+2, k+2) = (k+2)*C(n+1, k+1) + (k+2)*C(n+1, k+2)
            -- = (k+1)*C(n+1,k+1) + C(n+1,k+1) + (n+1)*C(n,k+1)
            -- = (n+1)*C(n,k) + C(n+1,k+1) + (n+1)*C(n,k+1)
            -- = (n+1)*(C(n,k)+C(n,k+1)) + C(n+1,k+1) = (n+2)*C(n+1,k+1)
            have hexp : choose (n + 1 + 1) (k + 1 + 1) = choose (n + 1) (k + 1) + choose (n + 1) (k + 1 + 1) := rfl
            rw [hexp, Nat.mul_add]
            have hsplit : (k + 1 + 1) * choose (n + 1) (k + 1) = (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by
              rw [Nat.add_mul, Nat.one_mul]
            rw [hsplit, h1, h2]
            have hrec : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
            rw [Nat.add_assoc, Nat.add_comm (choose (n + 1) (k + 1)), ← Nat.add_assoc, ← Nat.mul_add, ← hrec]; simp only [Nat.add_mul, Nat.one_mul]
      calc fact (k + 1) * choose (n + 1) (k + 1)
          = fact k * ((k + 1) * choose (n + 1) (k + 1)) := by
              rw [show fact (k + 1) = (k + 1) * fact k from rfl, Nat.mul_comm (k + 1) (fact k), Nat.mul_assoc]
        _ = (n + 1) * (fact k * choose n k) := by
              rw [hident, Nat.mul_left_comm]
        _ ≤ (n + 1) * n ^ k := Nat.mul_le_mul_left (n + 1) (ih n)
        _ ≤ (n + 1) * (n + 1) ^ k := Nat.mul_le_mul_left (n + 1) (Nat.pow_le_pow_left (by omega) k)
        _ = (n + 1) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem fact_ge_720_pow7 (r : Nat) : 720 * 7 ^ r ≤ fact (6 + r) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hstep : 6 + (r + 1) = (6 + r) + 1 := by omega
    rw [hstep, fact, Nat.pow_succ, ← Nat.mul_assoc]
    calc 720 * 7 ^ r * 7
        = 7 * (720 * 7 ^ r) := Nat.mul_comm _ _
      _ ≤ (6 + r + 1) * (720 * 7 ^ r) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (6 + r + 1) * fact (6 + r) := Nat.mul_le_mul_left _ ih

/-! ### 2×2 Matrix Algebra & Binomial Trace Expansion -/

def Mat2.add (X Y : Mat2) : Mat2 := ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩
def Mat2.smul (c : Int) (X : Mat2) : Mat2 := ⟨c * X.a, c * X.b, c * X.c, c * X.d⟩
def Mat2.zero : Mat2 := ⟨0, 0, 0, 0⟩

def mat2Sum : Nat → (Nat → Mat2) → Mat2
  | 0, _ => Mat2.zero
  | n + 1, f => Mat2.add (mat2Sum n f) (f n)

theorem Mat2.trace_add (X Y : Mat2) : (X.add Y).trace = X.trace + Y.trace := by
  unfold Mat2.add Mat2.trace; dsimp only; omega

theorem Mat2.trace_smul (c : Int) (X : Mat2) : (X.smul c).trace = c * X.trace := by
  unfold Mat2.smul Mat2.trace; rw [Int.mul_add]

theorem Mat2.trace_mat2Sum (n : Nat) (f : Nat → Mat2) :
    (mat2Sum n f).trace = intSum n (fun j => (f j).trace) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold mat2Sum intSum
    rw [Mat2.trace_add, ih]

theorem Mat2.mul_add_left (X Y Z : Mat2) : (X.add Y).mul Z = (X.mul Z).add (Y.mul Z) := by
  unfold Mat2.add Mat2.mul; dsimp only; simp only [Int.add_mul]; congr 1 <;> omega

theorem Mat2.mul_add_right (X Y Z : Mat2) : X.mul (Y.add Z) = (X.mul Y).add (X.mul Z) := by
  unfold Mat2.add Mat2.mul; dsimp only; simp only [Int.mul_add]; congr 1 <;> omega

theorem Mat2.smul_mul (c : Int) (X Y : Mat2) : (X.smul c).mul Y = (X.mul Y).smul c := by
  unfold Mat2.smul Mat2.mul; simp only [Int.mul_add, Int.mul_assoc]

theorem Mat2.mul_smul (c : Int) (X Y : Mat2) : X.mul (Y.smul c) = (X.mul Y).smul c := by
  unfold Mat2.smul Mat2.mul; simp only [Int.mul_add, Int.mul_left_comm]

theorem Mat2.add_assoc (X Y Z : Mat2) : (X.add Y).add Z = X.add (Y.add Z) := by
  unfold Mat2.add; dsimp only; congr 1 <;> omega

theorem Mat2.add_comm (X Y : Mat2) : X.add Y = Y.add X := by
  unfold Mat2.add; congr 1 <;> omega

theorem Mat2.add_zero (X : Mat2) : X.add Mat2.zero = X := by
  cases X; unfold Mat2.add Mat2.zero; simp

theorem Mat2.zero_add (X : Mat2) : Mat2.zero.add X = X := by
  cases X; unfold Mat2.add Mat2.zero; simp

theorem Mat2.mul_eye (X : Mat2) : X.mul Mat2.id = X := by
  cases X; unfold Mat2.mul Mat2.id; simp

theorem Mat2.eye_mul (X : Mat2) : Mat2.id.mul X = X := by
  cases X; unfold Mat2.mul Mat2.id; simp

theorem Mat2.smul_add_dist (c d : Int) (X : Mat2) :
    X.smul (c + d) = (X.smul c).add (X.smul d) := by
  unfold Mat2.smul Mat2.add; simp only [Int.add_mul]

theorem Mat2.smul_smul (c d : Int) (X : Mat2) :
    (X.smul d).smul c = X.smul (c * d) := by
  unfold Mat2.smul; simp only [Int.mul_assoc]

theorem Mat2.smul_zero (c : Int) : Mat2.zero.smul c = Mat2.zero := by
  unfold Mat2.smul Mat2.zero; simp

theorem Mat2.zero_smul (X : Mat2) : X.smul 0 = Mat2.zero := by
  unfold Mat2.smul Mat2.zero; simp

theorem Mat2.one_smul (X : Mat2) : X.smul 1 = X := by
  cases X; unfold Mat2.smul; simp

theorem Mat2.pow_smul (c : Int) (X : Mat2) (m : Nat) :
    (X.smul c).pow m = (X.pow m).smul (c ^ m) := by
  induction m with
  | zero =>
    unfold Mat2.pow; rw [Int.pow_zero, Mat2.one_smul]
  | succ m ih =>
    unfold Mat2.pow
    rw [ih, Mat2.smul_mul, Mat2.mul_smul, Mat2.smul_smul, Int.pow_succ]

theorem mat2Sum_add (n : Nat) (f g : Nat → Mat2) :
    mat2Sum n (fun j => (f j).add (g j)) = (mat2Sum n f).add (mat2Sum n g) := by
  induction n with
  | zero => unfold mat2Sum; exact (Mat2.add_zero _).symm
  | succ n ih =>
    unfold mat2Sum; rw [ih]
    unfold Mat2.add; dsimp only; congr 1 <;> omega

theorem mat2Sum_mul_right (n : Nat) (f : Nat → Mat2) (Z : Mat2) :
    (mat2Sum n f).mul Z = mat2Sum n (fun j => (f j).mul Z) := by
  induction n with
  | zero =>
    unfold mat2Sum Mat2.mul Mat2.zero; simp
  | succ n ih =>
    unfold mat2Sum; rw [Mat2.mul_add_left, ih]

theorem mat2Sum_congr {n : Nat} {f g : Nat → Mat2} (h : ∀ j < n, f j = g j) :
    mat2Sum n f = mat2Sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold mat2Sum
    rw [ih (fun j hj => h j (by omega)), h n (by omega)]

/-- Binomial theorem for `(c * I + M)^m` in `Mat2`. -/
theorem Mat2.binomial_pow (c : Int) (M : Mat2) (m : Nat) :
    ((Mat2.id.smul c).add M).pow m =
    mat2Sum (m + 1) (fun j => (M.pow j).smul ((choose m j : Int) * c ^ (m - j))) := by
  induction m with
  | zero =>
    change Mat2.id = Mat2.zero.add (Mat2.id.smul ((1 : Int) * c ^ 0))
    rw [Mat2.zero_add, Int.pow_zero, Int.mul_one, Mat2.one_smul]
  | succ m ih =>
    change (((Mat2.id.smul c).add M).pow m).mul ((Mat2.id.smul c).add M) = _
    rw [ih, Mat2.mul_add_right, mat2Sum_mul_right, mat2Sum_mul_right]
    have h1 : mat2Sum (m + 1) (fun j => ((M.pow j).smul ((choose m j : Int) * c ^ (m - j))).mul (Mat2.id.smul c)) =
        mat2Sum (m + 2) (fun j => if j = m + 1 then Mat2.zero
          else (M.pow j).smul ((choose m j : Int) * c ^ (m + 1 - j))) := by
      change _ = (mat2Sum (m + 1) (fun j => if j = m + 1 then Mat2.zero
          else (M.pow j).smul ((choose m j : Int) * c ^ (m + 1 - j)))).add
          (if m + 1 = m + 1 then Mat2.zero else _)
      simp only [ite_true, Mat2.add_zero]
      apply mat2Sum_congr; intro j hj
      have hne : j ≠ m + 1 := by omega
      simp only [hne, ite_false]
      rw [Mat2.smul_mul, Mat2.mul_smul, Mat2.mul_eye, Mat2.smul_smul]
      have hexp : m + 1 - j = (m - j) + 1 := by omega
      rw [hexp, Int.pow_succ]
      congr 1
      rw [Int.mul_assoc]
    have h2 : mat2Sum (m + 1) (fun j => ((M.pow j).smul ((choose m j : Int) * c ^ (m - j))).mul M) =
        mat2Sum (m + 2) (fun j => if j = 0 then Mat2.zero
          else (M.pow j).smul ((choose m (j - 1) : Int) * c ^ (m + 1 - j))) := by
      have hshift : ∀ n (g : Nat → Mat2),
          mat2Sum n (fun j => g (j + 1)) = mat2Sum (n + 1) (fun j => if j = 0 then Mat2.zero else g j) := by
        intro n g
        induction n with
        | zero =>
          change Mat2.zero = Mat2.zero.add Mat2.zero
          exact (Mat2.add_zero _).symm
        | succ n ihn =>
          change (mat2Sum n (fun j => g (j + 1))).add (g (n + 1)) =
                 (mat2Sum (n + 1) (fun j => if j = 0 then Mat2.zero else g j)).add
                 (if n + 1 = 0 then Mat2.zero else g (n + 1))
          rw [ihn]
          simp only [show n + 1 ≠ 0 by omega, ite_false]
      rw [← hshift (m + 1) (fun j => (M.pow j).smul ((choose m (j - 1) : Int) * c ^ (m + 1 - j)))]
      apply mat2Sum_congr; intro j _
      rw [Mat2.smul_mul]
      have hsub1 : j + 1 - 1 = j := by omega
      have hsub2 : m + 1 - (j + 1) = m - j := by omega
      rw [hsub1, hsub2]; rfl
    rw [h1, h2, ← mat2Sum_add]
    apply mat2Sum_congr; intro j hj
    cases j with
    | zero =>
      simp only [ite_true, show (0 : Nat) ≠ m + 1 by omega, ite_false, Mat2.add_zero]
      have hc : choose m 0 = choose (m + 1) 0 := by simp [choose]
      rw [hc]
    | succ j =>
      by_cases hjm : j = m
      · subst hjm
        simp only [ite_true, show j + 1 ≠ 0 by omega, ite_false, Mat2.zero_add]
        have hc : choose (j + 1) (j + 1) = choose j j := by rw [choose_self, choose_self]
        have hs : j + 1 - 1 = j := by omega
        rw [hc, hs]
      · simp only [show j + 1 ≠ m + 1 by omega, show j + 1 ≠ 0 by omega, ite_false]
        rw [← Mat2.smul_add_dist]
        congr 1
        have hs : j + 1 - 1 = j := by omega
        rw [hs, ← Int.add_mul]
        congr 1
        have hch : choose (m + 1) (j + 1) = choose m (j + 1) + choose m j := by
          rw [show choose (m + 1) (j + 1) = choose m j + choose m (j + 1) from rfl, Nat.add_comm]
        rw [hch, Int.natCast_add]

theorem Mat2.binomial_trace (c : Int) (M : Mat2) (m : Nat) :
    (((Mat2.id.smul c).add M).pow m).trace =
    intSum (m + 1) (fun j => (choose m j : Int) * c ^ (m - j) * (M.pow j).trace) := by
  rw [Mat2.binomial_pow, Mat2.trace_mat2Sum]
  apply intSum_congr; intro j _
  rw [Mat2.trace_smul]

/-! ### Exact `As^m + Aa^m` Expansion via `SD_nat` Recurrence -/

def Ms (u v : Int) : Mat2 := ⟨v * v, u * v, 2 * (u * v), 0⟩
def Ma (u v : Int) : Mat2 := ⟨-(v * v), u * v, -(2 * (u * v)), 0⟩

theorem As_eq_add (u v : Int) : As u v = (Mat2.id.smul (u * u)).add (Ms u v) := by
  unfold As Mat2.id Mat2.smul Mat2.add Ms; simp

theorem Aa_eq_add (u v : Int) : Aa u v = (Mat2.id.smul (u * u)).add (Ma u v) := by
  unfold Aa Mat2.id Mat2.smul Mat2.add Ma; simp only [Int.mul_one, Int.mul_zero, Int.zero_add]; congr 1; omega

private theorem Mat2.pow_two (M : Mat2) : M.pow 2 = M.mul M := by
  change (Mat2.id.mul M).mul M = M.mul M
  rw [Mat2.eye_mul]

private theorem Ms_cayley (u v : Int) (j : Nat) :
    (Ms u v).pow (j + 2) =
    (((Ms u v).pow (j + 1)).smul (v * v)).add (((Ms u v).pow j).smul (2 * (u * u) * (v * v))) := by
  have h2 : (Ms u v).pow 2 = ((Ms u v).smul (v * v)).add (Mat2.id.smul (2 * (u * u) * (v * v))) := by
    rw [Mat2.pow_two]
    unfold Mat2.mul Mat2.smul Mat2.add Mat2.id Ms
    simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_one]
    have huv : u * v * (u * v) = u * u * (v * v) := by
      rw [Int.mul_assoc, Int.mul_left_comm v u v, ← Int.mul_assoc]
    congr 1
    · rw [Int.mul_left_comm (u * v) 2 (u * v), huv, ← Int.mul_assoc 2 (u * u) (v * v)]
    · rw [Int.mul_comm (2 * (u * v)) (v * v)]
    · rw [Int.mul_assoc 2 (u * v) (u * v), huv, ← Int.mul_assoc 2 (u * u) (v * v)]
  induction j with
  | zero =>
    change (Ms u v).pow 2 = (((Ms u v).pow 1).smul (v * v)).add (((Ms u v).pow 0).smul (2 * (u * u) * (v * v)))
    rw [h2]
    have h1 : (Ms u v).pow 1 = Ms u v := Mat2.eye_mul _
    rw [h1]; rfl
  | succ j ih =>
    calc (Ms u v).pow (j + 3) = ((Ms u v).pow (j + 2)).mul (Ms u v) := rfl
      _ = ((((Ms u v).pow (j + 1)).smul (v * v)).add (((Ms u v).pow j).smul (2 * (u * u) * (v * v)))).mul (Ms u v) := by rw [ih]
      _ = (((Ms u v).pow (j + 2)).smul (v * v)).add (((Ms u v).pow (j + 1)).smul (2 * (u * u) * (v * v))) := by
            rw [Mat2.mul_add_left, Mat2.smul_mul, Mat2.smul_mul]; rfl

private theorem Ma_cayley (u v : Int) (j : Nat) :
    (Ma u v).pow (j + 2) =
    (((Ma u v).pow (j + 1)).smul (-(v * v))).add (((Ma u v).pow j).smul (-(2 * (u * u) * (v * v)))) := by
  have h2 : (Ma u v).pow 2 = ((Ma u v).smul (-(v * v))).add (Mat2.id.smul (-(2 * (u * u) * (v * v)))) := by
    rw [Mat2.pow_two]
    unfold Mat2.mul Mat2.smul Mat2.add Mat2.id Ma
    simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_one,
               Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have huv : u * v * (u * v) = u * u * (v * v) := by
      rw [Int.mul_assoc, Int.mul_left_comm v u v, ← Int.mul_assoc]
    congr 1
    · rw [Int.mul_left_comm (u * v) 2 (u * v), huv, ← Int.mul_assoc 2 (u * u) (v * v)]
    · rw [Int.mul_comm (2 * (u * v)) (v * v)]; omega
    · rw [Int.mul_assoc 2 (u * v) (u * v), huv, ← Int.mul_assoc 2 (u * u) (v * v)]
  induction j with
  | zero =>
    change (Ma u v).pow 2 = (((Ma u v).pow 1).smul (-(v * v))).add (((Ma u v).pow 0).smul (-(2 * (u * u) * (v * v))))
    rw [h2]
    have h1 : (Ma u v).pow 1 = Ma u v := Mat2.eye_mul _
    rw [h1]; rfl
  | succ j ih =>
    calc (Ma u v).pow (j + 3) = ((Ma u v).pow (j + 2)).mul (Ma u v) := rfl
      _ = ((((Ma u v).pow (j + 1)).smul (-(v * v))).add (((Ma u v).pow j).smul (-(2 * (u * u) * (v * v))))).mul (Ma u v) := by rw [ih]
      _ = (((Ma u v).pow (j + 2)).smul (-(v * v))).add (((Ma u v).pow (j + 1)).smul (-(2 * (u * u) * (v * v)))) := by
            rw [Mat2.mul_add_left, Mat2.smul_mul, Mat2.smul_mul]; rfl

/-- Pure `Nat` coupled recurrence `(S_j, D_j)` for `Tr(Ms^j) ± Tr(Ma^j)` when `u, v : Nat`. -/
def SD_nat (u v : Nat) : Nat → Nat × Nat
  | 0 => (4, 0)
  | 1 => (0, 2 * v * v)
  | n + 2 =>
    let p1 := SD_nat u v (n + 1)
    let p0 := SD_nat u v n
    (v * v * p1.2 + 2 * (u * u) * (v * v) * p0.2,
     v * v * p1.1 + 2 * (u * u) * (v * v) * p0.1)

theorem tr_Ms_Ma_eq_SD_nat (u v : Nat) (j : Nat) :
    ((Ms u v).pow j).trace + ((Ma u v).pow j).trace = ((SD_nat u v j).1 : Int) ∧
    ((Ms u v).pow j).trace - ((Ma u v).pow j).trace = ((SD_nat u v j).2 : Int) := by
  have hstrong : ∀ n, ∀ k ≤ n,
      ((Ms u v).pow k).trace + ((Ma u v).pow k).trace = ((SD_nat u v k).1 : Int) ∧
      ((Ms u v).pow k).trace - ((Ma u v).pow k).trace = ((SD_nat u v k).2 : Int) := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0; simp [Mat2.pow, Mat2.id, Mat2.trace, SD_nat]
    | succ n ih =>
      intro k hk
      cases k with
      | zero => simp [Mat2.pow, Mat2.id, Mat2.trace, SD_nat]
      | succ k =>
        cases k with
        | zero =>
          simp only [Mat2.pow, Mat2.id, Mat2.mul, Mat2.trace, Ms, Ma, SD_nat]
          simp only [Int.one_mul, Int.zero_mul, Int.add_zero, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl, Int.mul_assoc]; omega
        | succ k =>
          have ih1 := ih (k + 1) (by omega)
          have ih0 := ih k (by omega)
          rw [Ms_cayley, Ma_cayley, Mat2.trace_add, Mat2.trace_add,
              Mat2.trace_smul, Mat2.trace_smul, Mat2.trace_smul, Mat2.trace_smul]
          simp only [Int.neg_mul]
          unfold SD_nat
          simp only [Int.natCast_add, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]
          have hA : (v : Int) * (v : Int) * (((Ms u v).pow (k + 1)).trace - ((Ma u v).pow (k + 1)).trace) =
              (v : Int) * (v : Int) * ((SD_nat u v (k + 1)).2 : Int) := congrArg _ ih1.2
          have hB : 2 * ((u : Int) * (u : Int)) * ((v : Int) * (v : Int)) * (((Ms u v).pow k).trace - ((Ma u v).pow k).trace) =
              2 * ((u : Int) * (u : Int)) * ((v : Int) * (v : Int)) * ((SD_nat u v k).2 : Int) := congrArg _ ih0.2
          have hC : (v : Int) * (v : Int) * (((Ms u v).pow (k + 1)).trace + ((Ma u v).pow (k + 1)).trace) =
              (v : Int) * (v : Int) * ((SD_nat u v (k + 1)).1 : Int) := congrArg _ ih1.1
          have hD : 2 * ((u : Int) * (u : Int)) * ((v : Int) * (v : Int)) * (((Ms u v).pow k).trace + ((Ma u v).pow k).trace) =
              2 * ((u : Int) * (u : Int)) * ((v : Int) * (v : Int)) * ((SD_nat u v k).1 : Int) := congrArg _ ih0.1
          rw [Int.mul_sub] at hA hB
          rw [Int.mul_add] at hC hD
          constructor <;> omega
  exact hstrong j j (Nat.le_refl j)

theorem As_add_Aa_trace_nat (u v m : Nat) :
    ((As u v).pow m).trace + ((Aa u v).pow m).trace =
    intSum (m + 1) (fun j => ((choose m j * (u * u) ^ (m - j) * (SD_nat u v j).1 : Nat) : Int)) := by
  rw [As_eq_add, Aa_eq_add, Mat2.binomial_trace, Mat2.binomial_trace, ← intSum_add]
  apply intSum_congr; intro j _
  rw [← Int.mul_add, (tr_Ms_Ma_eq_SD_nat u v j).1]
  simp only [Int.natCast_mul, Int.natCast_pow]

/-! ### Exact `2*Bp^m - 2*Bm^m` Expansion -/

def Np (u v : Int) : Mat2 := ⟨0, u * v, u * v, 0⟩
def Nm (u v : Int) : Mat2 := ⟨0, -(u * v), u * v, 0⟩

theorem Bp_eq_neg_add (u v : Int) :
    Bp u v = ((Mat2.id.smul (u * u)).add (Np u v)).smul (-1) := by
  unfold Bp Mat2.id Mat2.smul Mat2.add Np; simp

theorem Bm_eq_neg_add (u v : Int) :
    Bm u v = ((Mat2.id.smul (u * u)).add (Nm u v)).smul (-1) := by
  unfold Bm Mat2.id Mat2.smul Mat2.add Nm; simp

private theorem Np_pow_step2 (u v : Int) (j : Nat) :
    (Np u v).pow (j + 2) = ((Np u v).pow j).smul ((u * v) * (u * v)) := by
  have h2 : (Np u v).pow 2 = Mat2.id.smul ((u * v) * (u * v)) := by
    rw [Mat2.pow_two]; unfold Mat2.mul Mat2.id Mat2.smul Np; simp
  induction j with
  | zero => exact h2
  | succ j ih =>
    change ((Np u v).pow (j + 2)).mul (Np u v) = _
    rw [ih, Mat2.smul_mul]; rfl

private theorem Nm_pow_step2 (u v : Int) (j : Nat) :
    (Nm u v).pow (j + 2) = ((Nm u v).pow j).smul (-((u * v) * (u * v))) := by
  have h2 : (Nm u v).pow 2 = Mat2.id.smul (-((u * v) * (u * v))) := by
    rw [Mat2.pow_two]; unfold Mat2.mul Mat2.id Mat2.smul Nm; simp [Int.mul_neg, Int.neg_mul]
  induction j with
  | zero => exact h2
  | succ j ih =>
    change ((Nm u v).pow (j + 2)).mul (Nm u v) = _
    rw [ih, Mat2.smul_mul]; rfl

theorem tr_Np_sub_Nm (u v : Int) (j : Nat) :
    ((Np u v).pow j).trace - ((Nm u v).pow j).trace =
    if j % 4 = 2 then 4 * (u * v) ^ j else 0 := by
  have hstrong : ∀ n, ∀ k ≤ n,
      ((Np u v).pow k).trace - ((Nm u v).pow k).trace =
      if k % 4 = 2 then 4 * (u * v) ^ k else 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk; have hk0 : k = 0 := by omega
      rw [hk0]; simp [Mat2.pow, Mat2.id, Mat2.trace]
    | succ n ih =>
      intro k hk
      match k with
      | 0 => simp [Mat2.pow, Mat2.id, Mat2.trace]
      | 1 => simp [Mat2.pow, Mat2.id, Mat2.mul, Mat2.trace, Np, Nm]
      | 2 =>
        rw [Np_pow_step2 u v 0, Nm_pow_step2 u v 0, Mat2.trace_smul, Mat2.trace_smul]
        have hI : ((Np u v).pow 0).trace = 2 := rfl
        have hI' : ((Nm u v).pow 0).trace = 2 := rfl
        rw [hI, hI', show (2 : Nat) % 4 = 2 from rfl]; simp only [ite_true]
        rw [show (u * v) ^ 2 = (u * v) * (u * v) by rw [Int.pow_succ, Int.pow_one]]
        simp only [Int.neg_mul]; omega
      | 3 =>
        rw [Np_pow_step2 u v 1, Nm_pow_step2 u v 1, Mat2.trace_smul, Mat2.trace_smul]
        have h1p : ((Np u v).pow 1).trace = 0 := by simp [Mat2.pow, Mat2.id, Mat2.mul, Mat2.trace, Np]
        have h1m : ((Nm u v).pow 1).trace = 0 := by simp [Mat2.pow, Mat2.id, Mat2.mul, Mat2.trace, Nm]
        rw [h1p, h1m]; simp
      | k + 4 =>
        rw [Np_pow_step2 u v (k + 2), Np_pow_step2 u v k,
            Nm_pow_step2 u v (k + 2), Nm_pow_step2 u v k,
            Mat2.smul_smul, Mat2.smul_smul, Mat2.trace_smul, Mat2.trace_smul]
        have hneg : (-((u * v) * (u * v))) * (-((u * v) * (u * v))) =
            ((u * v) * (u * v)) * ((u * v) * (u * v)) := by simp [Int.neg_mul, Int.mul_neg]
        rw [hneg, ← Int.mul_sub, ih k (by omega)]
        have hmod : (k + 4) % 4 = k % 4 := by omega
        rw [hmod]
        split
        · have hpow : (u * v) ^ (k + 4) = ((u * v) * (u * v)) * ((u * v) * (u * v)) * (u * v) ^ k := by
            rw [show k + 4 = 4 + k from by omega, Int.pow_add]
            have h4 : (u * v) ^ 4 = ((u * v) * (u * v)) * ((u * v) * (u * v)) := by
              simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
            rw [h4]
          rw [hpow, Int.mul_left_comm]
        · simp
  exact hstrong j j (Nat.le_refl j)

theorem Bp_sub_Bm_trace_nat (u v m : Nat) :
    2 * ((Bp u v).pow m).trace - 2 * ((Bm u v).pow m).trace =
    (-1 : Int) ^ m * intSum (m + 1) (fun j =>
      if j % 4 = 2 then ((8 * choose m j * (u * u) ^ (m - j) * (u * v) ^ j : Nat) : Int) else 0) := by
  rw [Bp_eq_neg_add, Bm_eq_neg_add, Mat2.pow_smul, Mat2.pow_smul,
      Mat2.trace_smul, Mat2.trace_smul, Mat2.binomial_trace, Mat2.binomial_trace]
  have hfac : 2 * ((-1 : Int) ^ m * intSum (m + 1) (fun j => (choose m j : Int) * ((u : Int) * u) ^ (m - j) * ((Np u v).pow j).trace)) -
              2 * ((-1 : Int) ^ m * intSum (m + 1) (fun j => (choose m j : Int) * ((u : Int) * u) ^ (m - j) * ((Nm u v).pow j).trace)) =
              (-1 : Int) ^ m * intSum (m + 1) (fun j => 2 * ((choose m j : Int) * ((u : Int) * u) ^ (m - j) * (((Np u v).pow j).trace - ((Nm u v).pow j).trace))) := by
    rw [← intSum_mul_left (m + 1) 2]
    have hsub : intSum (m + 1) (fun j => (choose m j : Int) * ((u : Int) * u) ^ (m - j) * ((Np u v).pow j).trace) -
                intSum (m + 1) (fun j => (choose m j : Int) * ((u : Int) * u) ^ (m - j) * ((Nm u v).pow j).trace) =
                intSum (m + 1) (fun j => (choose m j : Int) * ((u : Int) * u) ^ (m - j) * (((Np u v).pow j).trace - ((Nm u v).pow j).trace)) := by
      have h1 : ∀ n (f g : Nat → Int), intSum n f - intSum n g = intSum n (fun j => f j - g j) := by
        intro n f g; induction n with
        | zero => rfl
        | succ n ih => unfold intSum; dsimp only; omega
      rw [h1]; apply intSum_congr; intro j _; rw [Int.mul_sub]
    rw [← hsub]
    have : ∀ (a b c : Int), 2 * (a * b) - 2 * (a * c) = a * (2 * (b - c)) := by
      intro a b c; rw [Int.mul_sub, Int.mul_sub, Int.mul_left_comm 2 a b, Int.mul_left_comm 2 a c]
    exact this _ _ _
  rw [hfac]
  congr 1
  apply intSum_congr; intro j _
  rw [tr_Np_sub_Nm]
  split
  · simp only [Int.natCast_mul, Int.natCast_pow]
    have h8 : ∀ (A B C : Int), 2 * (A * B * (4 * C)) = 8 * A * B * C := by
      intro A B C
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm B 4 C, Int.mul_left_comm A 4 (B * C), ← Int.mul_assoc 2 4]
      rfl
    rw [show ((8 : Nat) : Int) = 8 from rfl]
    exact h8 _ _ _
  · simp only [Int.mul_zero]

/-! ### Pure `Nat` Exponential & Tail Bounds for `u = 3*m`, `v = 4`, `m ≥ 8` -/

theorem SD_nat_bound (m : Nat) (hm : 8 ≤ m) (j : Nat) :
    (SD_nat (3 * m) 4 j).1 ≤ 4 * (18 * m) ^ j ∧
    (SD_nat (3 * m) 4 j).2 ≤ 4 * (18 * m) ^ j := by
  have hstrong : ∀ n, ∀ k ≤ n,
      (SD_nat (3 * m) 4 k).1 ≤ 4 * (18 * m) ^ k ∧
      (SD_nat (3 * m) 4 k).2 ≤ 4 * (18 * m) ^ k := by
    intro n
    induction n with
    | zero =>
      intro k hk; have hk0 : k = 0 := by omega
      rw [hk0]; simp [SD_nat]
    | succ n ih =>
      intro k hk
      match k with
      | 0 => simp [SD_nat]
      | 1 =>
        simp only [SD_nat, Nat.pow_one]
        omega
      | k + 2 =>
        have ih1 := ih (k + 1) (by omega)
        have ih0 := ih k (by omega)
        unfold SD_nat
        have hstep : ∀ a b : Nat, a ≤ 4 * (18 * m) ^ (k + 1) → b ≤ 4 * (18 * m) ^ k →
            4 * 4 * a + 2 * (3 * m * (3 * m)) * (4 * 4) * b ≤ 4 * (18 * m) ^ (k + 2) := by
          intro a b ha hb
          have h1 : 4 * 4 * a ≤ 16 * (4 * (18 * m) ^ (k + 1)) := Nat.mul_le_mul_left 16 ha
          have h2 : 2 * (3 * m * (3 * m)) * (4 * 4) * b ≤ 288 * m * m * (4 * (18 * m) ^ k) := by
            have hc : 2 * (3 * m * (3 * m)) * (4 * 4) = 288 * m * m := by
              have : 2 * 3 * 3 * (4 * 4) = 288 := rfl
              rw [← this]; ac_rfl
            rw [hc]; exact Nat.mul_le_mul_left _ hb
          have hpow1 : 16 * (4 * (18 * m) ^ (k + 1)) = 288 * m * (4 * (18 * m) ^ k) := by
            rw [Nat.pow_succ]
            have : 16 * 18 = 288 := rfl
            rw [← this]; ac_rfl
          have hpow2 : 4 * (18 * m) ^ (k + 2) = 324 * m * m * (4 * (18 * m) ^ k) := by
            rw [Nat.pow_succ, Nat.pow_succ]
            have : 18 * 18 = 324 := rfl
            rw [← this]; ac_rfl
          have hcoeff : 288 * m + 288 * m * m ≤ 324 * m * m := by
            have hm2 : 288 * m ≤ 36 * m * m := by
              have : 288 ≤ 36 * m := by omega
              exact Nat.mul_le_mul_right m this
            have h324 : 324 * m * m = 36 * m * m + 288 * m * m := by
              have : 324 = 36 + 288 := rfl
              rw [this, Nat.add_mul, Nat.add_mul]
            rw [h324]; omega
          calc 4 * 4 * a + 2 * (3 * m * (3 * m)) * (4 * 4) * b
              ≤ 16 * (4 * (18 * m) ^ (k + 1)) + 288 * m * m * (4 * (18 * m) ^ k) := Nat.add_le_add h1 h2
            _ = (288 * m + 288 * m * m) * (4 * (18 * m) ^ k) := by rw [hpow1, Nat.add_mul]
            _ ≤ 324 * m * m * (4 * (18 * m) ^ k) := Nat.mul_le_mul_right _ hcoeff
            _ = 4 * (18 * m) ^ (k + 2) := hpow2.symm
        exact ⟨hstep _ _ ih1.2 ih0.2, hstep _ _ ih1.1 ih0.1⟩
  exact hstrong j j (Nat.le_refl j)

/-- Helpers for existing `natSum` from `FinSum.lean`. -/
theorem natSum_eq_intSum (n : Nat) (f : Nat → Nat) :
    ((natSum n f : Nat) : Int) = intSum n (fun j => (f j : Int)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold natSum intSum
    rw [Int.natCast_add, ih]

theorem natSum_split (a b : Nat) (f : Nat → Nat) :
    natSum (a + b) f = natSum a f + natSum b (fun r => f (a + r)) := by
  induction b with
  | zero => simp [natSum]
  | succ b ih =>
    have : a + (b + 1) = (a + b) + 1 := by omega
    rw [this]
    change natSum (a + b) f + f (a + b) = natSum a f + (natSum b (fun r => f (a + r)) + f (a + b))
    rw [ih, Nat.add_assoc]

/-- Pure `Nat` geometric series bound: if `720 * 7^r * g r ≤ 256 * 2^r * B` for all `r < K`,
    then `225 * natSum K g ≤ 112 * B`. -/
theorem geom_tail_bound (K B : Nat) (g : Nat → Nat)
    (hg : ∀ r < K, 720 * 7 ^ r * g r ≤ 256 * 2 ^ r * B) :
    225 * natSum K g ≤ 112 * B := by
  have hmain : ∀ n ≤ K, 720 * 5 * 7 ^ n * natSum n g + 256 * 7 * 2 ^ n * B ≤ 256 * 7 * 7 ^ n * B := by
    intro n hn
    induction n with
    | zero => simp [natSum]
    | succ n ih =>
      unfold natSum
      have hih := ih (by omega)
      have hterm := hg n (by omega)
      have h1 : 7 * (720 * 5 * 7 ^ n * natSum n g + 256 * 7 * 2 ^ n * B) ≤ 7 * (256 * 7 * 7 ^ n * B) :=
        Nat.mul_le_mul_left 7 hih
      have h2 : 35 * (720 * 7 ^ n * g n) ≤ 35 * (256 * 2 ^ n * B) :=
        Nat.mul_le_mul_left 35 hterm
      have ha1 : 7 * (720 * 5 * 7 ^ n * natSum n g) = 720 * 5 * 7 ^ (n + 1) * natSum n g := by
        rw [Nat.pow_succ]; ac_rfl
      have ha2 : 35 * (720 * 7 ^ n * g n) = 720 * 5 * 7 ^ (n + 1) * g n := by
        rw [Nat.pow_succ, show (35 : Nat) = 5 * 7 from rfl]; ac_rfl
      have ha3 : 7 * (256 * 7 * 7 ^ n * B) = 256 * 7 * 7 ^ (n + 1) * B := by
        rw [Nat.pow_succ]; ac_rfl
      have ha4 : 7 * (256 * 7 * 2 ^ n * B) = 35 * (256 * 2 ^ n * B) + 256 * 7 * 2 ^ (n + 1) * B := by
        rw [Nat.pow_succ]
        have h49 : 7 * (256 * 7 * 2 ^ n * B) = 49 * (256 * 2 ^ n * B) := by
          rw [show (49 : Nat) = 7 * 7 from rfl]; ac_rfl
        have h14 : 256 * 7 * (2 ^ n * 2) * B = 14 * (256 * 2 ^ n * B) := by
          rw [show (14 : Nat) = 7 * 2 from rfl]; ac_rfl
        rw [h49, h14, ← Nat.add_mul]
      rw [Nat.mul_add, ha1, ha3, ha4] at h1
      rw [ha2] at h2
      rw [Nat.mul_add]
      omega
  have hK := hmain K (Nat.le_refl K)
  have hpos : 0 < 7 ^ K := Nat.pow_pos (by omega)
  have hmul : 16 * 7 ^ K * (225 * natSum K g) ≤ 16 * 7 ^ K * (112 * B) := by
    have hL : 16 * 7 ^ K * (225 * natSum K g) = 720 * 5 * 7 ^ K * natSum K g := by
      have : 16 * 225 = 720 * 5 := rfl
      calc 16 * 7 ^ K * (225 * natSum K g) = (16 * 225) * 7 ^ K * natSum K g := by ac_rfl
        _ = 720 * 5 * 7 ^ K * natSum K g := by rw [this]
    have hR : 16 * 7 ^ K * (112 * B) = 256 * 7 * 7 ^ K * B := by
      have : 16 * 112 = 256 * 7 := rfl
      calc 16 * 7 ^ K * (112 * B) = (16 * 112) * 7 ^ K * B := by ac_rfl
        _ = 256 * 7 * 7 ^ K * B := by rw [this]
    rw [hL, hR]; omega
  exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) hpos)

/-- Termwise bound for `j = 6 + r` in `As^m + Aa^m` at `u = 3*m, v = 4`, `m ≥ 8`. -/
theorem term_tail_bound (m : Nat) (hm : 8 ≤ m) (r : Nat) (hr : 6 + r ≤ m) :
    720 * 7 ^ r * (choose m (6 + r) * (3 * m * (3 * m)) ^ (m - (6 + r)) * (SD_nat (3 * m) 4 (6 + r)).1) ≤
    256 * 2 ^ r * (3 * m * (3 * m)) ^ m := by
  let j := 6 + r
  have hSD := (SD_nat_bound m hm j).1
  have hfact := fact_ge_720_pow7 r
  have hch := fact_mul_choose_le m j
  have h1 : 720 * 7 ^ r * (choose m j * (3 * m * (3 * m)) ^ (m - j) * (SD_nat (3 * m) 4 j).1)
      ≤ fact j * (choose m j * (3 * m * (3 * m)) ^ (m - j) * (4 * (18 * m) ^ j)) :=
    Nat.mul_le_mul hfact (Nat.mul_le_mul_left _ hSD)
  have h2 : fact j * (choose m j * (3 * m * (3 * m)) ^ (m - j) * (4 * (18 * m) ^ j))
      = (fact j * choose m j) * ((3 * m * (3 * m)) ^ (m - j) * (4 * (18 * m) ^ j)) := by ac_rfl
  have h3 : (fact j * choose m j) * ((3 * m * (3 * m)) ^ (m - j) * (4 * (18 * m) ^ j))
      ≤ m ^ j * ((3 * m * (3 * m)) ^ (m - j) * (4 * (18 * m) ^ j)) :=
    Nat.mul_le_mul_right _ hch
  have hpow : m ^ j * (18 * m) ^ j = 2 ^ j * (3 * m * (3 * m)) ^ j := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    congr 1
    rw [show (18 : Nat) = 2 * 3 * 3 from rfl]; ac_rfl
  have h4 : m ^ j * ((3 * m * (3 * m)) ^ (m - j) * (4 * (18 * m) ^ j))
      = 4 * 2 ^ j * (3 * m * (3 * m)) ^ m := by
    have hsplit : (3 * m * (3 * m)) ^ m = (3 * m * (3 * m)) ^ (m - j) * (3 * m * (3 * m)) ^ j := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hr]
    rw [hsplit]
    calc m ^ j * ((3 * m * (3 * m)) ^ (m - j) * (4 * (18 * m) ^ j))
        = 4 * (3 * m * (3 * m)) ^ (m - j) * (m ^ j * (18 * m) ^ j) := by ac_rfl
      _ = 4 * (3 * m * (3 * m)) ^ (m - j) * (2 ^ j * (3 * m * (3 * m)) ^ j) := by rw [hpow]
      _ = 4 * 2 ^ j * ((3 * m * (3 * m)) ^ (m - j) * (3 * m * (3 * m)) ^ j) := by ac_rfl
  have h256 : 4 * 2 ^ (6 + r) = 256 * 2 ^ r := by
    rw [Nat.pow_add, ← Nat.mul_assoc]
  calc 720 * 7 ^ r * (choose m j * (3 * m * (3 * m)) ^ (m - j) * (SD_nat (3 * m) 4 j).1)
      ≤ m ^ j * ((3 * m * (3 * m)) ^ (m - j) * (4 * (18 * m) ^ j)) := Nat.le_trans h1 (by rw [h2]; exact h3)
    _ = 256 * 2 ^ r * (3 * m * (3 * m)) ^ m := by rw [h4, h256]

/-! ### Exact Closed-Form Values of `(SD_nat (3*m) 4 j).1` for `j = 0..5` -/

theorem SD_nat_0 (m : Nat) : (SD_nat (3 * m) 4 0).1 = 4 := rfl
theorem SD_nat_1 (m : Nat) : (SD_nat (3 * m) 4 1).1 = 0 := rfl
theorem SD_nat_2 (m : Nat) : (SD_nat (3 * m) 4 2).1 = 512 := rfl

private theorem SD_nat_2_snd (m : Nat) : (SD_nat (3 * m) 4 2).2 = 128 * (3 * m * (3 * m)) := by
  simp only [SD_nat, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  generalize 3 * m * (3 * m) = X; omega

theorem SD_nat_3 (m : Nat) : (SD_nat (3 * m) 4 3).1 = 3072 * (3 * m * (3 * m)) := by
  change 4 * 4 * (SD_nat (3 * m) 4 2).2 + 2 * (3 * m * (3 * m)) * (4 * 4) * (SD_nat (3 * m) 4 1).2 = _
  rw [SD_nat_2_snd]
  change 4 * 4 * (128 * (3 * m * (3 * m))) + 2 * (3 * m * (3 * m)) * (4 * 4) * (2 * 4 * 4) = _
  generalize 3 * m * (3 * m) = X; omega

private theorem SD_nat_3_snd (m : Nat) : (SD_nat (3 * m) 4 3).2 = 8192 := by
  change 4 * 4 * (SD_nat (3 * m) 4 2).1 + 2 * (3 * m * (3 * m)) * (4 * 4) * (SD_nat (3 * m) 4 1).1 = 8192
  rw [SD_nat_2, SD_nat_1]; rfl

theorem SD_nat_4 (m : Nat) : (SD_nat (3 * m) 4 4).1 = 131072 + 4096 * (3 * m * (3 * m)) * (3 * m * (3 * m)) := by
  change 4 * 4 * (SD_nat (3 * m) 4 3).2 + 2 * (3 * m * (3 * m)) * (4 * 4) * (SD_nat (3 * m) 4 2).2 = _
  rw [SD_nat_3_snd, SD_nat_2_snd]
  have h1 : 4 * 4 * 8192 = 131072 := rfl
  have h2 : 2 * (3 * m * (3 * m)) * (4 * 4) * (128 * (3 * m * (3 * m))) = 4096 * (3 * m * (3 * m)) * (3 * m * (3 * m)) := by
    have : 2 * (4 * 4) * 128 = 4096 := rfl
    rw [← this]; ac_rfl
  rw [h1, h2]

private theorem SD_nat_4_snd (m : Nat) : (SD_nat (3 * m) 4 4).2 = 65536 * (3 * m * (3 * m)) := by
  change 4 * 4 * (SD_nat (3 * m) 4 3).1 + 2 * (3 * m * (3 * m)) * (4 * 4) * (SD_nat (3 * m) 4 2).1 = _
  rw [SD_nat_3, SD_nat_2]
  generalize 3 * m * (3 * m) = X; omega

theorem SD_nat_5 (m : Nat) : (SD_nat (3 * m) 4 5).1 = 1310720 * (3 * m * (3 * m)) := by
  change 4 * 4 * (SD_nat (3 * m) 4 4).2 + 2 * (3 * m * (3 * m)) * (4 * 4) * (SD_nat (3 * m) 4 3).2 = _
  rw [SD_nat_4_snd, SD_nat_3_snd]
  generalize 3 * m * (3 * m) = X; omega

/-- **Unconditional All-Odd `m ≥ 27` Negativity Theorem**:
    For every odd `m ≥ 27`, `P_val m (3*m) 4 < 0`. -/
theorem P_odd_neg_ge_27 (m : Nat) (hm : 27 ≤ m) (hodd : m % 2 = 1) :
    P_val m (3 * m) 4 < 0 := by
  let U := 3 * m * (3 * m)
  let B := U ^ m
  have hU_eq : U = 9 * m * m := by
    change 3 * m * (3 * m) = 9 * m * m
    rw [show (9 : Nat) = 3 * 3 from rfl]; ac_rfl
  have hB_pos : 0 < B := Nat.pow_pos (by rw [hU_eq]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  unfold P_val
  have hAsAa := As_add_Aa_trace_nat (3 * m) 4 m
  have hBpBm := Bp_sub_Bm_trace_nat (3 * m) 4 m
  have hcast : ((3 * m : Nat) : Int) = 3 * (m : Int) := by rw [Int.natCast_mul]; rfl
  have hcast4 : ((4 : Nat) : Int) = 4 := rfl
  rw [hcast, hcast4] at hAsAa hBpBm
  have hneg1 : (-1 : Int) ^ m = -1 := by
    have hk : m = 2 * (m / 2) + 1 := by omega
    rw [hk, Int.pow_succ, Int.pow_mul]
    have : (-1 : Int) ^ 2 = 1 := rfl
    rw [this, Int.one_pow]; rfl
  rw [hneg1] at hBpBm
  have hBpBm_le : 2 * ((Bp (3 * m) 4).pow m).trace - 2 * ((Bm (3 * m) 4).pow m).trace ≤
      -(((8 * choose m 2 * U ^ (m - 2) * (3 * m * 4) ^ 2 : Nat) : Int)) := by
    rw [hBpBm]
    have hge : ((8 * choose m 2 * U ^ (m - 2) * (3 * m * 4) ^ 2 : Nat) : Int) ≤
        intSum (m + 1) (fun j => if j % 4 = 2 then ((8 * choose m j * U ^ (m - j) * (3 * m * 4) ^ j : Nat) : Int) else 0) := by
      have hnonneg : ∀ k (g : Nat → Int), (∀ j < k, 0 ≤ g j) → 0 ≤ intSum k g := by
        intro k g hg
        induction k with
        | zero => exact Int.le_refl 0
        | succ k ihk =>
          unfold intSum
          have h1 := ihk (fun j hj => hg j (by omega))
          have h2 := hg k (by omega)
          omega
      have hterm_le : ∀ k (g : Nat → Int) (i : Nat), i < k → (∀ j < k, 0 ≤ g j) → g i ≤ intSum k g := by
        intro k g i hi hg
        induction k with
        | zero => omega
        | succ k ih =>
          unfold intSum
          by_cases hin : i = k
          · rw [hin]
            have h0 := hnonneg k g (fun j hj => hg j (by omega))
            omega
          · have h1 := ih (by omega) (fun j hj => hg j (by omega))
            have h2 := hg k (by omega)
            omega
      have h2 := hterm_le (m + 1) (fun j => if j % 4 = 2 then ((8 * choose m j * U ^ (m - j) * (3 * m * 4) ^ j : Nat) : Int) else 0) 2 (by omega)
        (fun j _ => by split; exact Int.natCast_nonneg _; exact Int.le_refl 0)
      simpa using h2
    dsimp only [U] at hge ⊢; omega
  suffices hmain : natSum (m + 1) (fun j => choose m j * U ^ (m - j) * (SD_nat (3 * m) 4 j).1) <
      8 * choose m 2 * U ^ (m - 2) * (3 * m * 4) ^ 2 by
    rw [← natSum_eq_intSum] at hAsAa
    have hlt : ((natSum (m + 1) (fun j => choose m j * U ^ (m - j) * (SD_nat (3 * m) 4 j).1) : Nat) : Int) <
        ((8 * choose m 2 * U ^ (m - 2) * (3 * m * 4) ^ 2 : Nat) : Int) := Int.ofNat_lt.mpr hmain
    dsimp only [U] at hBpBm_le hlt; omega
  have hsplit_len : m + 1 = 6 + (m - 5) := by omega
  rw [hsplit_len, natSum_split]
  let f := fun j => choose m j * U ^ (m - j) * (SD_nat (3 * m) 4 j).1
  change natSum 6 f + natSum (m - 5) (fun r => f (6 + r)) < _
  have hhead : natSum 6 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by simp [natSum]
  rw [hhead]
  have hf0 : f 0 = 4 * B := by
    change choose m 0 * U ^ (m - 0) * (SD_nat (3 * m) 4 0).1 = 4 * U ^ m
    simp only [choose, Nat.sub_zero, SD_nat_0, Nat.one_mul]; exact Nat.mul_comm _ _
  have hf1 : f 1 = 0 := by simp only [f, SD_nat_1, Nat.mul_zero]
  have hf2 : 59049 * f 2 ≤ 256 * B := by
    have hch : 2 * choose m 2 ≤ m ^ 2 := by simpa [fact] using fact_mul_choose_le m 2
    have hU2 : B = U ^ (m - 2) * U ^ 2 := by change U ^ m = _; rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hU2' : U ^ 2 = 81 * m ^ 2 * m ^ 2 := by
      rw [Nat.pow_succ, Nat.pow_one, hU_eq]
      have hm2 : m * m = m ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
      have : 9 * 9 = 81 := rfl
      rw [← this, Nat.mul_assoc 9, hm2]; ac_rfl
    have hm27 : 729 ≤ m ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hm 2)
    simp only [f, SD_nat_2]
    rw [hU2, hU2']
    have hL : 59049 * (choose m 2 * U ^ (m - 2) * 512) = 256 * (81 * 729 * (2 * choose m 2) * U ^ (m - 2)) := by
      have : 59049 * 512 = 256 * (81 * 729 * 2) := rfl
      calc 59049 * (choose m 2 * U ^ (m - 2) * 512) = (59049 * 512) * choose m 2 * U ^ (m - 2) := by ac_rfl
        _ = (256 * (81 * 729 * 2)) * choose m 2 * U ^ (m - 2) := by rw [this]
        _ = 256 * (81 * 729 * (2 * choose m 2) * U ^ (m - 2)) := by ac_rfl
    rw [hL]
    calc 256 * (81 * 729 * (2 * choose m 2) * U ^ (m - 2))
        ≤ 256 * (81 * m ^ 2 * m ^ 2 * U ^ (m - 2)) :=
          Nat.mul_le_mul_left 256 (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 81 hm27) hch))
      _ = 256 * (U ^ (m - 2) * (81 * m ^ 2 * m ^ 2)) := by ac_rfl
  have hf3 : 2187 * f 3 ≤ 512 * B := by
    have hch : 6 * choose m 3 ≤ m ^ 3 := by simpa [fact] using fact_mul_choose_le m 3
    have hU2 : B = U ^ (m - 3) * U * U ^ 2 := by
      change U ^ m = _; rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    have hU2' : U ^ 2 = 81 * m * m ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_one, hU_eq, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
      rw [show (81 : Nat) = 9 * 9 from rfl]; ac_rfl
    simp only [f, SD_nat_3]
    rw [hU2, hU2']
    have hL : 2187 * (choose m 3 * U ^ (m - 3) * (3072 * U)) = 512 * (81 * 27 * (6 * choose m 3) * (U ^ (m - 3) * U)) := by
      have : 2187 * 3072 = 512 * (81 * 27 * 6) := rfl
      calc 2187 * (choose m 3 * U ^ (m - 3) * (3072 * U)) = (2187 * 3072) * choose m 3 * (U ^ (m - 3) * U) := by ac_rfl
        _ = (512 * (81 * 27 * 6)) * choose m 3 * (U ^ (m - 3) * U) := by rw [this]
        _ = 512 * (81 * 27 * (6 * choose m 3) * (U ^ (m - 3) * U)) := by ac_rfl
    rw [hL]
    calc 512 * (81 * 27 * (6 * choose m 3) * (U ^ (m - 3) * U))
        ≤ 512 * (81 * m * m ^ 3 * (U ^ (m - 3) * U)) :=
          Nat.mul_le_mul_left 512 (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 81 hm) hch))
      _ = 512 * (U ^ (m - 3) * U * (81 * m * m ^ 3)) := by ac_rfl
  have hf4 : 59049 * f 4 ≤ (1 + 512 * 243) * B := by
    have hch : 24 * choose m 4 ≤ m ^ 4 := by simpa [fact] using fact_mul_choose_le m 4
    simp only [f, SD_nat_4, Nat.mul_add]
    have h4a : 59049 * (choose m 4 * U ^ (m - 4) * 131072) ≤ 1 * B := by
      have hU4 : B = U ^ (m - 4) * U ^ 4 := by change U ^ m = _; rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hU4' : U ^ 4 = 6561 * m ^ 4 * m ^ 4 := by
        rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add, Nat.pow_succ, Nat.pow_one, hU_eq]
        have hm2 : m * m = m ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
        have hm4 : m ^ 2 * m ^ 2 = m ^ 4 := by rw [← Nat.pow_add]
        rw [Nat.mul_assoc 9, hm2]
        have h81 : 9 * m ^ 2 * (9 * m ^ 2) = 81 * m ^ 4 := by
          rw [show (81 : Nat) = 9 * 9 from rfl, ← hm4]; ac_rfl
        rw [h81, show (6561 : Nat) = 81 * 81 from rfl]; ac_rfl
      have hm4 : 531441 ≤ m ^ 4 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hm 4)
      rw [hU4, hU4', Nat.one_mul]
      have hconst : 59049 * 131072 ≤ 24 * (6561 * 531441) := by decide
      have hstep : 24 * (59049 * (choose m 4 * U ^ (m - 4) * 131072)) ≤ 24 * (U ^ (m - 4) * (6561 * m ^ 4 * m ^ 4)) := by
        calc 24 * (59049 * (choose m 4 * U ^ (m - 4) * 131072))
            = (59049 * 131072) * (24 * choose m 4) * U ^ (m - 4) := by ac_rfl
          _ ≤ (24 * (6561 * 531441)) * m ^ 4 * U ^ (m - 4) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hconst hch)
          _ ≤ (24 * (6561 * m ^ 4)) * m ^ 4 * U ^ (m - 4) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 24 (Nat.mul_le_mul_left 6561 hm4)))
          _ = 24 * (U ^ (m - 4) * (6561 * m ^ 4 * m ^ 4)) := by ac_rfl
      exact Nat.le_of_mul_le_mul_left hstep (by omega)
    have h4b : 243 * (choose m 4 * U ^ (m - 4) * (4096 * U * U)) ≤ 512 * B := by
      have hU2 : B = U ^ (m - 4) * U * U * U ^ 2 := by
        change U ^ m = _; rw [← Nat.pow_succ, ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
      have hU2' : U ^ 2 = 81 * m ^ 4 := by
        rw [Nat.pow_succ, Nat.pow_one, hU_eq, show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add]
        have hm2 : m * m = m ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
        rw [Nat.mul_assoc 9, hm2, show (81 : Nat) = 9 * 9 from rfl]; ac_rfl
      rw [hU2, hU2']
      have hstep : 243 * (choose m 4 * U ^ (m - 4) * (4096 * U * U)) =
          512 * (81 * (24 * choose m 4) * (U ^ (m - 4) * U * U)) := by
        have : 243 * 4096 = 512 * (81 * 24) := rfl
        calc 243 * (choose m 4 * U ^ (m - 4) * (4096 * U * U)) = (243 * 4096) * choose m 4 * (U ^ (m - 4) * U * U) := by ac_rfl
          _ = (512 * (81 * 24)) * choose m 4 * (U ^ (m - 4) * U * U) := by rw [this]
          _ = 512 * (81 * (24 * choose m 4) * (U ^ (m - 4) * U * U)) := by ac_rfl
      rw [hstep]
      calc 512 * (81 * (24 * choose m 4) * (U ^ (m - 4) * U * U))
          ≤ 512 * (81 * m ^ 4 * (U ^ (m - 4) * U * U)) :=
            Nat.mul_le_mul_left 512 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 81 hch))
        _ = 512 * (U ^ (m - 4) * U * U * (81 * m ^ 4)) := by ac_rfl
    have h4b' : 59049 * (choose m 4 * U ^ (m - 4) * (4096 * U * U)) ≤ 512 * 243 * B := by
      have : 59049 = 243 * 243 := rfl
      rw [this, Nat.mul_assoc]
      calc 243 * (243 * (choose m 4 * U ^ (m - 4) * (4096 * U * U)))
          ≤ 243 * (512 * B) := Nat.mul_le_mul_left 243 h4b
        _ = 512 * 243 * B := by ac_rfl
    rw [Nat.add_mul]
    exact Nat.add_le_add h4a h4b'
  have hf5 : 59049 * f 5 ≤ 5 * B := by
    have hch : 120 * choose m 5 ≤ m ^ 5 := by simpa [fact] using fact_mul_choose_le m 5
    have hU4 : B = U ^ (m - 5) * U * U ^ 4 := by
      change U ^ m = _; rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    have hU4' : U ^ 4 = 6561 * m ^ 3 * m ^ 5 := by
      rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add, Nat.pow_succ, Nat.pow_one, hU_eq]
      have hm2 : m * m = m ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
      have h81 : 9 * m ^ 2 * (9 * m ^ 2) = 81 * m ^ 4 := by
        rw [show (81 : Nat) = 9 * 9 from rfl, show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add]; ac_rfl
      have h8 : m ^ 4 * m ^ 4 = m ^ 3 * m ^ 5 := by rw [← Nat.pow_add, ← Nat.pow_add]
      rw [Nat.mul_assoc 9, hm2, h81]
      calc 81 * m ^ 4 * (81 * m ^ 4) = (81 * 81) * (m ^ 4 * m ^ 4) := by ac_rfl
        _ = 6561 * (m ^ 3 * m ^ 5) := by rw [h8]
        _ = 6561 * m ^ 3 * m ^ 5 := by ac_rfl
    have hm3 : 19683 ≤ m ^ 3 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hm 3)
    simp only [f, SD_nat_5]
    rw [hU4, hU4']
    have hconst : 59049 * 1310720 ≤ 120 * (5 * (6561 * 19683)) := by decide
    have hstep : 120 * (59049 * (choose m 5 * U ^ (m - 5) * (1310720 * U))) ≤
        120 * (5 * (U ^ (m - 5) * U * (6561 * m ^ 3 * m ^ 5))) := by
      calc 120 * (59049 * (choose m 5 * U ^ (m - 5) * (1310720 * U)))
          = (59049 * 1310720) * (120 * choose m 5) * (U ^ (m - 5) * U) := by ac_rfl
        _ ≤ (120 * (5 * (6561 * 19683))) * m ^ 5 * (U ^ (m - 5) * U) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hconst hch)
        _ ≤ (120 * (5 * (6561 * m ^ 3))) * m ^ 5 * (U ^ (m - 5) * U) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 120 (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left 6561 hm3))))
        _ = 120 * (5 * (U ^ (m - 5) * U * (6561 * m ^ 3 * m ^ 5))) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hstep (by omega)
  have htail : 225 * natSum (m - 5) (fun r => f (6 + r)) ≤ 112 * B :=
    geom_tail_bound (m - 5) B (fun r => f (6 + r)) (fun r hr => term_tail_bound m (by omega) r (by omega))
  have hrhs : 1664 * B ≤ 243 * (8 * choose m 2 * U ^ (m - 2) * (3 * m * 4) ^ 2) := by
    have hU2 : B = U ^ (m - 2) * (9 * m * m) * (9 * m * m) := by
      change U ^ m = _; rw [← hU_eq, ← Nat.pow_succ, ← Nat.pow_succ]; congr 1; omega
    have hch2 := two_mul_choose_two m
    have hm26 : 26 * m ≤ 27 * (m - 1) := by omega
    have hval : 8 * choose m 2 * U ^ (m - 2) * (3 * m * 4) ^ 2 =
        576 * (m * (m - 1)) * (m * m) * U ^ (m - 2) := by
      have h144 : (3 * m * 4) ^ 2 = 144 * (m * m) := by
        rw [Nat.pow_succ, Nat.pow_one, show (144 : Nat) = 3 * 4 * (3 * 4) from rfl]; ac_rfl
      rw [h144]
      have h8c : 8 * choose m 2 = 4 * (2 * choose m 2) := by rw [← Nat.mul_assoc]
      rw [h8c, hch2, show (576 : Nat) = 4 * 144 from rfl]; ac_rfl
    rw [hval, hU2]
    have hL : 1664 * (U ^ (m - 2) * (9 * m * m) * (9 * m * m)) = 5184 * (26 * m) * m * (m * m) * U ^ (m - 2) := by
      have : 1664 * 9 * 9 = 5184 * 26 := rfl
      calc 1664 * (U ^ (m - 2) * (9 * m * m) * (9 * m * m)) = (1664 * 9 * 9) * m * m * (m * m) * U ^ (m - 2) := by ac_rfl
        _ = (5184 * 26) * m * m * (m * m) * U ^ (m - 2) := by rw [this]
        _ = 5184 * (26 * m) * m * (m * m) * U ^ (m - 2) := by ac_rfl
    have hR : 243 * (576 * (m * (m - 1)) * (m * m) * U ^ (m - 2)) = 5184 * (27 * (m - 1)) * m * (m * m) * U ^ (m - 2) := by
      have : 243 * 576 = 5184 * 27 := rfl
      calc 243 * (576 * (m * (m - 1)) * (m * m) * U ^ (m - 2)) = (243 * 576) * (m - 1) * m * (m * m) * U ^ (m - 2) := by ac_rfl
        _ = (5184 * 27) * (m - 1) * m * (m * m) * U ^ (m - 2) := by rw [this]
        _ = 5184 * (27 * (m - 1)) * m * (m * m) * U ^ (m - 2) := by ac_rfl
    rw [hL, hR]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5184 hm26)))
  have hcomb : 1476225 * (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + natSum (m - 5) (fun r => f (6 + r))) <
      1476225 * (8 * choose m 2 * U ^ (m - 2) * (3 * m * 4) ^ 2) := by
    have c0 : 1476225 * f 0 = 5904900 * B := by rw [hf0, ← Nat.mul_assoc]
    have c1 : 1476225 * f 1 = 0 := by rw [hf1, Nat.mul_zero]
    have c2 : 1476225 * f 2 ≤ 6400 * B := by
      have : 1476225 = 25 * 59049 := rfl
      rw [this, Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left 25 hf2) (by rw [← Nat.mul_assoc]; exact Nat.le_refl _)
    have c3 : 1476225 * f 3 ≤ 345600 * B := by
      have : 1476225 = 675 * 2187 := rfl
      rw [this, Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left 675 hf3) (by rw [← Nat.mul_assoc]; exact Nat.le_refl _)
    have c4 : 1476225 * f 4 ≤ 3110425 * B := by
      have : 1476225 = 25 * 59049 := rfl
      rw [this, Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left 25 hf4) (by rw [← Nat.mul_assoc]; exact Nat.le_refl _)
    have c5 : 1476225 * f 5 ≤ 125 * B := by
      have : 1476225 = 25 * 59049 := rfl
      rw [this, Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left 25 hf5) (by rw [← Nat.mul_assoc]; exact Nat.le_refl _)
    have ct : 1476225 * natSum (m - 5) (fun r => f (6 + r)) ≤ 734832 * B := by
      have : 1476225 = 6561 * 225 := rfl
      rw [this, Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left 6561 htail) (by rw [← Nat.mul_assoc]; exact Nat.le_refl _)
    have cr : 10108800 * B ≤ 1476225 * (8 * choose m 2 * U ^ (m - 2) * (3 * m * 4) ^ 2) := by
      have : 1476225 = 6075 * 243 := rfl
      rw [this, Nat.mul_assoc]; exact Nat.le_trans (by rw [← Nat.mul_assoc]; exact Nat.le_refl _) (Nat.mul_le_mul_left 6075 hrhs)
    simp only [Nat.mul_add]
    omega
  exact Nat.lt_of_mul_lt_mul_left hcomb

end DicyclicTransfer
