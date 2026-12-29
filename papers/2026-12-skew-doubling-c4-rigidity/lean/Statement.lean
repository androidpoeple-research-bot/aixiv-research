/-
  Statement.lean
  Pure-Init Lean 4.37.1 definitions for labeled tournaments, skew-doubling D(A),
  iterated skew-doubling D^(m)(A), exact cycle counts c3 and c4, and finite sums.
-/

namespace SkewDoublingC4

/-- A labeled tournament on `k` vertices `Fin k`. -/
structure Tour (k : Nat) where
  adj : Fin k → Fin k → Bool
  irrefl : ∀ i, adj i i = false
  asym : ∀ i j, i ≠ j → adj i j = !adj j i

/-- The canonical transitive tournament `U_k` on `k` vertices (`i → j` iff `i < j`). -/
def transitiveTour (k : Nat) : Tour k where
  adj i j := decide (i.val < j.val)
  irrefl i := by simp
  asym i j h := by
    have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
    by_cases hlt : i.val < j.val
    · have hgt : ¬ j.val < i.val := by omega
      simp [hlt, hgt]
    · have hgt : j.val < i.val := by omega
      simp [hlt, hgt]

/--
  Skew-doubled tournament `D(A)` on `2 * k` vertices, indexed as `u = 2 * i + b`
  where `i = u / 2 ∈ Fin k` is the base vertex and `b = u % 2 ∈ {0, 1}` is the copy bit.
  Block Seidel matrix `S(D(A)) = [[A, I - A], [-I - A, A]]`:
  - Same base vertex (`i = j`): `(i, 0) → (i, 1)`.
  - Distinct base vertices (`i ≠ j`): `(i, b1) → (j, b2)` iff `A.adj i j` (when `b1 = b2`)
    or `!A.adj i j` (when `b1 ≠ b2`).
-/
def skewDoubleAdj {k : Nat} (A : Tour k) (u v : Fin (2 * k)) : Bool :=
  let i : Fin k := ⟨u.val / 2, by omega⟩
  let j : Fin k := ⟨v.val / 2, by omega⟩
  let bu : Bool := decide (u.val % 2 = 1)
  let bv : Bool := decide (v.val % 2 = 1)
  if u.val / 2 = v.val / 2 then
    (!bu) && bv
  else if bu == bv then
    A.adj i j
  else
    !A.adj i j

def skewDouble {k : Nat} (A : Tour k) : Tour (2 * k) where
  adj := skewDoubleAdj A
  irrefl u := by
    unfold skewDoubleAdj
    simp only [↓reduceIte]
    cases decide (u.val % 2 = 1) <;> rfl
  asym u v hne := by
    unfold skewDoubleAdj
    by_cases hdiv : u.val / 2 = v.val / 2
    · have hdiv' : v.val / 2 = u.val / 2 := hdiv.symm
      have hmod : u.val % 2 ≠ v.val % 2 := by
        intro hm
        apply hne
        apply Fin.ext
        omega
      dsimp only; rw [ite_eq_left hdiv, ite_eq_left hdiv']
      have hu : u.val % 2 = 0 ∨ u.val % 2 = 1 := by omega
      have hv : v.val % 2 = 0 ∨ v.val % 2 = 1 := by omega
      rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
      · omega
      · simp [hu0, hv1]
      · simp [hu1, hv0]
      · omega
    · have hdiv' : v.val / 2 ≠ u.val / 2 := Ne.symm hdiv
      have hij : (⟨u.val / 2, by omega⟩ : Fin k) ≠ ⟨v.val / 2, by omega⟩ := by
        intro heq
        apply hdiv
        exact congrArg Fin.val heq
      have hasym := A.asym ⟨u.val / 2, by omega⟩ ⟨v.val / 2, by omega⟩ hij
      dsimp only; rw [ite_eq_right hdiv, ite_eq_right hdiv']
      have hbeq : (decide (u.val % 2 = 1) == decide (v.val % 2 = 1)) =
                  (decide (v.val % 2 = 1) == decide (u.val % 2 = 1)) := by
        cases decide (u.val % 2 = 1) <;> cases decide (v.val % 2 = 1) <;> rfl
      rw [hbeq]
      cases (decide (v.val % 2 = 1) == decide (u.val % 2 = 1))
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hasym, Bool.not_not]
      · simp only [↓reduceIte]; exact hasym

/-- Vertex count `2^m * k` written structurally to avoid dependent casts in `iterSkewDouble`. -/
def iterSize : Nat → Nat → Nat
  | 0, k => k
  | m + 1, k => 2 * iterSize m k

theorem iterSize_eq (m k : Nat) : iterSize m k = 2 ^ m * k := by
  induction m with
  | zero => simp [iterSize]
  | succ m ih =>
    simp only [iterSize, ih, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]

/-- Iterated skew-doubling `D^(m)(A)` on `iterSize m k = 2^m * k` vertices. -/
def iterSkewDouble : (m : Nat) → {k : Nat} → Tour k → Tour (iterSize m k)
  | 0, _, A => A
  | m + 1, _, A => skewDouble (iterSkewDouble m A)

/-- Binomial coefficient `C(n, r)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => binom n r + binom n (r + 1)

/-- Finite sum over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Indicator of a canonical directed 3-cycle `(u0, u1, u2)` with unique minimum `u0`. -/
def isC3 {n : Nat} (T : Tour n) (u0 u1 u2 : Fin n) : Bool :=
  decide (u0.val < u1.val) && decide (u0.val < u2.val) && decide (u1 ≠ u2) &&
  T.adj u0 u1 && T.adj u1 u2 && T.adj u2 u0

/-- Exact number of directed 3-cycles in `T`. -/
def c3 {n : Nat} (T : Tour n) : Nat :=
  sumFin n fun u0 =>
  sumFin n fun u1 =>
  sumFin n fun u2 =>
    if isC3 T u0 u1 u2 then 1 else 0

/-- Indicator of a canonical directed 4-cycle `(u0, u1, u2, u3)` with unique minimum `u0`. -/
def isC4 {n : Nat} (T : Tour n) (u0 u1 u2 u3 : Fin n) : Bool :=
  decide (u0.val < u1.val) && decide (u0.val < u2.val) && decide (u0.val < u3.val) &&
  decide (u1 ≠ u2) && decide (u1 ≠ u3) && decide (u2 ≠ u3) &&
  T.adj u0 u1 && T.adj u1 u2 && T.adj u2 u3 && T.adj u3 u0

/-- Exact number of directed 4-cycles in `T`. -/
def c4 {n : Nat} (T : Tour n) : Nat :=
  sumFin n fun u0 =>
  sumFin n fun u1 =>
  sumFin n fun u2 =>
  sumFin n fun u3 =>
    if isC4 T u0 u1 u2 u3 then 1 else 0

/-! ### Basic `sumFin` and `binom` lemmas -/

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_eq_zero {n : Nat} {f : Fin n → Nat} (h : ∀ i, f i = 0) :
    sumFin n f = 0 := by
  rw [sumFin_congr h, sumFin_zero]

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.succ_mul]

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.mul_add]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumFin, sumFin_zero]
  | succ m ih =>
    simp only [sumFin]
    rw [ih, ← sumFin_add]

theorem sumFin_ite_eq {n : Nat} (a : Fin n) (f : Fin n → Nat) :
    sumFin n (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [sumFin]
    by_cases h : a.val = n
    · have ha : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h
      subst ha
      have hzero : sumFin n (fun i =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩
          then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) = 0 := by
        apply sumFin_eq_zero
        intro i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp at hv
          omega
        simp [hne]
      rw [hzero]
      simp
    · have hlt : a.val < n := by omega
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ a := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
      simp only [hne, ↓reduceIte, Nat.add_zero]
      have hcongr : sumFin n (fun i =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = a
          then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) =
          sumFin n (fun i => if i = ⟨a.val, hlt⟩ then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) := by
        apply sumFin_congr
        intro i
        by_cases he : i.val = a.val
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = a := Fin.ext he
          have h2 : i = ⟨a.val, hlt⟩ := Fin.ext he
          simp [h2]
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ a := fun hx => he (congrArg Fin.val hx)
          have h2 : i ≠ ⟨a.val, hlt⟩ := fun hx => he (congrArg Fin.val hx)
          rw [ite_eq_right h1, ite_eq_right h2]
      rw [hcongr, ih ⟨a.val, hlt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

theorem sumFin_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    exact Nat.add_le_add (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFin_eq_of_le {n : Nat} {f g : Fin n → Nat} (hle : ∀ i, f i ≤ g i) :
    sumFin n f = sumFin n g ↔ ∀ i, f i = g i := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ n ih =>
    simp only [sumFin]
    have hsumle : sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤
                  sumFin n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      sumFin_le (fun i => hle ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hlast : f ⟨n, Nat.lt_succ_self n⟩ ≤ g ⟨n, Nat.lt_succ_self n⟩ :=
      hle ⟨n, Nat.lt_succ_self n⟩
    constructor
    · intro heq i
      have h1 : sumFin n (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
                sumFin n (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := by omega
      have h2 : f ⟨n, Nat.lt_succ_self n⟩ = g ⟨n, Nat.lt_succ_self n⟩ := by omega
      by_cases hi : i.val < n
      · exact (ih (fun j => hle ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).mp h1 ⟨i.val, hi⟩
      · have hi2 : i.val < n + 1 := i.isLt
        have hin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
        rw [hin]; exact h2
    · intro hall
      rw [(ih (fun j => hle ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).mpr (fun j => hall ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩),
          hall ⟨n, Nat.lt_succ_self n⟩]

/-- Splitting `sumFin (2 * k)` into pairs `(2 * i, 2 * i + 1)`. -/
theorem sumFin_double {k : Nat} (f : Fin (2 * k) → Nat) :
    sumFin (2 * k) f =
    sumFin k (fun i => f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : ∀ (n : Nat) (g : Fin (n + 2) → Nat),
        sumFin (n + 2) g = sumFin n (fun j => g ⟨j.val, by omega⟩) + (g ⟨n, by omega⟩ + g ⟨n + 1, by omega⟩) := by
      intro n g
      simp only [sumFin]
      omega
    have hmul : 2 * (k + 1) = 2 * k + 2 := by omega
    have hcast : sumFin (2 * (k + 1)) f = sumFin (2 * k + 2) (fun j => f ⟨j.val, by omega⟩) := by
      cases hmul
      rfl
    rw [hcast, hstep (2 * k), ih (fun j => f ⟨j.val, by omega⟩)]
    simp only [sumFin]

/-! ### Cycle counts of the transitive tournament `U_k` -/

theorem c3_transitive (k : Nat) : c3 (transitiveTour k) = 0 := by
  unfold c3
  apply sumFin_eq_zero; intro u0
  apply sumFin_eq_zero; intro u1
  apply sumFin_eq_zero; intro u2
  unfold isC3 transitiveTour
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  · omega
  · rfl

theorem c4_transitive (k : Nat) : c4 (transitiveTour k) = 0 := by
  unfold c4
  apply sumFin_eq_zero; intro u0
  apply sumFin_eq_zero; intro u1
  apply sumFin_eq_zero; intro u2
  apply sumFin_eq_zero; intro u3
  unfold isC4 transitiveTour
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  · omega
  · rfl

/-! ### Binomial sum identities -/

theorem sumFin_lt1 (k : Nat) :
    sumFin k (fun _ => 1) = binom k 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change sumFin k (fun _ => 1) + 1 = binom k 0 + binom k 1
    rw [ih]; simp [binom]; omega

theorem sumFin_lt2 (k : Nat) :
    sumFin k (fun i => sumFin k (fun j => if i.val < j.val then 1 else 0)) = binom k 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, binom]
    have hlast : sumFin k (fun j => if k < j.val then 1 else 0) + (if k < k then 1 else 0) = 0 := by
      have h1 : sumFin k (fun j => if k < j.val then 1 else 0) = 0 :=
        sumFin_eq_zero fun j => by
          have hjk : ¬ k < j.val := by omega
          simp [hjk]
      simp [h1]
    rw [hlast, Nat.add_zero, sumFin_add, ih]
    have h1 : sumFin k (fun i => if i.val < k then 1 else 0) = binom k 1 := by
      rw [← sumFin_lt1 k]
      exact sumFin_congr fun i => by simp [i.isLt]
    rw [h1, Nat.add_comm]

theorem sumFin_lt3 (k : Nat) :
    sumFin k (fun i => sumFin k (fun j => sumFin k (fun l =>
      if i.val < j.val ∧ j.val < l.val then 1 else 0))) = binom k 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, binom]
    have hlastI : sumFin k (fun j => sumFin k (fun l => if k < j.val ∧ j.val < l.val then 1 else 0) +
        (if k < j.val ∧ j.val < k then 1 else 0)) +
      (sumFin k (fun l => if k < k ∧ k < l.val then 1 else 0) + (if k < k ∧ k < k then 1 else 0)) = 0 := by
      have h1 : sumFin k (fun j => sumFin k (fun l => if k < j.val ∧ j.val < l.val then 1 else 0) +
          (if k < j.val ∧ j.val < k then 1 else 0)) = 0 := by
        apply sumFin_eq_zero; intro j
        have hj : ¬ k < j.val := by omega
        have hs : sumFin k (fun l => if k < j.val ∧ j.val < l.val then 1 else 0) = 0 :=
          sumFin_eq_zero fun l => by simp [hj]
        rw [hs]; simp [hj]
      have h2 : sumFin k (fun l => if k < k ∧ k < l.val then 1 else 0) = 0 :=
        sumFin_eq_zero fun l => by simp
      rw [h1, h2]; simp
    rw [hlastI, Nat.add_zero]
    have hsplit : sumFin k (fun i =>
        (sumFin k (fun j => sumFin k (fun l => if i.val < j.val ∧ j.val < l.val then 1 else 0) +
          (if i.val < j.val ∧ j.val < k then 1 else 0))) +
        (sumFin k (fun l => if i.val < k ∧ k < l.val then 1 else 0) + (if i.val < k ∧ k < k then 1 else 0))) =
      sumFin k (fun i => sumFin k (fun j => sumFin k (fun l => if i.val < j.val ∧ j.val < l.val then 1 else 0))) +
      sumFin k (fun i => sumFin k (fun j => if i.val < j.val then 1 else 0)) := by
      rw [← sumFin_add]
      apply sumFin_congr; intro i
      have hl : sumFin k (fun l => if i.val < k ∧ k < l.val then 1 else 0) = 0 :=
        sumFin_eq_zero fun l => by
          have hlk : ¬ k < l.val := by omega
          simp [hlk]
      rw [hl]
      simp only [Nat.lt_irrefl, and_false, ↓reduceIte, Nat.add_zero]
      rw [sumFin_add]
      congr 1
      exact sumFin_congr fun j => by simp [j.isLt]
    rw [hsplit, ih, sumFin_lt2 k, Nat.add_comm]

theorem sumFin_lt4 (k : Nat) :
    sumFin k (fun i => sumFin k (fun j => sumFin k (fun l => sumFin k (fun m =>
      if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then 1 else 0)))) = binom k 4 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, binom]
    have hzeroI : sumFin k (fun j =>
        sumFin k (fun l =>
          sumFin k (fun m => if k < j.val ∧ j.val < l.val ∧ l.val < m.val then 1 else 0) +
          (if k < j.val ∧ j.val < l.val ∧ l.val < k then 1 else 0)) +
        (sumFin k (fun m => if k < j.val ∧ j.val < k ∧ k < m.val then 1 else 0) +
          (if k < j.val ∧ j.val < k ∧ k < k then 1 else 0))) +
      (sumFin k (fun l =>
          sumFin k (fun m => if k < k ∧ k < l.val ∧ l.val < m.val then 1 else 0) +
          (if k < k ∧ k < l.val ∧ l.val < k then 1 else 0)) +
        (sumFin k (fun m => if k < k ∧ k < k ∧ k < m.val then 1 else 0) +
          (if k < k ∧ k < k ∧ k < k then 1 else 0))) = 0 := by
      have h1 : sumFin k (fun j =>
          sumFin k (fun l =>
            sumFin k (fun m => if k < j.val ∧ j.val < l.val ∧ l.val < m.val then 1 else 0) +
            (if k < j.val ∧ j.val < l.val ∧ l.val < k then 1 else 0)) +
          (sumFin k (fun m => if k < j.val ∧ j.val < k ∧ k < m.val then 1 else 0) +
            (if k < j.val ∧ j.val < k ∧ k < k then 1 else 0))) = 0 := by
        apply sumFin_eq_zero; intro j
        have hj : ¬ k < j.val := by omega
        have ha : sumFin k (fun l =>
            sumFin k (fun m => if k < j.val ∧ j.val < l.val ∧ l.val < m.val then 1 else 0) +
            (if k < j.val ∧ j.val < l.val ∧ l.val < k then 1 else 0)) = 0 := by
          apply sumFin_eq_zero; intro l
          have hb : sumFin k (fun m => if k < j.val ∧ j.val < l.val ∧ l.val < m.val then 1 else 0) = 0 :=
            sumFin_eq_zero fun m => by simp [hj]
          rw [hb]; simp [hj]
        have hc : sumFin k (fun m => if k < j.val ∧ j.val < k ∧ k < m.val then 1 else 0) = 0 :=
          sumFin_eq_zero fun m => by simp [hj]
        rw [ha, hc]; simp [hj]
      have h2 : sumFin k (fun l =>
          sumFin k (fun m => if k < k ∧ k < l.val ∧ l.val < m.val then 1 else 0) +
          (if k < k ∧ k < l.val ∧ l.val < k then 1 else 0)) = 0 := by
        apply sumFin_eq_zero; intro l
        have hb : sumFin k (fun m => if k < k ∧ k < l.val ∧ l.val < m.val then 1 else 0) = 0 :=
          sumFin_eq_zero fun m => by simp
        rw [hb]; simp
      have h3 : sumFin k (fun m => if k < k ∧ k < k ∧ k < m.val then 1 else 0) = 0 :=
        sumFin_eq_zero fun m => by simp
      rw [h1, h2, h3]; simp
    rw [hzeroI, Nat.add_zero]
    have hsplit : sumFin k (fun i =>
        sumFin k (fun j =>
          sumFin k (fun l =>
            sumFin k (fun m => if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then 1 else 0) +
            (if i.val < j.val ∧ j.val < l.val ∧ l.val < k then 1 else 0)) +
          (sumFin k (fun m => if i.val < j.val ∧ j.val < k ∧ k < m.val then 1 else 0) +
            (if i.val < j.val ∧ j.val < k ∧ k < k then 1 else 0))) +
        (sumFin k (fun l =>
            sumFin k (fun m => if i.val < k ∧ k < l.val ∧ l.val < m.val then 1 else 0) +
            (if i.val < k ∧ k < l.val ∧ l.val < k then 1 else 0)) +
          (sumFin k (fun m => if i.val < k ∧ k < k ∧ k < m.val then 1 else 0) +
            (if i.val < k ∧ k < k ∧ k < k then 1 else 0)))) =
      sumFin k (fun i => sumFin k (fun j => sumFin k (fun l => sumFin k (fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then 1 else 0)))) +
      sumFin k (fun i => sumFin k (fun j => sumFin k (fun l =>
        if i.val < j.val ∧ j.val < l.val then 1 else 0))) := by
      rw [← sumFin_add]
      apply sumFin_congr; intro i
      have h1 : sumFin k (fun l =>
          sumFin k (fun m => if i.val < k ∧ k < l.val ∧ l.val < m.val then 1 else 0) +
          (if i.val < k ∧ k < l.val ∧ l.val < k then 1 else 0)) = 0 := by
        apply sumFin_eq_zero; intro l
        have hl : ¬ k < l.val := by omega
        have hm : sumFin k (fun m => if i.val < k ∧ k < l.val ∧ l.val < m.val then 1 else 0) = 0 :=
          sumFin_eq_zero fun m => by simp [hl]
        rw [hm]; simp [hl]
      have h2 : sumFin k (fun m => if i.val < k ∧ k < k ∧ k < m.val then 1 else 0) = 0 :=
        sumFin_eq_zero fun m => by simp
      rw [h1, h2]
      simp only [Nat.lt_irrefl, and_false, ↓reduceIte, Nat.add_zero]
      rw [← sumFin_add]
      apply sumFin_congr; intro j
      have h3 : sumFin k (fun m => if i.val < j.val ∧ j.val < k ∧ k < m.val then 1 else 0) = 0 :=
        sumFin_eq_zero fun m => by
          have hmk : ¬ k < m.val := by omega
          simp [hmk]
      rw [h3]
      simp only [Nat.add_zero]
      rw [sumFin_add]
      congr 1
      exact sumFin_congr fun l => by simp [l.isLt]
    rw [hsplit, ih, sumFin_lt3 k, Nat.add_comm]

theorem binom_pascal (k : Nat) : binom (k + 1) 3 = binom k 2 + binom k 3 := by
  rfl

end SkewDoublingC4
