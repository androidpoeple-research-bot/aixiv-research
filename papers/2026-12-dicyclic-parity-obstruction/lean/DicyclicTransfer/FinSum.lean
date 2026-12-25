import DicyclicTransfer.GaussianInt

/-!
# Finite Sums (`intSum`, `gSum`, `natSum`) — Pure-Kernel `Init`-Only
Index-flattening, reindexing, Fubini swap, and indicator-sum helpers.
-/

namespace DicyclicTransfer

def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

def intSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => intSum n f + f n

def gSum : Nat → (Nat → GInt) → GInt
  | 0, _ => 0
  | n + 1, f => gSum n f + f n

theorem natSum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    natSum n f = natSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem natSum_le_natSum {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    natSum n f ≤ natSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [natSum]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem natSum_mul_left (n c : Nat) (f : Nat → Nat) :
    c * natSum n f = natSum n (fun i => c * f i) := by
  induction n with
  | zero => simp [natSum]
  | succ k ih =>
    simp only [natSum, Nat.mul_add, ih]

theorem natSum_mul_right (n c : Nat) (f : Nat → Nat) :
    natSum n f * c = natSum n (fun i => f i * c) := by
  induction n with
  | zero => simp [natSum]
  | succ k ih =>
    simp only [natSum, Nat.add_mul, ih]

theorem natSum_add_shift (a b : Nat) (f : Nat → Nat) :
    natSum (a + b) f = natSum a f + natSum b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [natSum]
  | succ k ih =>
    rw [Nat.add_succ, natSum, ih, natSum, Nat.add_assoc]

theorem intSum_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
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
    c * intSum n f = intSum n (fun i => c * f i) := by
  induction n with
  | zero => simp [intSum]
  | succ k ih => simp only [intSum, Int.mul_add, ih]

theorem intSum_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    intSum n f * c = intSum n (fun i => f i * c) := by
  induction n with
  | zero => simp [intSum]
  | succ k ih => simp only [intSum, Int.add_mul, ih]

theorem intSum_swap (m n : Nat) (f : Nat → Nat → Int) :
    intSum m (fun i => intSum n (fun j => f i j)) =
    intSum n (fun j => intSum m (fun i => f i j)) := by
  induction m with
  | zero => simp [intSum, intSum_zero]
  | succ k ih =>
    simp only [intSum, ih]
    rw [← intSum_add]

theorem intSum_add_shift (a b : Nat) (f : Nat → Int) :
    intSum (a + b) f = intSum a f + intSum b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [intSum]
  | succ k ih =>
    rw [Nat.add_succ, intSum, ih, intSum, Int.add_assoc]

theorem intSum_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ intSum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [intSum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem intSum_le_intSum {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    intSum n f ≤ intSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [intSum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem intSum_ite_eq (n a : Nat) (ha : a < n) (f : Nat → Int) :
    intSum n (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [intSum]
    by_cases hka : k = a
    · subst hka
      have h0 : intSum k (fun i => if i = k then f i else 0) = 0 := by
        rw [intSum_congr (g := fun _ => 0)]
        · exact intSum_zero k
        · intro i hi
          have hne : i ≠ k := Nat.ne_of_lt hi
          simp [hne]
      rw [h0]; simp
    · have ha' : a < k := by omega
      rw [ih ha']; simp [hka]

theorem gSum_congr {n : Nat} {f g : Nat → GInt} (h : ∀ i, i < n → f i = g i) :
    gSum n f = gSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [gSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem gSum_zero (n : Nat) : gSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [gSum, ih, GInt.add_zero]

theorem gSum_add (n : Nat) (f g : Nat → GInt) :
    gSum n (fun i => f i + g i) = gSum n f + gSum n g := by
  induction n with
  | zero => simp [gSum, GInt.add_zero]
  | succ k ih =>
    simp only [gSum, ih]
    apply GInt.ext <;> simp <;> omega

theorem gSum_mul_left (n : Nat) (c : GInt) (f : Nat → GInt) :
    c * gSum n f = gSum n (fun i => c * f i) := by
  induction n with
  | zero => simp [gSum, GInt.mul_zero]
  | succ k ih => simp only [gSum, GInt.left_distrib, ih]

theorem gSum_mul_right (n : Nat) (c : GInt) (f : Nat → GInt) :
    gSum n f * c = gSum n (fun i => f i * c) := by
  induction n with
  | zero => simp [gSum, GInt.zero_mul]
  | succ k ih => simp only [gSum, GInt.right_distrib, ih]

theorem gSum_conj (n : Nat) (f : Nat → GInt) :
    (gSum n f).conj = gSum n (fun i => (f i).conj) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [gSum, GInt.conj_add, ih]

theorem gSum_swap (m n : Nat) (f : Nat → Nat → GInt) :
    gSum m (fun i => gSum n (fun j => f i j)) =
    gSum n (fun j => gSum m (fun i => f i j)) := by
  induction m with
  | zero => simp [gSum, gSum_zero]
  | succ k ih =>
    simp only [gSum, ih]
    rw [← gSum_add]

theorem gSum_add_shift (a b : Nat) (f : Nat → GInt) :
    gSum (a + b) f = gSum a f + gSum b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [gSum, GInt.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, gSum, ih, gSum, GInt.add_assoc]

theorem gSum_mul_eq_double (m n : Nat) (f : Nat → GInt) :
    gSum (m * n) f = gSum m (fun i => gSum n (fun j => f (i * n + j))) := by
  induction m with
  | zero => simp [gSum]
  | succ k ih =>
    rw [Nat.succ_mul, gSum_add_shift, ih, gSum]

theorem gSum_ite_eq (n a : Nat) (ha : a < n) (f : Nat → GInt) :
    gSum n (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [gSum]
    by_cases hka : k = a
    · subst hka
      have h0 : gSum k (fun i => if i = k then f i else 0) = 0 := by
        rw [gSum_congr (g := fun _ => 0)]
        · exact gSum_zero k
        · intro i hi
          have hne : i ≠ k := Nat.ne_of_lt hi
          simp [hne]
      rw [h0, GInt.zero_add]; simp
    · have ha' : a < k := by omega
      rw [ih ha']; simp [hka, GInt.add_zero]

theorem gSum_ofInt (n : Nat) (f : Nat → Int) :
    gSum n (fun i => GInt.ofInt (f i)) = GInt.ofInt (intSum n f) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [gSum, intSum, ih, GInt.ofInt_add]

end DicyclicTransfer
