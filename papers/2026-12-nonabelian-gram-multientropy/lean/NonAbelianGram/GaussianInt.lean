/-!
# Gaussian Integers (`GInt`) — Pure-Kernel `Init`-Only Arithmetic
Provides exact Gaussian integer arithmetic, squared norm, multiplicativity,
Lagrange/Cauchy-Schwarz helpers, and exact sum-of-squares identities.
-/

namespace NonAbelianGram

structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GInt

def zero : GInt := ⟨0, 0⟩
def one : GInt := ⟨1, 0⟩
def add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GInt) : GInt := ⟨-a.re, -a.im⟩
def mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GInt) : GInt := ⟨a.re, -a.im⟩
def normSq (a : GInt) : Int := a.re * a.re + a.im * a.im

instance : Zero GInt := ⟨zero⟩
instance : One GInt := ⟨one⟩
instance : Add GInt := ⟨add⟩
instance : Sub GInt := ⟨sub⟩
instance : Neg GInt := ⟨neg⟩
instance : Mul GInt := ⟨mul⟩

@[simp] theorem zero_re : (0 : GInt).re = 0 := rfl
@[simp] theorem zero_im : (0 : GInt).im = 0 := rfl
@[simp] theorem one_re : (1 : GInt).re = 1 := rfl
@[simp] theorem one_im : (1 : GInt).im = 0 := rfl
@[simp] theorem add_re (a b : GInt) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : GInt) : (a + b).im = a.im + b.im := rfl
@[simp] theorem sub_re (a b : GInt) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : GInt) : (a - b).im = a.im - b.im := rfl
@[simp] theorem neg_re (a : GInt) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : GInt) : (-a).im = -a.im := rfl
@[simp] theorem mul_re (a b : GInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : GInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem conj_re (a : GInt) : a.conj.re = a.re := rfl
@[simp] theorem conj_im (a : GInt) : a.conj.im = -a.im := rfl

theorem ext {a b : GInt} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; cases hre; cases him; rfl

theorem add_comm (a b : GInt) : a + b = b + a := by
  apply ext <;> simp [Int.add_comm]

theorem add_assoc (a b c : GInt) : a + b + c = a + (b + c) := by
  apply ext <;> simp [Int.add_assoc]

theorem zero_add (a : GInt) : 0 + a = a := by
  apply ext <;> simp

theorem add_zero (a : GInt) : a + 0 = a := by
  apply ext <;> simp

theorem mul_comm (a b : GInt) : a * b = b * a := by
  apply ext
  · simp [Int.mul_comm]
  · simp [Int.mul_comm, Int.add_comm]

theorem mul_zero (a : GInt) : a * 0 = 0 := by
  apply ext <;> simp

theorem zero_mul (a : GInt) : 0 * a = 0 := by
  apply ext <;> simp

theorem mul_one (a : GInt) : a * 1 = a := by
  apply ext <;> simp

theorem one_mul (a : GInt) : 1 * a = a := by
  apply ext <;> simp

theorem left_distrib (a b c : GInt) : a * (b + c) = a * b + a * c := by
  apply ext <;> simp only [mul_re, mul_im, add_re, add_im, Int.mul_add] <;> omega

theorem right_distrib (a b c : GInt) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : GInt) : a * b * c = a * (b * c) := by
  apply ext
  · simp only [mul_re, mul_im]
    have h1 : (a.re * b.re - a.im * b.im) * c.re = a.re * b.re * c.re - a.im * b.im * c.re := Int.sub_mul _ _ _
    have h2 : (a.re * b.im + a.im * b.re) * c.im = a.re * b.im * c.im + a.im * b.re * c.im := Int.add_mul _ _ _
    have h3 : a.re * (b.re * c.re - b.im * c.im) = a.re * (b.re * c.re) - a.re * (b.im * c.im) := Int.mul_sub _ _ _
    have h4 : a.im * (b.re * c.im + b.im * c.re) = a.im * (b.re * c.im) + a.im * (b.im * c.re) := Int.mul_add _ _ _
    rw [h1, h2, h3, h4]
    simp only [Int.mul_assoc]
    omega
  · simp only [mul_re, mul_im]
    have h1 : (a.re * b.re - a.im * b.im) * c.im = a.re * b.re * c.im - a.im * b.im * c.im := Int.sub_mul _ _ _
    have h2 : (a.re * b.im + a.im * b.re) * c.re = a.re * b.im * c.re + a.im * b.re * c.re := Int.add_mul _ _ _
    have h3 : a.re * (b.re * c.im + b.im * c.re) = a.re * (b.re * c.im) + a.re * (b.im * c.re) := Int.mul_add _ _ _
    have h4 : a.im * (b.re * c.re - b.im * c.im) = a.im * (b.re * c.re) - a.im * (b.im * c.im) := Int.mul_sub _ _ _
    rw [h1, h2, h3, h4]
    simp only [Int.mul_assoc]
    omega

theorem conj_conj (a : GInt) : a.conj.conj = a := by
  apply ext <;> simp

theorem conj_add (a b : GInt) : (a + b).conj = a.conj + b.conj := by
  apply ext <;> simp <;> omega

theorem conj_mul (a b : GInt) : (a * b).conj = a.conj * b.conj := by
  apply ext
  · simp only [conj_re, mul_re, conj_im, Int.neg_mul_neg]
  · simp only [conj_im, mul_im, conj_re, Int.mul_neg, Int.neg_mul]
    omega

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact Int.mul_nonneg h' h'

theorem normSq_nonneg (a : GInt) : 0 ≤ a.normSq := by
  unfold normSq
  have h1 := sq_nonneg a.re
  have h2 := sq_nonneg a.im
  omega

theorem re_sq_le_normSq (a : GInt) : a.re * a.re ≤ a.normSq := by
  unfold normSq
  have h := sq_nonneg a.im
  omega

theorem normSq_conj (a : GInt) : a.conj.normSq = a.normSq := by
  unfold normSq
  simp [Int.neg_mul_neg]

theorem normSq_mul (a b : GInt) : (a * b).normSq = a.normSq * b.normSq := by
  unfold normSq
  simp only [mul_re, mul_im]
  have h1 : (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im) =
      (a.re * b.re) * (a.re * b.re) - (a.re * b.re) * (a.im * b.im)
      - (a.im * b.im) * (a.re * b.re) + (a.im * b.im) * (a.im * b.im) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h2 : (a.re * b.im + a.im * b.re) * (a.re * b.im + a.im * b.re) =
      (a.re * b.im) * (a.re * b.im) + (a.re * b.im) * (a.im * b.re)
      + (a.im * b.re) * (a.re * b.im) + (a.im * b.re) * (a.im * b.re) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h3 : (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) =
      (a.re * a.re) * (b.re * b.re) + (a.re * a.re) * (b.im * b.im)
      + (a.im * a.im) * (b.re * b.re) + (a.im * a.im) * (b.im * b.im) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have c1 : (a.re * b.re) * (a.re * b.re) = (a.re * a.re) * (b.re * b.re) := by
    calc (a.re * b.re) * (a.re * b.re) = a.re * (b.re * a.re) * b.re := by simp [Int.mul_assoc]
    _ = a.re * (a.re * b.re) * b.re := by rw [Int.mul_comm b.re a.re]
    _ = (a.re * a.re) * (b.re * b.re) := by simp [Int.mul_assoc]
  have c2 : (a.im * b.im) * (a.im * b.im) = (a.im * a.im) * (b.im * b.im) := by
    calc (a.im * b.im) * (a.im * b.im) = a.im * (b.im * a.im) * b.im := by simp [Int.mul_assoc]
    _ = a.im * (a.im * b.im) * b.im := by rw [Int.mul_comm b.im a.im]
    _ = (a.im * a.im) * (b.im * b.im) := by simp [Int.mul_assoc]
  have c3 : (a.re * b.im) * (a.re * b.im) = (a.re * a.re) * (b.im * b.im) := by
    calc (a.re * b.im) * (a.re * b.im) = a.re * (b.im * a.re) * b.im := by simp [Int.mul_assoc]
    _ = a.re * (a.re * b.im) * b.im := by rw [Int.mul_comm b.im a.re]
    _ = (a.re * a.re) * (b.im * b.im) := by simp [Int.mul_assoc]
  have c4 : (a.im * b.re) * (a.im * b.re) = (a.im * a.im) * (b.re * b.re) := by
    calc (a.im * b.re) * (a.im * b.re) = a.im * (b.re * a.im) * b.re := by simp [Int.mul_assoc]
    _ = a.im * (a.im * b.re) * b.re := by rw [Int.mul_comm b.re a.im]
    _ = (a.im * a.im) * (b.re * b.re) := by simp [Int.mul_assoc]
  have c5 : (a.re * b.re) * (a.im * b.im) = (a.re * b.im) * (a.im * b.re) := by
    calc (a.re * b.re) * (a.im * b.im) = a.re * (b.re * a.im) * b.im := by simp [Int.mul_assoc]
    _ = a.re * (a.im * b.re) * b.im := by rw [Int.mul_comm b.re a.im]
    _ = a.re * (a.im * (b.re * b.im)) := by simp [Int.mul_assoc]
    _ = a.re * (a.im * (b.im * b.re)) := by rw [Int.mul_comm b.re b.im]
    _ = a.re * ((a.im * b.im) * b.re) := by simp [Int.mul_assoc]
    _ = a.re * ((b.im * a.im) * b.re) := by rw [Int.mul_comm a.im b.im]
    _ = (a.re * b.im) * (a.im * b.re) := by simp [Int.mul_assoc]
  have c6 : (a.im * b.im) * (a.re * b.re) = (a.im * b.re) * (a.re * b.im) := by
    rw [Int.mul_comm (a.im * b.im), Int.mul_comm (a.im * b.re), c5]
  rw [h1, h2, h3, c1, c2, c3, c4, c5, c6]
  omega

theorem int_le_of_sq_le_sq {a b : Int} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hgt : b < a
  · have hpos : 0 < a - b := by omega
    have hsum : 0 < a + b := by omega
    have hmul : 0 < (a - b) * (a + b) := Int.mul_pos hpos hsum
    have hdiff : (a - b) * (a + b) = a * a - b * b := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
    omega
  · omega

theorem re_mul_conj (a : GInt) : (a * a.conj).re = a.normSq := by
  unfold normSq
  simp only [mul_re, conj_re, conj_im, Int.mul_neg]
  omega

theorem im_mul_conj (a : GInt) : (a * a.conj).im = 0 := by
  simp only [mul_im, conj_re, conj_im, Int.mul_neg, Int.mul_comm]
  omega

theorem re_mul_conj_comm (a b : GInt) : (a * b.conj).re = (b * a.conj).re := by
  simp only [mul_re, conj_re, conj_im, Int.mul_neg, Int.mul_comm]

theorem im_mul_conj_antisym (a b : GInt) : (a * b.conj).im = -(b * a.conj).im := by
  simp only [mul_im, conj_re, conj_im, Int.mul_neg, Int.mul_comm]
  omega

theorem sos_diff_identity (a b : GInt) :
    (a - b).normSq = a.normSq + b.normSq - 2 * (a * b.conj).re := by
  unfold normSq
  simp only [sub_re, sub_im, mul_re, conj_re, conj_im, Int.mul_neg]
  have h1 : (a.re - b.re) * (a.re - b.re) = a.re * a.re - a.re * b.re - b.re * a.re + b.re * b.re := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h2 : (a.im - b.im) * (a.im - b.im) = a.im * a.im - a.im * b.im - b.im * a.im + b.im * b.im := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [h1, h2, Int.mul_comm b.re a.re, Int.mul_comm b.im a.im]
  omega

theorem sos_add_identity (a b : GInt) :
    (a + b).normSq = a.normSq + b.normSq + 2 * (a * b.conj).re := by
  unfold normSq
  simp only [add_re, add_im, mul_re, conj_re, conj_im, Int.mul_neg]
  have h1 : (a.re + b.re) * (a.re + b.re) = a.re * a.re + a.re * b.re + b.re * a.re + b.re * b.re := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h2 : (a.im + b.im) * (a.im + b.im) = a.im * a.im + a.im * b.im + b.im * a.im + b.im * b.im := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  rw [h1, h2, Int.mul_comm b.re a.re, Int.mul_comm b.im a.im]
  omega

end GInt
end NonAbelianGram
