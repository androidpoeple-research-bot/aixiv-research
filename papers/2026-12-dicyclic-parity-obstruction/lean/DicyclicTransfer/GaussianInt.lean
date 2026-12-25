/-!
# Gaussian Integers (`GInt`) — Pure-Kernel `Init`-Only Arithmetic
Exact Gaussian integer ring operations and conjugation helpers for the
dicyclic replica transfer-matrix formalization.
-/

namespace DicyclicTransfer

structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GInt

def zero : GInt := ⟨0, 0⟩
def one : GInt := ⟨1, 0⟩
def ofInt (n : Int) : GInt := ⟨n, 0⟩
def add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GInt) : GInt := ⟨-a.re, -a.im⟩
def mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GInt) : GInt := ⟨a.re, -a.im⟩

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
@[simp] theorem ofInt_re (n : Int) : (ofInt n).re = n := rfl
@[simp] theorem ofInt_im (n : Int) : (ofInt n).im = 0 := rfl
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

theorem conj_zero : (0 : GInt).conj = 0 := rfl

theorem conj_one : (1 : GInt).conj = 1 := rfl

theorem conj_conj (a : GInt) : a.conj.conj = a := by
  apply ext <;> simp

theorem conj_add (a b : GInt) : (a + b).conj = a.conj + b.conj := by
  apply ext <;> simp <;> omega

theorem conj_mul (a b : GInt) : (a * b).conj = a.conj * b.conj := by
  apply ext
  · simp only [conj_re, mul_re, conj_im, Int.neg_mul_neg]
  · simp only [conj_im, mul_im, conj_re, Int.mul_neg, Int.neg_mul]
    omega

theorem conj_eq_self_imp_im_zero {a : GInt} (h : a.conj = a) : a.im = 0 := by
  have him : a.conj.im = a.im := congrArg GInt.im h
  simp only [conj_im] at him
  omega

theorem ofInt_add (x y : Int) : ofInt (x + y) = ofInt x + ofInt y := by
  apply ext <;> simp

theorem ofInt_mul (x y : Int) : ofInt (x * y) = ofInt x * ofInt y := by
  apply ext <;> simp

end GInt
end DicyclicTransfer
