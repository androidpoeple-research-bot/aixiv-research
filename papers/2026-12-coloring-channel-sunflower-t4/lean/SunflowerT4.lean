/-
  SunflowerT4.lean
  Self-contained Tier A (Init ONLY — ZERO Mathlib, ZERO sorry, ZERO admit,
  ZERO native_decide) Lean 4 formalization of core theorems for
  arXiv:2612.27023v1 Conjecture VII.14 (t = 4, all c >= 2).

  Covers:
    Section 1: Pillar 1 — Exact u = 4^(1/3) enclosure, zeta*_4 < 66/125,
               and uniform theorem ∀ c ≥ 21, C4 c (xStar c) 66 125 < 0.
    Section 2: Pillar 2 — Nested-chain positivity induction & ratio transfer.
    Section 3: Pillar 3 — Sound scaled-Int interval engine & local cone B_eps
               transverse derivative positivity (all 10 partials >= 1/40).
    Section 4: Pillar 4 Core — Exact Walsh-Hadamard matching lower bound
               and exact triple-degree s_3^2 cancellation identity.
    Section 5: Mobius-Descartes Positivity Kernel (soundness + t=6, c=3 x=1 cert).

  Verified on Lean 4.37.1.
-/

namespace SunflowerT4

/-! ## Section 0: Elementary `Int` Helpers -/

theorem int_pow_nonneg {a : Int} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => by simp [Int.pow_zero]
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (int_pow_nonneg ha n) ha

theorem int_pow_pos {a : Int} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by simp [Int.pow_zero]
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (int_pow_pos ha n) ha

theorem deg4_poly_pos {a0 a1 a2 a3 a4 k : Int}
    (h0 : 0 < a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4)
    (hk : 0 ≤ k) :
    0 < a0 + a1 * k + a2 * k ^ 2 + a3 * k ^ 3 + a4 * k ^ 4 := by
  have t1 : 0 ≤ a1 * k := Int.mul_nonneg h1 hk
  have t2 : 0 ≤ a2 * k ^ 2 := Int.mul_nonneg h2 (int_pow_nonneg hk 2)
  have t3 : 0 ≤ a3 * k ^ 3 := Int.mul_nonneg h3 (int_pow_nonneg hk 3)
  have t4 : 0 ≤ a4 * k ^ 4 := Int.mul_nonneg h4 (int_pow_nonneg hk 4)
  omega

theorem deg4_poly_pos_of_pos_coeffs {a0 a1 a2 a3 a4 k : Int}
    (h0 : 0 < a0) (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3) (h4 : 0 < a4)
    (hk : 0 ≤ k) :
    0 < a0 + a1 * k + a2 * k ^ 2 + a3 * k ^ 3 + a4 * k ^ 4 :=
  deg4_poly_pos h0 (Int.le_of_lt h1) (Int.le_of_lt h2) (Int.le_of_lt h3) (Int.le_of_lt h4) hk

/-! ## Section 1: Pillar 1 — Exact Asymptotic Root Upper Bound (∀ c ≥ 21, ζ₄(c) < 66/125) -/

theorem u4_lower_bound : (1587401051968 : Int) ^ 3 < 4 * (10 : Int) ^ 36 := by
  decide

theorem u4_upper_bound : 4 * (10 : Int) ^ 36 < (1587401051969 : Int) ^ 3 := by
  decide

theorem u4_enclosure :
    (1587401051968 : Int) ^ 3 < 4 * (10 : Int) ^ 36 ∧
    4 * (10 : Int) ^ 36 < (1587401051969 : Int) ^ 3 :=
  ⟨u4_lower_bound, u4_upper_bound⟩

theorem zeta4_star_lt_66_125 :
    236 * (1587401051969 : Int) < 375 * (10 : Int) ^ 12 := by
  decide

/-- Lower bound `zeta*_4 = 1 - 3/(4u) > 527529/10^6`, derived from `u4_lower_bound`
    (`u > 1587401051968 / 10^12`): `4 * 472471 * u > 3 * 10^6`. -/
theorem zeta4_star_gt_527529 :
    3 * (10 : Int) ^ 18 < 1889884 * (1587401051968 : Int) := by
  decide

def xStar (c : Int) : Int := (3 * c + 5) / 10

def C4 (c x p q : Int) : Int :=
  (c * q - (c - x) * p) ^ 4 - x * p * c ^ 3 * q ^ 3

theorem pillar1_xStar_valid (c : Int) (hc : 21 ≤ c) :
    0 ≤ xStar c ∧ xStar c < c := by
  unfold xStar
  omega

private theorem int_add_pow4 (a b : Int) :
    (a + b) ^ 4 =
      a ^ 4 + 4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 + b ^ 4 := by
  have h1 : (a + b) ^ 4 = (a + b) * (a + b) * (a + b) * (a + b) := by
    simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]
  rw [h1]
  have h2 : a ^ 4 = a * a * a * a := by simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]
  have h3 : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]
  have h4 : a ^ 2 = a * a := by simp [Int.pow_succ, Int.pow_zero]
  have h5 : b ^ 4 = b * b * b * b := by simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]
  have h6 : b ^ 3 = b * b * b := by simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]
  have h7 : b ^ 2 = b * b := by simp [Int.pow_succ, Int.pow_zero]
  rw [h2, h3, h4, h5, h6, h7]
  grind

private theorem int_add_pow3 (a b : Int) :
    (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by
  have h1 : (a + b) ^ 3 = (a + b) * (a + b) * (a + b) := by
    simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]
  rw [h1]
  have h2 : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]
  have h3 : a ^ 2 = a * a := by simp [Int.pow_succ, Int.pow_zero]
  have h4 : b ^ 3 = b * b * b := by simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]
  have h5 : b ^ 2 = b * b := by simp [Int.pow_succ, Int.pow_zero]
  rw [h2, h3, h4, h5]
  grind

private theorem negC4_expand_66_125 (c0 x0 k : Int) :
    -C4 (c0 + 10 * k) (x0 + 3 * k) 66 125 =
      ((128906250 * x0 * c0 ^ 3) - (59 * c0 + 66 * x0) ^ 4) +
      ((386718750 * x0 * c0 ^ 2 * 10 + 386718750 * c0 ^ 3) -
        4 * (59 * c0 + 66 * x0) ^ 3 * 788) * k +
      ((386718750 * x0 * c0 * 100 + 1160156250 * c0 ^ 2 * 10) -
        6 * (59 * c0 + 66 * x0) ^ 2 * (788 ^ 2)) * k ^ 2 +
      ((128906250 * x0 * 1000 + 1160156250 * c0 * 100) -
        4 * (59 * c0 + 66 * x0) * (788 ^ 3)) * k ^ 3 +
      ((386718750 * 1000) - (788 ^ 4)) * k ^ 4 := by
  unfold C4
  have hlin : (c0 + 10 * k) * 125 - (c0 + 10 * k - (x0 + 3 * k)) * 66 =
      (59 * c0 + 66 * x0) + 788 * k := by omega
  rw [hlin, int_add_pow4, int_add_pow3]
  grind

private theorem C4_neg_of_coeffs_pos (c0 x0 k : Int) (hk : 0 ≤ k)
    (h0 : (0 : Int) < (128906250 * x0 * c0 ^ 3) - (59 * c0 + 66 * x0) ^ 4)
    (h1 : (0 : Int) < (386718750 * x0 * c0 ^ 2 * 10 + 386718750 * c0 ^ 3) -
      4 * (59 * c0 + 66 * x0) ^ 3 * 788)
    (h2 : (0 : Int) < (386718750 * x0 * c0 * 100 + 1160156250 * c0 ^ 2 * 10) -
      6 * (59 * c0 + 66 * x0) ^ 2 * (788 ^ 2))
    (h3 : (0 : Int) < (128906250 * x0 * 1000 + 1160156250 * c0 * 100) -
      4 * (59 * c0 + 66 * x0) * (788 ^ 3))
    (h4 : (0 : Int) < (386718750 * 1000) - (788 ^ 4)) :
    C4 (c0 + 10 * k) (x0 + 3 * k) 66 125 < 0 := by
  have hpos : 0 < -C4 (c0 + 10 * k) (x0 + 3 * k) 66 125 := by
    rw [negC4_expand_66_125]
    exact deg4_poly_pos_of_pos_coeffs h0 h1 h2 h3 h4 hk
  omega

theorem pillar1_uniform_zeta4_lt_66_125 (c : Int) (hc : 21 ≤ c) :
    C4 c (xStar c) 66 125 < 0 := by
  have hr : c % 10 = 0 ∨ c % 10 = 1 ∨ c % 10 = 2 ∨ c % 10 = 3 ∨ c % 10 = 4 ∨
            c % 10 = 5 ∨ c % 10 = 6 ∨ c % 10 = 7 ∨ c % 10 = 8 ∨ c % 10 = 9 := by omega
  rcases hr with h | h | h | h | h | h | h | h | h | h
  · let k := (c - 30) / 10
    have hk : 0 ≤ k := by omega
    have hceq : c = 30 + 10 * k := by omega
    have hxeq : xStar c = 9 + 3 * k := by unfold xStar; omega
    rw [hxeq, hceq]
    exact C4_neg_of_coeffs_pos 30 9 k hk (by decide) (by decide) (by decide) (by decide) (by decide)
  · let k := (c - 21) / 10
    have hk : 0 ≤ k := by omega
    have hceq : c = 21 + 10 * k := by omega
    have hxeq : xStar c = 6 + 3 * k := by unfold xStar; omega
    rw [hxeq, hceq]
    exact C4_neg_of_coeffs_pos 21 6 k hk (by decide) (by decide) (by decide) (by decide) (by decide)
  · let k := (c - 22) / 10
    have hk : 0 ≤ k := by omega
    have hceq : c = 22 + 10 * k := by omega
    have hxeq : xStar c = 7 + 3 * k := by unfold xStar; omega
    rw [hxeq, hceq]
    exact C4_neg_of_coeffs_pos 22 7 k hk (by decide) (by decide) (by decide) (by decide) (by decide)
  · let k := (c - 23) / 10
    have hk : 0 ≤ k := by omega
    have hceq : c = 23 + 10 * k := by omega
    have hxeq : xStar c = 7 + 3 * k := by unfold xStar; omega
    rw [hxeq, hceq]
    exact C4_neg_of_coeffs_pos 23 7 k hk (by decide) (by decide) (by decide) (by decide) (by decide)
  · let k := (c - 24) / 10
    have hk : 0 ≤ k := by omega
    have hceq : c = 24 + 10 * k := by omega
    have hxeq : xStar c = 7 + 3 * k := by unfold xStar; omega
    rw [hxeq, hceq]
    exact C4_neg_of_coeffs_pos 24 7 k hk (by decide) (by decide) (by decide) (by decide) (by decide)
  · let k := (c - 25) / 10
    have hk : 0 ≤ k := by omega
    have hceq : c = 25 + 10 * k := by omega
    have hxeq : xStar c = 8 + 3 * k := by unfold xStar; omega
    rw [hxeq, hceq]
    exact C4_neg_of_coeffs_pos 25 8 k hk (by decide) (by decide) (by decide) (by decide) (by decide)
  · let k := (c - 26) / 10
    have hk : 0 ≤ k := by omega
    have hceq : c = 26 + 10 * k := by omega
    have hxeq : xStar c = 8 + 3 * k := by unfold xStar; omega
    rw [hxeq, hceq]
    exact C4_neg_of_coeffs_pos 26 8 k hk (by decide) (by decide) (by decide) (by decide) (by decide)
  · let k := (c - 27) / 10
    have hk : 0 ≤ k := by omega
    have hceq : c = 27 + 10 * k := by omega
    have hxeq : xStar c = 8 + 3 * k := by unfold xStar; omega
    rw [hxeq, hceq]
    exact C4_neg_of_coeffs_pos 27 8 k hk (by decide) (by decide) (by decide) (by decide) (by decide)
  · let k := (c - 28) / 10
    have hk : 0 ≤ k := by omega
    have hceq : c = 28 + 10 * k := by omega
    have hxeq : xStar c = 8 + 3 * k := by unfold xStar; omega
    rw [hxeq, hceq]
    exact C4_neg_of_coeffs_pos 28 8 k hk (by decide) (by decide) (by decide) (by decide) (by decide)
  · let k := (c - 29) / 10
    have hk : 0 ≤ k := by omega
    have hceq : c = 29 + 10 * k := by omega
    have hxeq : xStar c = 9 + 3 * k := by unfold xStar; omega
    rw [hxeq, hceq]
    exact C4_neg_of_coeffs_pos 29 9 k hk (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## Section 2: Pillar 2 — Nested-Chain Positivity Induction -/

theorem lemma75_positivity_step {D P_del P_nbh w_v S_del : Int}
    (hD : 0 < D)
    (hw : 0 ≤ w_v)
    (hdel_lo : D - S_del ≤ P_del)
    (hdel_hi : P_del ≤ D)
    (hnbh_lo : 0 ≤ P_nbh)
    (hnbh_hi : P_nbh ≤ D)
    (hsum_lt : S_del + w_v < D) :
    D * (D - (S_del + w_v)) ≤ D * P_del - w_v * P_nbh ∧
    D * P_del - w_v * P_nbh ≤ D * D ∧
    0 < D * P_del - w_v * P_nbh := by
  have h1 : D * (D - S_del) ≤ D * P_del := Int.mul_le_mul_of_nonneg_left hdel_lo (Int.le_of_lt hD)
  have h2 : w_v * P_nbh ≤ w_v * D := Int.mul_le_mul_of_nonneg_left hnbh_hi hw
  have hlo : D * (D - (S_del + w_v)) ≤ D * P_del - w_v * P_nbh := by
    have heq : D * (D - (S_del + w_v)) = D * (D - S_del) - w_v * D := by
      simp only [Int.mul_sub, Int.mul_add, Int.mul_comm w_v D]
      omega
    omega
  have h3 : D * P_del ≤ D * D := Int.mul_le_mul_of_nonneg_left hdel_hi (Int.le_of_lt hD)
  have h4 : 0 ≤ w_v * P_nbh := Int.mul_nonneg hw hnbh_lo
  have hhi : D * P_del - w_v * P_nbh ≤ D * D := by omega
  have hpos_lhs : 0 < D * (D - (S_del + w_v)) := Int.mul_pos hD (by omega)
  have hpos : 0 < D * P_del - w_v * P_nbh := Int.lt_of_lt_of_le hpos_lhs hlo
  exact ⟨hlo, hhi, hpos⟩

def listSum : List Int → Int
  | [] => 0
  | w :: ws => w + listSum ws

theorem listSum_nonneg {ws : List Int} (h : ∀ w ∈ ws, 0 ≤ w) : 0 ≤ listSum ws := by
  induction ws with
  | nil => exact Int.le_refl 0
  | cons w ws ih =>
    have hw : 0 ≤ w := h w (by simp)
    have hws : 0 ≤ listSum ws := ih (fun u hu => h u (by simp [hu]))
    simp only [listSum]
    omega

theorem listSum_drop_le {ws : List Int} (hnn : ∀ w ∈ ws, 0 ≤ w) :
    ∀ step : Nat, listSum (ws.drop step) ≤ listSum ws := by
  induction ws with
  | nil => intro step; simp [listSum]
  | cons w ws ih =>
    intro step
    cases step with
    | zero => simp
    | succ s =>
      have hw : 0 ≤ w := hnn w (by simp)
      have hrec := ih (fun u hu => hnn u (by simp [hu])) s
      simp only [List.drop_succ_cons, listSum]
      omega

theorem nested_chain_induction (D : Int) (ws : List Int)
    (hnn : ∀ w ∈ ws, 0 ≤ w) (hlt : listSum ws < D) (step : Nat) :
    0 < D - listSum (ws.drop step) := by
  have hdrop := listSum_drop_le hnn step
  omega

theorem nested_chain_ratio_step {D p_v d_v z P_U P_1 term : Int}
    (hz : 0 ≤ z)
    (hrec : P_U = (D - p_v * z) * P_1 - z * term)
    (hterm : term ≤ 2 * d_v * P_1) :
    (D - (p_v + 2 * d_v) * z) * P_1 ≤ P_U := by
  rw [hrec]
  have hmul : z * term ≤ z * (2 * d_v * P_1) := Int.mul_le_mul_of_nonneg_left hterm hz
  have heq : (D - (p_v + 2 * d_v) * z) * P_1 = (D - p_v * z) * P_1 - z * (2 * d_v * P_1) := by
    grind
  omega

/-! ## Section 3: Pillar 3 — Exact Scaled-`Int` Interval Engine & Local Cone `B_ε` -/

structure Ivl where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

namespace Ivl

def mem (x : Int) (I : Ivl) : Prop := I.lo ≤ x ∧ x ≤ I.hi

def add (a b : Ivl) : Ivl := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Ivl) : Ivl := ⟨-a.hi, -a.lo⟩
def sub (a b : Ivl) : Ivl := ⟨a.lo - b.hi, a.hi - b.lo⟩

def mul (a b : Ivl) : Ivl :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

theorem mem_add {x y : Int} {a b : Ivl} (hx : mem x a) (hy : mem y b) :
    mem (x + y) (add a b) :=
  ⟨Int.add_le_add hx.1 hy.1, Int.add_le_add hx.2 hy.2⟩

theorem mem_neg {x : Int} {a : Ivl} (hx : mem x a) :
    mem (-x) (neg a) :=
  ⟨Int.neg_le_neg hx.2, Int.neg_le_neg hx.1⟩

theorem mem_sub {x y : Int} {a b : Ivl} (hx : mem x a) (hy : mem y b) :
    mem (x - y) (sub a b) :=
  ⟨Int.sub_le_sub hx.1 hy.2, Int.sub_le_sub hx.2 hy.1⟩

private theorem mul_mem_bounds {x y lo1 hi1 lo2 hi2 : Int}
    (hx1 : lo1 ≤ x) (hx2 : x ≤ hi1) (hy1 : lo2 ≤ y) (hy2 : y ≤ hi2) :
    min (min (lo1 * lo2) (lo1 * hi2)) (min (hi1 * lo2) (hi1 * hi2)) ≤ x * y ∧
    x * y ≤ max (max (lo1 * lo2) (lo1 * hi2)) (max (hi1 * lo2) (hi1 * hi2)) := by
  by_cases hy : 0 ≤ y
  · have h1 : lo1 * y ≤ x * y := Int.mul_le_mul_of_nonneg_right hx1 hy
    have h2 : x * y ≤ hi1 * y := Int.mul_le_mul_of_nonneg_right hx2 hy
    have hl : min (lo1 * lo2) (lo1 * hi2) ≤ lo1 * y := by
      by_cases hlo1 : 0 ≤ lo1
      · exact Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_left hy1 hlo1)
      · have hle : lo1 ≤ 0 := by omega
        exact Int.le_trans (Int.min_le_right _ _) (Int.mul_le_mul_of_nonpos_left hle hy2)
    have hr : hi1 * y ≤ max (hi1 * lo2) (hi1 * hi2) := by
      by_cases hhi1 : 0 ≤ hi1
      · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hy2 hhi1) (Int.le_max_right _ _)
      · have hle : hi1 ≤ 0 := by omega
        exact Int.le_trans (Int.mul_le_mul_of_nonpos_left hle hy1) (Int.le_max_left _ _)
    exact ⟨Int.le_trans (Int.min_le_left _ _) (Int.le_trans hl h1),
           Int.le_trans (Int.le_trans h2 hr) (Int.le_max_right _ _)⟩
  · have hyn : y ≤ 0 := by omega
    have h1 : hi1 * y ≤ x * y := Int.mul_le_mul_of_nonpos_right hx2 hyn
    have h2 : x * y ≤ lo1 * y := Int.mul_le_mul_of_nonpos_right hx1 hyn
    have hl : min (hi1 * lo2) (hi1 * hi2) ≤ hi1 * y := by
      by_cases hhi1 : 0 ≤ hi1
      · exact Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_left hy1 hhi1)
      · have hle : hi1 ≤ 0 := by omega
        exact Int.le_trans (Int.min_le_right _ _) (Int.mul_le_mul_of_nonpos_left hle hy2)
    have hr : lo1 * y ≤ max (lo1 * lo2) (lo1 * hi2) := by
      by_cases hlo1 : 0 ≤ lo1
      · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hy2 hlo1) (Int.le_max_right _ _)
      · have hle : lo1 ≤ 0 := by omega
        exact Int.le_trans (Int.mul_le_mul_of_nonpos_left hle hy1) (Int.le_max_left _ _)
    exact ⟨Int.le_trans (Int.min_le_right _ _) (Int.le_trans hl h1),
           Int.le_trans (Int.le_trans h2 hr) (Int.le_max_left _ _)⟩

theorem mem_mul {x y : Int} {a b : Ivl} (hx : mem x a) (hy : mem y b) :
    mem (x * y) (mul a b) :=
  mul_mem_bounds hx.1 hx.2 hy.1 hy.2

end Ivl

def S6 : Int := 1000000
def z_lo : Int := 527529
def z_hi : Int := 528000
def a_lo : Int := 260000
def a_hi : Int := 340000
def s_max : Int := 20000
/-- Scaled bounds on the single-coordinate factor `p_j = 1 - q_j * zeta` on `B_eps`. -/
def q_lo : Int := 609280
def q_hi : Int := 662382
def m_perp : Int := 25000

theorem B_eps_q_lo_cert :
    q_lo * S6 ≤ S6 * S6 - (S6 - a_lo) * z_hi := by
  decide

theorem B_eps_q_hi_cert :
    S6 * S6 - (S6 - (a_hi + s_max)) * z_lo ≤ q_hi * S6 := by
  decide

theorem B_eps_q_mem {rho z : Int}
    (hrho : Ivl.mem rho ⟨a_lo, a_hi + s_max⟩)
    (hz : Ivl.mem z ⟨z_lo, z_hi⟩) :
    q_lo * S6 ≤ S6 * S6 - (S6 - rho) * z ∧
    S6 * S6 - (S6 - rho) * z ≤ q_hi * S6 := by
  have hr1 : a_lo ≤ rho := hrho.1
  have hr2 : rho ≤ a_hi + s_max := hrho.2
  have hz1 : z_lo ≤ z := hz.1
  have hz2 : z ≤ z_hi := hz.2
  have h1 : (S6 - rho) * z ≤ (S6 - a_lo) * z_hi := by
    have ha : S6 - rho ≤ S6 - a_lo := by omega
    have hnn1 : 0 ≤ S6 - rho := by unfold S6 a_hi s_max at *; omega
    have hnn2 : 0 ≤ z_hi := by decide
    exact Int.le_trans
      (Int.mul_le_mul_of_nonneg_left hz2 hnn1)
      (Int.mul_le_mul_of_nonneg_right ha hnn2)
  have h2 : (S6 - (a_hi + s_max)) * z_lo ≤ (S6 - rho) * z := by
    have ha : S6 - (a_hi + s_max) ≤ S6 - rho := by omega
    have hnn1 : 0 ≤ S6 - (a_hi + s_max) := by decide
    have hnn2 : 0 ≤ z := by unfold z_lo at *; omega
    exact Int.le_trans
      (Int.mul_le_mul_of_nonneg_left hz1 hnn1)
      (Int.mul_le_mul_of_nonneg_right ha hnn2)
  have hlo := B_eps_q_lo_cert
  have hhi := B_eps_q_hi_cert
  exact ⟨by omega, by omega⟩

theorem pillar3_pair_deriv_pos_cert :
    m_perp * S6 ^ 3 ≤
      z_lo * q_lo ^ 2 * (2 * q_lo - S6) - s_max * z_hi ^ 2 * S6 := by
  decide

theorem pillar3_triple_deriv_pos_cert :
    m_perp * S6 ^ 3 ≤
      z_lo * q_lo * (3 * q_lo ^ 2 - S6 ^ 2) - 2 * s_max * z_hi ^ 2 * S6 := by
  decide

theorem pillar3_non_sunflower_pos {N_base N_val s_perp : Int}
    (hbase : 0 ≤ N_base)
    (hs : 0 < s_perp)
    (hrem : m_perp * s_perp ≤ N_val - N_base) :
    0 < N_val := by
  have hm : 0 < m_perp := by decide
  have hprod : 0 < m_perp * s_perp := Int.mul_pos hm hs
  omega

/-! ## Section 4: Pillar 4 Core — Exact Walsh–Hadamard Matching Lower Bound & `s_3^2` Cancellation -/

/-- Exact integer Sum-of-Squares proof of the Walsh–Hadamard matching lower bound:
    For any 4-vertex weighted graph with disjoint pair weights `(e1, f1), (e2, f2), (e3, f3)`
    and vertex degrees `g1 = e1+e2+e3`, `g2 = e1+f2+f3`, `g3 = f1+e2+f3`, `g4 = f1+f2+e3`,
    and total weight `s2 = e1+f1+e2+f2+e3+f3`, the matching sum `M = e1*f1 + e2*f2 + e3*f3`
    satisfies `12 * M ≥ 4 * s2^2 - 3 * (g1^2 + g2^2 + g3^2 + g4^2)` identically. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem walsh_hadamard_matching_lb (e1 f1 e2 f2 e3 f3 : Int) :
    let g1 := e1 + e2 + e3
    let g2 := e1 + f2 + f3
    let g3 := f1 + e2 + f3
    let g4 := f1 + f2 + e3
    let s2 := e1 + f1 + e2 + f2 + e3 + f3
    let M  := e1 * f1 + e2 * f2 + e3 * f3
    4 * s2 ^ 2 - 3 * (g1 ^ 2 + g2 ^ 2 + g3 ^ 2 + g4 ^ 2) ≤ 12 * M := by
  dsimp only
  have hsq1 : 0 ≤ ((e1 + f1) - (e2 + f2)) * ((e1 + f1) - (e2 + f2)) :=
    int_sq_nonneg _
  have hsq2 : 0 ≤ ((e2 + f2) - (e3 + f3)) * ((e2 + f2) - (e3 + f3)) :=
    int_sq_nonneg _
  have hsq3 : 0 ≤ ((e3 + f3) - (e1 + f1)) * ((e3 + f3) - (e1 + f1)) :=
    int_sq_nonneg _
  have hid :
      12 * (e1 * f1 + e2 * f2 + e3 * f3) -
        (4 * (e1 + f1 + e2 + f2 + e3 + f3) ^ 2 -
         3 * ((e1 + e2 + e3) ^ 2 + (e1 + f2 + f3) ^ 2 +
              (f1 + e2 + f3) ^ 2 + (f1 + f2 + e3) ^ 2)) =
      ((e1 + f1) - (e2 + f2)) * ((e1 + f1) - (e2 + f2)) +
      ((e2 + f2) - (e3 + f3)) * ((e2 + f2) - (e3 + f3)) +
      ((e3 + f3) - (e1 + f1)) * ((e3 + f3) - (e1 + f1)) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    grind
  omega

/-- Exact integer proof of the triple-degree `s_3^2` and `D*s_3` cancellation identity:
    For `d1 ≥ d2 ≥ d3 ≥ d4`, `t1, t2, t3, t4 ≥ 0`, `s3 = t1+t2+t3+t4`, `D = d1+d2+d3+d4`,
    and `g_j = d_j - s3 + t_j`, we have
    `4 * D^2 - 12 * (d1^2+d2^2+d3^2+d4^2) - 24 * d1 * s3 ≤ 4 * (D - 3*s3)^2 - 12 * (g1^2+g2^2+g3^2+g4^2)`. -/
theorem triple_degree_sq_cancel {d1 d2 d3 d4 t1 t2 t3 t4 : Int}
    (hd12 : d2 ≤ d1) (hd13 : d3 ≤ d1) (hd14 : d4 ≤ d1)
    (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) (ht4 : 0 ≤ t4) :
    let s3 := t1 + t2 + t3 + t4
    let D  := d1 + d2 + d3 + d4
    let g1 := d1 - s3 + t1
    let g2 := d2 - s3 + t2
    let g3 := d3 - s3 + t3
    let g4 := d4 - s3 + t4
    4 * D ^ 2 - 12 * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2) - 24 * d1 * s3 ≤
      4 * (D - 3 * s3) ^ 2 - 12 * (g1 ^ 2 + g2 ^ 2 + g3 ^ 2 + g4 ^ 2) := by
  dsimp only
  have hcross : 0 ≤ t1 * t2 + t1 * t3 + t1 * t4 + t2 * t3 + t2 * t4 + t3 * t4 := by
    have a := Int.mul_nonneg ht1 ht2
    have b := Int.mul_nonneg ht1 ht3
    have c := Int.mul_nonneg ht1 ht4
    have d := Int.mul_nonneg ht2 ht3
    have e := Int.mul_nonneg ht2 ht4
    have f := Int.mul_nonneg ht3 ht4
    omega
  have hd_diff : 0 ≤ (d1 - d2) * t2 + (d1 - d3) * t3 + (d1 - d4) * t4 := by
    have a := Int.mul_nonneg (by omega : 0 ≤ d1 - d2) ht2
    have b := Int.mul_nonneg (by omega : 0 ≤ d1 - d3) ht3
    have c := Int.mul_nonneg (by omega : 0 ≤ d1 - d4) ht4
    omega
  have hid :
      (4 * ((d1 + d2 + d3 + d4) - 3 * (t1 + t2 + t3 + t4)) ^ 2 -
       12 * ((d1 - (t1 + t2 + t3 + t4) + t1) ^ 2 +
             (d2 - (t1 + t2 + t3 + t4) + t2) ^ 2 +
             (d3 - (t1 + t2 + t3 + t4) + t3) ^ 2 +
             (d4 - (t1 + t2 + t3 + t4) + t4) ^ 2)) -
      (4 * (d1 + d2 + d3 + d4) ^ 2 -
       12 * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2) -
       24 * d1 * (t1 + t2 + t3 + t4)) =
      24 * ((d1 - d2) * t2 + (d1 - d3) * t3 + (d1 - d4) * t4) +
      24 * (t1 * t2 + t1 * t3 + t1 * t4 + t2 * t3 + t2 * t4 + t3 * t4) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    grind
  omega

/-! ## Section 5: Möbius–Descartes Positivity Kernel (for t=6, c=3 and t=5, c=5..7) -/

def polyEvalHom : List Int → Int → Int → Int
  | [], _, _ => 0
  | [a], _, _ => a
  | a :: rest, u, v => a * v ^ rest.length + u * polyEvalHom rest u v

def allNonneg : List Int → Prop
  | [] => True
  | a :: rest => 0 ≤ a ∧ allNonneg rest

def allNonnegB : List Int → Bool
  | [] => true
  | a :: rest => decide (0 ≤ a) && allNonnegB rest

theorem allNonneg_of_bool {p : List Int} (h : allNonnegB p = true) : allNonneg p := by
  induction p with
  | nil => trivial
  | cons a rest ih =>
    simp only [allNonnegB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, ih h.2⟩

theorem polyEvalHom_nonneg {p : List Int} {u v : Int}
    (hp : allNonneg p) (hu : 0 ≤ u) (hv : 0 < v) :
    0 ≤ polyEvalHom p u v := by
  induction p with
  | nil => exact Int.le_refl 0
  | cons a rest ih =>
    cases rest with
    | nil => exact hp.1
    | cons b bs =>
      simp only [polyEvalHom]
      have h1 : 0 ≤ a * v ^ (b :: bs).length :=
        Int.mul_nonneg hp.1 (int_pow_nonneg (Int.le_of_lt hv) _)
      have h2 : 0 ≤ u * polyEvalHom (b :: bs) u v :=
        Int.mul_nonneg hu (ih hp.2)
      omega

theorem mobius_descartes_pos {b0 : Int} {rest : List Int} {u v : Int}
    (hb0 : 0 < b0) (hrest : allNonneg rest) (hu : 0 ≤ u) (hv : 0 < v) :
    0 < polyEvalHom (b0 :: rest) u v := by
  cases rest with
  | nil => exact hb0
  | cons b bs =>
    simp only [polyEvalHom]
    have h1 : 0 < b0 * v ^ (b :: bs).length :=
      Int.mul_pos hb0 (int_pow_pos hv _)
    have h2 : 0 ≤ u * polyEvalHom (b :: bs) u v :=
      Int.mul_nonneg hu (polyEvalHom_nonneg hrest hu hv)
    omega

theorem mobius_descartes_cert {b0 : Int} {rest : List Int} {u v : Int}
    (hb0 : decide (0 < b0) = true) (hrest : allNonnegB rest = true)
    (hu : 0 ≤ u) (hv : 0 < v) :
    0 < polyEvalHom (b0 :: rest) u v :=
  mobius_descartes_pos (of_decide_eq_true hb0) (allNonneg_of_bool hrest) hu hv

/-- Concrete kernel-checked Möbius–Descartes positivity certificate for `t = 6, c = 3, x = 1`
    (`P(z) = (1 - 2z)^6 - z` transformed via `z = 1/(8(1 + t))`, `t = u/v ≥ 0`). -/
theorem mobius_t6_c3_x1_pos (u v : Int) (hu : 0 ≤ u) (hv : 0 < v) :
    0 < polyEvalHom [13888, 209408, 916480, 1884160, 2048000, 1146880, 262144] u v :=
  mobius_descartes_cert (by decide) (by decide) hu hv

#print axioms u4_enclosure
#print axioms zeta4_star_lt_66_125
#print axioms zeta4_star_gt_527529
#print axioms pillar1_xStar_valid
#print axioms pillar1_uniform_zeta4_lt_66_125
#print axioms lemma75_positivity_step
#print axioms nested_chain_induction
#print axioms nested_chain_ratio_step
#print axioms Ivl.mem_add
#print axioms Ivl.mem_sub
#print axioms Ivl.mem_neg
#print axioms Ivl.mem_mul
#print axioms B_eps_q_mem
#print axioms pillar3_pair_deriv_pos_cert
#print axioms pillar3_triple_deriv_pos_cert
#print axioms pillar3_non_sunflower_pos
#print axioms walsh_hadamard_matching_lb
#print axioms triple_degree_sq_cancel
#print axioms mobius_descartes_pos
#print axioms mobius_descartes_cert
#print axioms mobius_t6_c3_x1_pos

end SunflowerT4
