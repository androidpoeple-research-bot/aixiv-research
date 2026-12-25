/-!
# Theorem A: Explicit Strong Complete Mapping on `Z_{2k}` (Pure `Init`-only)

Defines the piecewise-linear map on `Z_{2k}`:
  `piA k a x = (a * (x + 1)) % (2 * k)` for `x < k`
  `piA k a k = 0`
  `piA k a x = (a * x) % (2 * k)`       for `k < x < 2 * k`

and proves that for `k ≥ 1`, `a % 2 = 1`, `gcd(a, k) = gcd(a - 1, k) = gcd(a + 1, k) = 1`:
- `piA_maps_nonzero`: maps `{x < 2k | x ≠ k}` into `{y | 0 < y ∧ y < 2k}`
- `piA_inj`: injective on `{x < 2k | x ≠ k}`
- `diffA_parity`, `diffA_nonzero`, `diffA_inj`
- `sumA_parity`, `sumA_nonzero`, `sumA_inj`
- `piA_is_scm`: combined strong complete mapping certificate
- `valid_slope_implies_coprime_6`: necessity `k % 2 = 1 ∧ k % 3 ≠ 0`
- `exists_valid_slope`: sufficiency via `a = k + 2`
-/

namespace AbTerrace

/-- The piecewise-linear strong complete mapping candidate on `Z_{2k}`. -/
def piA (k a x : Nat) : Nat :=
  if x < k then (a * (x + 1)) % (2 * k)
  else if x == k then 0
  else (a * x) % (2 * k)

/-- Consecutive difference `(piA k a x - x) mod (2 * k)` represented in `Nat`. -/
def diffA (k a x : Nat) : Nat :=
  (piA k a x + 2 * k - x) % (2 * k)

/-- Consecutive sum `(piA k a x + x) mod (2 * k)` represented in `Nat`. -/
def sumA (k a x : Nat) : Nat :=
  (piA k a x + x) % (2 * k)

/-! ### Elementary `Nat` Modular Arithmetic Helpers -/

private theorem mul_mod_eq_implies_eq_of_coprime {m n x y : Nat}
    (hcop : Nat.gcd m n = 1) (hx : x < n) (hy : y < n)
    (heq : (m * x) % n = (m * y) % n) : x = y := by
  have hcm : Nat.Coprime n m := by
    change Nat.gcd n m = 1
    rw [Nat.gcd_comm]
    exact hcop
  have dvd_of_le : ∀ {u v : Nat}, u ≤ v → v < n → (m * u) % n = (m * v) % n → u = v := by
    intro u v huv hv huv_eq
    have hdvd_mul : n ∣ m * (v - u) := by
      have hdiv_le : (m * u) / n ≤ (m * v) / n :=
        Nat.div_le_div_right (Nat.mul_le_mul_left m huv)
      refine ⟨(m * v) / n - (m * u) / n, ?_⟩
      have hmu := Nat.div_add_mod (m * u) n
      have hmv := Nat.div_add_mod (m * v) n
      rw [Nat.mul_sub, Nat.mul_sub]
      omega
    have hdvd : n ∣ v - u := hcm.dvd_of_dvd_mul_left hdvd_mul
    have hzero : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  by_cases hxy : x ≤ y
  · exact dvd_of_le hxy hy heq
  · exact (dvd_of_le (by omega) hx heq.symm).symm

private theorem mul_mod_ne_zero_of_coprime {m n x : Nat}
    (hcop : Nat.gcd m n = 1) (hx0 : 0 < x) (hxn : x < n) : (m * x) % n ≠ 0 := by
  intro hzero
  have heq : (m * x) % n = (m * 0) % n := by simp [hzero]
  have := mul_mod_eq_implies_eq_of_coprime hcop hxn (by omega) heq
  omega

private theorem coprime_two_mul_of_odd_coprime {a k : Nat}
    (ha_odd : a % 2 = 1) (hg : Nat.gcd a k = 1) : Nat.gcd a (2 * k) = 1 := by
  have hg2 : Nat.Coprime a 2 := by
    change Nat.gcd a 2 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec 2 a, ha_odd]
    simp
  have hgk : Nat.Coprime a k := hg
  exact Nat.Coprime.mul_right hg2 hgk

private theorem mod_two_of_mod_two_mul (n k : Nat) : (n % (2 * k)) % 2 = n % 2 := by
  exact Nat.mod_mod_of_dvd n ⟨k, rfl⟩

private theorem even_mul_mod_eq_implies_eq {b k x y : Nat}
    (hcop : Nat.gcd b k = 1) (hx : x < k) (hy : y < k)
    (heq : ((2 * b) * x) % (2 * k) = ((2 * b) * y) % (2 * k)) : x = y := by
  have hmul : ∀ z, (2 * b) * z = 2 * (b * z) := fun z => Nat.mul_assoc 2 b z
  rw [hmul x, hmul y, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at heq
  have heq' : (b * x) % k = (b * y) % k := by omega
  exact mul_mod_eq_implies_eq_of_coprime hcop hx hy heq'

private theorem even_mul_mod_ne_zero {b k x : Nat}
    (hcop : Nat.gcd b k = 1) (hx0 : 0 < x) (hxk : x < k) :
    ((2 * b) * x) % (2 * k) ≠ 0 := by
  rw [Nat.mul_assoc 2 b x, Nat.mul_mod_mul_left]
  have hne : (b * x) % k ≠ 0 := mul_mod_ne_zero_of_coprime hcop hx0 hxk
  omega

private theorem gcd_half_of_gcd_two_mul {b k : Nat} (h : Nat.gcd (2 * b) k = 1) :
    Nat.gcd b k = 1 := by
  have hdvd_b : Nat.gcd b k ∣ b := Nat.gcd_dvd_left b k
  have hdvd_2b : Nat.gcd b k ∣ 2 * b := Nat.dvd_trans hdvd_b (Nat.dvd_mul_left b 2)
  have hdvd_k : Nat.gcd b k ∣ k := Nat.gcd_dvd_right b k
  have hdvd_gcd : Nat.gcd b k ∣ Nat.gcd (2 * b) k := Nat.dvd_gcd hdvd_2b hdvd_k
  rw [h] at hdvd_gcd
  exact Nat.eq_one_of_dvd_one hdvd_gcd

private theorem add_mod_cancel_right {u v c n : Nat}
    (hn : 0 < n) (h : (u + c) % n = (v + c) % n) : u % n = v % n := by
  have h1 : ((u + c) % n + (n - c % n)) % n = ((v + c) % n + (n - c % n)) % n := by
    rw [h]
  have hsimp : ∀ w, ((w + c) % n + (n - c % n)) % n = w % n := by
    intro w
    have hcl : c % n < n := Nat.mod_lt c hn
    have hsum : (c + (n - c % n)) % n = 0 := by
      rw [Nat.add_mod]
      by_cases hc0 : c % n = 0
      · rw [hc0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
      · rw [Nat.mod_eq_of_lt (by omega : n - c % n < n)]
        have : c % n + (n - c % n) = n := by omega
        rw [this, Nat.mod_self]
    calc ((w + c) % n + (n - c % n)) % n
        = (w + c + (n - c % n)) % n := Nat.mod_add_mod _ _ _
      _ = (w + (c + (n - c % n))) % n := by rw [Nat.add_assoc]
      _ = (w % n + (c + (n - c % n)) % n) % n := Nat.add_mod _ _ _
      _ = (w % n + 0) % n := by rw [hsum]
      _ = w % n := by rw [Nat.add_zero, Nat.mod_mod]
  rw [hsimp u, hsimp v] at h1
  exact h1

private theorem mul_shift_mod_two_mul (b k z : Nat) (hkz : k < z) :
    (2 * b * z) % (2 * k) = (2 * b * (z - k)) % (2 * k) := by
  have hzs : z = k + (z - k) := by omega
  have hstep : 2 * b * z = 2 * b * (k + (z - k)) := congrArg (fun t => 2 * b * t) hzs
  rw [hstep, Nat.mul_add]
  have hper : (2 * b * k) % (2 * k) = 0 := by
    have : 2 * b * k = (2 * k) * b := by rw [Nat.mul_right_comm]
    rw [this, Nat.mul_mod_right]
  rw [Nat.add_mod, hper, Nat.zero_add, Nat.mod_mod]

private theorem diffA_eq_low {k a x : Nat} (ha_odd : a % 2 = 1) (hx : x < k) :
    diffA k a x = ((a - 1) * x + a) % (2 * k) := by
  unfold diffA piA
  simp only [hx, ↓reduceIte]
  have ha1 : a ≥ 1 := by omega
  have hax : a * x ≥ x := by
    have := Nat.mul_le_mul_right x ha1
    rwa [Nat.one_mul] at this
  have hsub : a * (x + 1) - x = (a - 1) * x + a := by
    have h1 : a * (x + 1) = a * x + a := by rw [Nat.mul_add, Nat.mul_one]
    have h2 : (a - 1) * x = a * x - x := by rw [Nat.sub_mul, Nat.one_mul]
    omega
  rw [← hsub]
  calc ((a * (x + 1)) % (2 * k) + 2 * k - x) % (2 * k)
      = ((a * (x + 1)) % (2 * k) + (2 * k - x)) % (2 * k) := by congr 1; omega
    _ = (a * (x + 1) + (2 * k - x)) % (2 * k) := Nat.mod_add_mod _ _ _
    _ = (a * (x + 1) - x + 2 * k) % (2 * k) := by congr 1; omega
    _ = (a * (x + 1) - x) % (2 * k) := Nat.add_mod_right _ _

private theorem diffA_eq_high {k a x : Nat} (ha_odd : a % 2 = 1) (hkx : k < x) (hx : x < 2 * k) :
    diffA k a x = ((a - 1) * x) % (2 * k) := by
  unfold diffA piA
  have hnotlt : ¬(x < k) := by omega
  have hnotbeq : (x == k) = false := beq_false_of_ne (by omega)
  simp only [hnotlt, hnotbeq, ↓reduceIte, Bool.false_eq_true]
  have ha1 : a ≥ 1 := by omega
  have hax : a * x ≥ x := by
    have := Nat.mul_le_mul_right x ha1
    rwa [Nat.one_mul] at this
  have hsub : a * x - x = (a - 1) * x := by rw [Nat.sub_mul, Nat.one_mul]
  rw [← hsub]
  calc ((a * x) % (2 * k) + 2 * k - x) % (2 * k)
      = ((a * x) % (2 * k) + (2 * k - x)) % (2 * k) := by congr 1; omega
    _ = (a * x + (2 * k - x)) % (2 * k) := Nat.mod_add_mod _ _ _
    _ = (a * x - x + 2 * k) % (2 * k) := by congr 1; omega
    _ = (a * x - x) % (2 * k) := Nat.add_mod_right _ _

private theorem sumA_eq_low {k a x : Nat} (hx : x < k) :
    sumA k a x = ((a + 1) * x + a) % (2 * k) := by
  unfold sumA piA
  simp only [hx, ↓reduceIte]
  rw [Nat.mod_add_mod]
  congr 1
  rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
  omega

private theorem sumA_eq_high {k a x : Nat} (hkx : k < x) :
    sumA k a x = ((a + 1) * x) % (2 * k) := by
  unfold sumA piA
  have hnotlt : ¬(x < k) := by omega
  have hnotbeq : (x == k) = false := beq_false_of_ne (by omega)
  simp only [hnotlt, hnotbeq, ↓reduceIte, Bool.false_eq_true]
  rw [Nat.mod_add_mod]
  congr 1
  rw [Nat.add_mul, Nat.one_mul]

/-! ### Theorem A Main Results -/

/-- `piA k a` maps `{x < 2k | x ≠ k}` into `{y | 0 < y ∧ y < 2k}`. -/
theorem piA_maps_nonzero {k a x : Nat}
    (hk : k ≥ 1) (ha_odd : a % 2 = 1) (hg : Nat.gcd a k = 1)
    (hx : x < 2 * k) (hxne : x ≠ k) :
    0 < piA k a x ∧ piA k a x < 2 * k := by
  have _ := hk
  have hcop : Nat.gcd a (2 * k) = 1 := coprime_two_mul_of_odd_coprime ha_odd hg
  have hlt : piA k a x < 2 * k := by
    unfold piA
    split
    · exact Nat.mod_lt _ (by omega)
    · split
      · omega
      · exact Nat.mod_lt _ (by omega)
  have hne0 : piA k a x ≠ 0 := by
    unfold piA
    by_cases h1 : x < k
    · simp only [h1, ↓reduceIte]
      exact mul_mod_ne_zero_of_coprime hcop (by omega) (by omega)
    · have hnotbeq : (x == k) = false := beq_false_of_ne hxne
      simp only [h1, hnotbeq, ↓reduceIte, Bool.false_eq_true]
      exact mul_mod_ne_zero_of_coprime hcop (by omega) hx
  exact ⟨Nat.pos_of_ne_zero hne0, hlt⟩

/-- `piA k a` is injective on `{x < 2k | x ≠ k}`. -/
theorem piA_inj {k a x y : Nat}
    (hk : k ≥ 1) (ha_odd : a % 2 = 1) (hg : Nat.gcd a k = 1)
    (hx : x < 2 * k) (hxne : x ≠ k) (hy : y < 2 * k) (hyne : y ≠ k)
    (heq : piA k a x = piA k a y) : x = y := by
  have _ := hk
  have hcop : Nat.gcd a (2 * k) = 1 := coprime_two_mul_of_odd_coprime ha_odd hg
  have hval : ∀ z, z < 2 * k → z ≠ k →
      piA k a z = (a * (if z < k then z + 1 else z)) % (2 * k) := by
    intro z _ hzne
    unfold piA
    by_cases h1 : z < k
    · simp [h1]
    · simp [h1, beq_false_of_ne hzne]
  rw [hval x hx hxne, hval y hy hyne] at heq
  have hxb : (if x < k then x + 1 else x) < 2 * k := by split <;> omega
  have hyb : (if y < k then y + 1 else y) < 2 * k := by split <;> omega
  have harg := mul_mod_eq_implies_eq_of_coprime hcop hxb hyb heq
  by_cases h1 : x < k <;> by_cases h2 : y < k <;> simp only [h1, h2, ↓reduceIte] at harg <;> omega

/-- Parity of `diffA k a x`: odd for `x < k`, even for `k < x < 2k`. -/
theorem diffA_parity {k a x : Nat}
    (ha_odd : a % 2 = 1) (hx : x < 2 * k) (hxne : x ≠ k) :
    diffA k a x % 2 = if x < k then 1 else 0 := by
  by_cases h1 : x < k
  · rw [ite_eq_left h1, diffA_eq_low ha_odd h1, mod_two_of_mod_two_mul]
    rw [Nat.add_mod, Nat.mul_mod]
    have h2 : (a - 1) % 2 = 0 := by omega
    rw [h2, ha_odd]
    simp
  · rw [ite_eq_right h1, diffA_eq_high ha_odd (by omega) hx, mod_two_of_mod_two_mul]
    rw [Nat.mul_mod]
    have h2 : (a - 1) % 2 = 0 := by omega
    rw [h2]
    simp

/-- `diffA k a x ≠ 0` for all `x < 2k` with `x ≠ k`. -/
theorem diffA_nonzero {k a x : Nat}
    (hk : k ≥ 1) (ha_odd : a % 2 = 1) (hgm : Nat.gcd (a - 1) k = 1)
    (hx : x < 2 * k) (hxne : x ≠ k) :
    diffA k a x ≠ 0 := by
  have _ := hk
  by_cases h1 : x < k
  · have hpar := diffA_parity ha_odd hx hxne
    rw [ite_eq_left h1] at hpar
    omega
  · rw [diffA_eq_high ha_odd (by omega) hx]
    have htwo : a - 1 = 2 * ((a - 1) / 2) := by omega
    rw [htwo] at hgm ⊢
    have hcb : Nat.gcd ((a - 1) / 2) k = 1 := gcd_half_of_gcd_two_mul hgm
    rw [mul_shift_mod_two_mul ((a - 1) / 2) k x (by omega)]
    exact even_mul_mod_ne_zero hcb (by omega) (by omega)

/-- `diffA k a` is injective on `{x < 2k | x ≠ k}`. -/
theorem diffA_inj {k a x y : Nat}
    (hk : k ≥ 1) (ha_odd : a % 2 = 1) (hgm : Nat.gcd (a - 1) k = 1)
    (hx : x < 2 * k) (hxne : x ≠ k) (hy : y < 2 * k) (hyne : y ≠ k)
    (heq : diffA k a x = diffA k a y) : x = y := by
  have htwo : a - 1 = 2 * ((a - 1) / 2) := by omega
  have hcb : Nat.gcd ((a - 1) / 2) k = 1 := by
    rw [htwo] at hgm; exact gcd_half_of_gcd_two_mul hgm
  have hparx := diffA_parity ha_odd hx hxne
  have hpary := diffA_parity ha_odd hy hyne
  rw [heq] at hparx
  by_cases h1 : x < k <;> by_cases h2 : y < k
  · rw [diffA_eq_low ha_odd h1, diffA_eq_low ha_odd h2] at heq
    have hcancel := add_mod_cancel_right (by omega : 0 < 2 * k) heq
    rw [htwo] at hcancel
    exact even_mul_mod_eq_implies_eq hcb h1 h2 hcancel
  · simp [h1, h2] at hparx hpary; omega
  · simp [h1, h2] at hparx hpary; omega
  · rw [diffA_eq_high ha_odd (by omega) hx, diffA_eq_high ha_odd (by omega) hy] at heq
    rw [htwo, mul_shift_mod_two_mul ((a - 1) / 2) k x (by omega),
        mul_shift_mod_two_mul ((a - 1) / 2) k y (by omega)] at heq
    have hsub_eq := even_mul_mod_eq_implies_eq hcb (by omega) (by omega) heq
    omega

/-- Parity of `sumA k a x`: odd for `x < k`, even for `k < x < 2k`. -/
theorem sumA_parity {k a x : Nat}
    (ha_odd : a % 2 = 1) (_hx : x < 2 * k) (hxne : x ≠ k) :
    sumA k a x % 2 = if x < k then 1 else 0 := by
  by_cases h1 : x < k
  · rw [ite_eq_left h1, sumA_eq_low h1, mod_two_of_mod_two_mul]
    rw [Nat.add_mod, Nat.mul_mod]
    have h2 : (a + 1) % 2 = 0 := by omega
    rw [h2, ha_odd]
    simp
  · rw [ite_eq_right h1, sumA_eq_high (by omega), mod_two_of_mod_two_mul]
    rw [Nat.mul_mod]
    have h2 : (a + 1) % 2 = 0 := by omega
    rw [h2]
    simp

/-- `sumA k a x ≠ 0` for all `x < 2k` with `x ≠ k`. -/
theorem sumA_nonzero {k a x : Nat}
    (hk : k ≥ 1) (ha_odd : a % 2 = 1) (hgp : Nat.gcd (a + 1) k = 1)
    (hx : x < 2 * k) (hxne : x ≠ k) :
    sumA k a x ≠ 0 := by
  have _ := hk
  by_cases h1 : x < k
  · have hpar := sumA_parity ha_odd hx hxne
    rw [ite_eq_left h1] at hpar
    omega
  · rw [sumA_eq_high (by omega)]
    have htwo : a + 1 = 2 * ((a + 1) / 2) := by omega
    rw [htwo] at hgp ⊢
    have hcb : Nat.gcd ((a + 1) / 2) k = 1 := gcd_half_of_gcd_two_mul hgp
    rw [mul_shift_mod_two_mul ((a + 1) / 2) k x (by omega)]
    exact even_mul_mod_ne_zero hcb (by omega) (by omega)

/-- `sumA k a` is injective on `{x < 2k | x ≠ k}`. -/
theorem sumA_inj {k a x y : Nat}
    (hk : k ≥ 1) (ha_odd : a % 2 = 1) (hgp : Nat.gcd (a + 1) k = 1)
    (hx : x < 2 * k) (hxne : x ≠ k) (hy : y < 2 * k) (hyne : y ≠ k)
    (heq : sumA k a x = sumA k a y) : x = y := by
  have htwo : a + 1 = 2 * ((a + 1) / 2) := by omega
  have hcb : Nat.gcd ((a + 1) / 2) k = 1 := by
    rw [htwo] at hgp; exact gcd_half_of_gcd_two_mul hgp
  have hparx := sumA_parity ha_odd hx hxne
  have hpary := sumA_parity ha_odd hy hyne
  rw [heq] at hparx
  by_cases h1 : x < k <;> by_cases h2 : y < k
  · rw [sumA_eq_low h1, sumA_eq_low h2] at heq
    have hcancel := add_mod_cancel_right (by omega : 0 < 2 * k) heq
    rw [htwo] at hcancel
    exact even_mul_mod_eq_implies_eq hcb h1 h2 hcancel
  · simp [h1, h2] at hparx hpary; omega
  · simp [h1, h2] at hparx hpary; omega
  · rw [sumA_eq_high (by omega), sumA_eq_high (by omega)] at heq
    rw [htwo, mul_shift_mod_two_mul ((a + 1) / 2) k x (by omega),
        mul_shift_mod_two_mul ((a + 1) / 2) k y (by omega)] at heq
    have hsub_eq := even_mul_mod_eq_implies_eq hcb (by omega) (by omega) heq
    omega

/-- Combined strong complete mapping theorem for `piA k a` on `{x < 2k | x ≠ k}`. -/
theorem piA_is_scm {k a : Nat}
    (hk : k ≥ 1) (ha_odd : a % 2 = 1)
    (hg : Nat.gcd a k = 1) (hgm : Nat.gcd (a - 1) k = 1) (hgp : Nat.gcd (a + 1) k = 1) :
    (∀ x, x < 2 * k → x ≠ k → 0 < piA k a x ∧ piA k a x < 2 * k) ∧
    (∀ x y, x < 2 * k → x ≠ k → y < 2 * k → y ≠ k → piA k a x = piA k a y → x = y) ∧
    (∀ x, x < 2 * k → x ≠ k → diffA k a x ≠ 0) ∧
    (∀ x y, x < 2 * k → x ≠ k → y < 2 * k → y ≠ k → diffA k a x = diffA k a y → x = y) ∧
    (∀ x, x < 2 * k → x ≠ k → sumA k a x ≠ 0) ∧
    (∀ x y, x < 2 * k → x ≠ k → y < 2 * k → y ≠ k → sumA k a x = sumA k a y → x = y) :=
  ⟨fun _ hx hne => piA_maps_nonzero hk ha_odd hg hx hne,
   fun _ _ hx hxne hy hyne heq => piA_inj hk ha_odd hg hx hxne hy hyne heq,
   fun _ hx hne => diffA_nonzero hk ha_odd hgm hx hne,
   fun _ _ hx hxne hy hyne heq => diffA_inj hk ha_odd hgm hx hxne hy hyne heq,
   fun _ hx hne => sumA_nonzero hk ha_odd hgp hx hne,
   fun _ _ hx hxne hy hyne heq => sumA_inj hk ha_odd hgp hx hxne hy hyne heq⟩

/-- Necessity: any valid slope `a` forces `gcd(k, 6) = 1`, i.e., `k % 2 = 1 ∧ k % 3 ≠ 0`. -/
theorem valid_slope_implies_coprime_6 {k a : Nat}
    (ha_odd : a % 2 = 1)
    (hg : Nat.gcd a k = 1) (hgm : Nat.gcd (a - 1) k = 1) (hgp : Nat.gcd (a + 1) k = 1) :
    k % 2 = 1 ∧ k % 3 ≠ 0 := by
  constructor
  · have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hcases with hk0 | hk1
    · have hk2 : 2 ∣ k := ⟨k / 2, by omega⟩
      have ha2 : 2 ∣ a - 1 := ⟨(a - 1) / 2, by omega⟩
      have hdvd : 2 ∣ Nat.gcd (a - 1) k := Nat.dvd_gcd ha2 hk2
      rw [hgm] at hdvd
      omega
    · exact hk1
  · intro hk3_mod
    have hk3 : 3 ∣ k := ⟨k / 3, by omega⟩
    have hcases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have ha3 : 3 ∣ a := ⟨a / 3, by omega⟩
      have hdvd : 3 ∣ Nat.gcd a k := Nat.dvd_gcd ha3 hk3
      rw [hg] at hdvd; omega
    · have ha3 : 3 ∣ a - 1 := ⟨(a - 1) / 3, by omega⟩
      have hdvd : 3 ∣ Nat.gcd (a - 1) k := Nat.dvd_gcd ha3 hk3
      rw [hgm] at hdvd; omega
    · have ha3 : 3 ∣ a + 1 := ⟨(a + 1) / 3, by omega⟩
      have hdvd : 3 ∣ Nat.gcd (a + 1) k := Nat.dvd_gcd ha3 hk3
      rw [hgp] at hdvd; omega

/-- Sufficiency: whenever `k % 2 = 1 ∧ k % 3 ≠ 0`, `a = k + 2` satisfies all four slope conditions. -/
theorem exists_valid_slope {k : Nat} (hk2 : k % 2 = 1) (hk3 : k % 3 ≠ 0) :
    let a := k + 2
    a % 2 = 1 ∧ Nat.gcd a k = 1 ∧ Nat.gcd (a - 1) k = 1 ∧ Nat.gcd (a + 1) k = 1 := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · -- gcd (k + 2) k = 1 since gcd 2 k = 1
    have hg2 : Nat.gcd 2 k = 1 := by
      rw [Nat.gcd_rec 2 k, hk2]
      simp
    have hdvd : Nat.gcd (k + 2) k ∣ Nat.gcd 2 k := by
      apply Nat.dvd_gcd
      · have h1 : Nat.gcd (k + 2) k ∣ k + 2 := Nat.gcd_dvd_left _ _
        have h2 : Nat.gcd (k + 2) k ∣ k := Nat.gcd_dvd_right _ _
        exact (Nat.dvd_add_right h2).mp h1
      · exact Nat.gcd_dvd_right _ _
    rw [hg2] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd
  · -- gcd (k + 1) k = 1
    change Nat.gcd (k + 1) k = 1
    have hdvd : Nat.gcd (k + 1) k ∣ 1 := by
      have h1 : Nat.gcd (k + 1) k ∣ k + 1 := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (k + 1) k ∣ k := Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_right h2).mp h1
    exact Nat.eq_one_of_dvd_one hdvd
  · -- gcd (k + 3) k = 1 since gcd 3 k = 1
    change Nat.gcd (k + 3) k = 1
    have hg3 : Nat.gcd 3 k = 1 := by
      rw [Nat.gcd_rec 3 k]
      have hcases : k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hcases with h1 | h2
      · rw [h1]; simp
      · rw [h2]; simp
    have hdvd : Nat.gcd (k + 3) k ∣ Nat.gcd 3 k := by
      apply Nat.dvd_gcd
      · have h1 : Nat.gcd (k + 3) k ∣ k + 3 := Nat.gcd_dvd_left _ _
        have h2 : Nat.gcd (k + 3) k ∣ k := Nat.gcd_dvd_right _ _
        exact (Nat.dvd_add_right h2).mp h1
      · exact Nat.gcd_dvd_right _ _
    rw [hg3] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd

end AbTerrace
