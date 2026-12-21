/-
  OddParityLock.lean — Odd-k Mod-8, Mod-3, and Mod-12 Parity Lock Theorems
  and k = 7 all-odd, 3 ∤ D collapse theorems.
  Pure Lean 4 Init-only: zero external dependencies, zero sorry, zero native_decide.
-/

import PolynomialNoGo

namespace MinimallyNonCyclicOddParityLock

/-- Standard primality over `Nat`. -/
def NatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Product of `2 * d + 1` over a list `ds`. -/
def oddProd (ds : List Nat) : Nat :=
  (ds.map (fun d => 2 * d + 1)).prod

/-- Number of elements `d ∈ ds` with `d ≡ 3 (mod 4)`. -/
def countMod4Three (ds : List Nat) : Nat :=
  ds.countP (fun d => d % 4 == 3)

private theorem oddProd_nil : oddProd [] = 1 := rfl
private theorem oddProd_cons (x : Nat) (xs : List Nat) :
    oddProd (x :: xs) = (2 * x + 1) * oddProd xs := rfl

private theorem oddProd_pos : ∀ (l : List Nat), 1 ≤ oddProd l
  | [] => by simp [oddProd_nil]
  | x :: xs => by
    rw [oddProd_cons]
    exact Nat.mul_pos (by omega) (oddProd_pos xs)

private theorem prod_pos_of_pos :
    ∀ (l : List Nat), (∀ d ∈ l, 1 ≤ d) → 1 ≤ l.prod
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.prod_cons]
    exact Nat.mul_pos (h x (List.Mem.head xs))
      (prod_pos_of_pos xs (fun y hy => h y (List.Mem.tail x hy)))

private theorem two_pow_prod_add_one_le_oddProd_aux :
    ∀ (l : List Nat), 2 ^ l.length * l.prod ≤ oddProd l
  | [] => by simp [oddProd_nil]
  | x :: xs => by
    rw [List.length_cons, Nat.pow_succ, List.prod_cons, oddProd_cons]
    have ih := two_pow_prod_add_one_le_oddProd_aux xs
    have hlhs : 2 ^ xs.length * 2 * (x * xs.prod) = (2 * x) * (2 ^ xs.length * xs.prod) := by
      ac_rfl
    rw [hlhs]
    exact Nat.mul_le_mul (by omega) ih

private theorem two_pow_prod_lt_oddProd :
    ∀ (l : List Nat), 1 ≤ l.length → (∀ d ∈ l, 1 ≤ d) →
      2 ^ l.length * l.prod < oddProd l
  | [], hlen, _ => by simp at hlen
  | x :: xs, _, h => by
    rw [List.length_cons, Nat.pow_succ, List.prod_cons, oddProd_cons]
    have ih := two_pow_prod_add_one_le_oddProd_aux xs
    have hlhs : 2 ^ xs.length * 2 * (x * xs.prod) = (2 * x) * (2 ^ xs.length * xs.prod) := by
      ac_rfl
    rw [hlhs]
    have hpos : 0 < oddProd xs := oddProd_pos xs
    calc (2 * x) * (2 ^ xs.length * xs.prod)
        ≤ (2 * x) * oddProd xs := Nat.mul_le_mul_left _ ih
      _ < (2 * x) * oddProd xs + oddProd xs := Nat.lt_add_of_pos_right hpos
      _ = (2 * x + 1) * oddProd xs := by rw [Nat.add_mul, Nat.one_mul]

/-- Strict lower bound `2^(k-1) < m` for `k ≥ 2` and `∀ d ∈ ds, 1 ≤ d`. -/
theorem m_gt_two_pow_k_sub_one_ge2 :
    ∀ (ds : List Nat) (m : Nat),
      2 ≤ ds.length →
      (∀ d ∈ ds, 1 ≤ d) →
      2 * m * ds.prod = oddProd ds - 1 →
      2 ^ (ds.length - 1) < m
  | [], _, hk, _, _ => by simp at hk
  | [_], _, hk, _, _ => by simp at hk
  | x :: y :: xs, m, _, hpos, heq => by
    have hx : 1 ≤ x := hpos x (List.Mem.head _)
    have hy : 1 ≤ y := hpos y (List.Mem.tail x (List.Mem.head _))
    have hxs_pos : 1 ≤ oddProd xs := oddProd_pos xs
    have ih := two_pow_prod_add_one_le_oddProd_aux xs
    have h5 : 4 * x * y + 5 ≤ (2 * x + 1) * (2 * y + 1) := by
      have hexp : (2 * x + 1) * (2 * y + 1) = 4 * x * y + 2 * x + 2 * y + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        simp only [Nat.one_mul, Nat.mul_one]
        have hxy : (2 * x) * (2 * y) = 4 * x * y := by
          calc (2 * x) * (2 * y) = (2 * 2) * (x * y) := by ac_rfl
            _ = 4 * (x * y) := rfl
            _ = 4 * x * y := by ac_rfl
        rw [hxy]
        omega
      omega
    have hgap : 2 ^ (x :: y :: xs).length * (x :: y :: xs).prod + 2 ≤ oddProd (x :: y :: xs) := by
      simp only [List.length_cons, List.prod_cons, oddProd_cons]
      have hpow : 2 ^ (xs.length + 1 + 1) = 4 * 2 ^ xs.length := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, show (2 : Nat) * 2 = 4 from rfl, Nat.mul_comm]
      rw [hpow]
      have hlhs : 4 * 2 ^ xs.length * (x * (y * xs.prod)) =
          (4 * x * y) * (2 ^ xs.length * xs.prod) := by ac_rfl
      rw [hlhs]
      calc (4 * x * y) * (2 ^ xs.length * xs.prod) + 2
          ≤ (4 * x * y) * oddProd xs + 5 * oddProd xs :=
            Nat.add_le_add (Nat.mul_le_mul_left _ ih) (by omega)
        _ = (4 * x * y + 5) * oddProd xs := by rw [Nat.add_mul]
        _ ≤ ((2 * x + 1) * (2 * y + 1)) * oddProd xs := Nat.mul_le_mul_right _ h5
        _ = (2 * x + 1) * ((2 * y + 1) * oddProd xs) := by ac_rfl
    have hpow2 : 2 ^ (x :: y :: xs).length = 2 * 2 ^ ((x :: y :: xs).length - 1) := by
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [Nat.pow_succ, Nat.mul_comm]
    have hDpos : 1 ≤ (x :: y :: xs).prod := prod_pos_of_pos _ hpos
    have hlt_scaled : 2 ^ ((x :: y :: xs).length - 1) * (2 * (x :: y :: xs).prod) <
        m * (2 * (x :: y :: xs).prod) := by
      have hl : 2 ^ ((x :: y :: xs).length - 1) * (2 * (x :: y :: xs).prod) =
          2 ^ (x :: y :: xs).length * (x :: y :: xs).prod := by
        rw [hpow2]; ac_rfl
      have hr : m * (2 * (x :: y :: xs).prod) = 2 * m * (x :: y :: xs).prod := by ac_rfl
      rw [hl, hr]
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt_scaled

/-! ### Part 1: Mod-8 Parity Locks for All Odd `k` -/

private theorem mem_not_even_of_coprime {e y : Nat} (he : e % 2 = 0) (hg : Nat.gcd e y = 1) :
    y % 2 = 1 := by
  cases hmod : y % 2 with
  | zero =>
    have h2e : 2 ∣ e := Nat.dvd_of_mod_eq_zero he
    have h2y : 2 ∣ y := Nat.dvd_of_mod_eq_zero hmod
    have h2g : 2 ∣ Nat.gcd e y := Nat.dvd_gcd h2e h2y
    rw [hg] at h2g
    omega
  | succ _ =>
    have hlt : y % 2 < 2 := Nat.mod_lt y (by omega)
    omega

private theorem countMod4Three_cons (x : Nat) (xs : List Nat) :
    countMod4Three (x :: xs) =
      (if x % 4 == 3 then 1 else 0) + countMod4Three xs := by
  simp only [countMod4Three, List.countP_cons]
  cases x % 4 == 3 <;> simp [Nat.add_comm]

/-- Joint mod-8 / mod-4 invariant when every element in `l` is odd. -/
private theorem all_odd_mod8_mod4 :
    ∀ (l : List Nat), (∀ d ∈ l, d % 2 = 1) →
      oddProd l % 8 =
        (if l.length % 2 = 0 then
          (if countMod4Three l % 2 = 0 then 1 else 5)
        else
          (if countMod4Three l % 2 = 0 then 3 else 7)) ∧
      l.prod % 4 = (if countMod4Three l % 2 = 0 then 1 else 3)
  | [], _ => by simp [oddProd_nil, countMod4Three]
  | x :: xs, hall => by
    have hx : x % 2 = 1 := hall x (List.Mem.head xs)
    have ⟨ihP, ihD⟩ := all_odd_mod8_mod4 xs (fun y hy => hall y (List.Mem.tail x hy))
    rw [oddProd_cons, List.prod_cons, List.length_cons, countMod4Three_cons]
    have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
    rcases hx4 with hx1 | hx3
    · have hbeq : (x % 4 == 3) = false := by simp [hx1]
      have hx8 : (2 * x + 1) % 8 = 3 := by omega
      constructor
      · rw [Nat.mul_mod, hx8, ihP]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        by_cases hl : xs.length % 2 = 0 <;> by_cases hc : countMod4Three xs % 2 = 0
        · have hl1 : (xs.length + 1) % 2 ≠ 0 := by omega
          simp [hl, hl1, hc]
        · have hl1 : (xs.length + 1) % 2 ≠ 0 := by omega
          simp [hl, hl1, hc]
        · have hl1 : (xs.length + 1) % 2 = 0 := by omega
          simp [hl, hl1, hc]
        · have hl1 : (xs.length + 1) % 2 = 0 := by omega
          simp [hl, hl1, hc]
      · rw [Nat.mul_mod, hx1, ihD]
        by_cases hc : countMod4Three xs % 2 = 0 <;> simp [hc]
    · have hbeq : (x % 4 == 3) = true := by simp [hx3]
      have hx8 : (2 * x + 1) % 8 = 7 := by omega
      constructor
      · rw [Nat.mul_mod, hx8, ihP, hbeq]
        simp only [↓reduceIte]
        by_cases hl : xs.length % 2 = 0 <;> by_cases hc : countMod4Three xs % 2 = 0
        · have hl1 : (xs.length + 1) % 2 ≠ 0 := by omega
          have hc1 : (1 + countMod4Three xs) % 2 ≠ 0 := by omega
          simp [hl, hl1, hc, hc1]
        · have hl1 : (xs.length + 1) % 2 ≠ 0 := by omega
          have hc1 : (1 + countMod4Three xs) % 2 = 0 := by omega
          simp [hl, hl1, hc, hc1]
        · have hl1 : (xs.length + 1) % 2 = 0 := by omega
          have hc1 : (1 + countMod4Three xs) % 2 ≠ 0 := by omega
          simp [hl, hl1, hc, hc1]
        · have hl1 : (xs.length + 1) % 2 = 0 := by omega
          have hc1 : (1 + countMod4Three xs) % 2 = 0 := by omega
          simp [hl, hl1, hc, hc1]
      · rw [Nat.mul_mod, hx3, ihD]
        by_cases hc : countMod4Three xs % 2 = 0
        · have hc1 : (1 + countMod4Three xs) % 2 ≠ 0 := by omega
          simp [hc, hc1]
        · have hc1 : (1 + countMod4Three xs) % 2 = 0 := by omega
          simp [hc, hc1]

/-- **Case A (All-`d_i`-Odd Mod-4 Multiplier Lock)**:
    For any odd `k` with every `d ∈ ds` odd, if `2 * m * ds.prod = oddProd ds - 1`,
    then `m ≡ 1 (mod 4)`. -/
theorem odd_k_all_odd_m_mod4_one
    (ds : List Nat) (m : Nat)
    (hodd : ds.length % 2 = 1)
    (hall : ∀ d ∈ ds, d % 2 = 1)
    (heq : 2 * m * ds.prod = oddProd ds - 1) :
    m % 4 = 1 := by
  have ⟨hP, hD⟩ := all_odd_mod8_mod4 ds hall
  have hPpos : 1 ≤ oddProd ds := oddProd_pos ds
  have hlen : ds.length % 2 ≠ 0 := by omega
  simp only [hlen, ↓reduceIte] at hP
  have hmul : (2 * m * ds.prod) % 8 = (oddProd ds - 1) % 8 := congrArg (· % 8) heq
  rw [Nat.mul_mod (2 * m) ds.prod 8, Nat.mul_mod 2 m 8] at hmul
  have hm8 : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
             m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
  by_cases hc : countMod4Three ds % 2 = 0
  · simp only [hc, ↓reduceIte] at hP hD
    have hD8 : ds.prod % 8 = 1 ∨ ds.prod % 8 = 5 := by omega
    have hrhs : (oddProd ds - 1) % 8 = 2 := by omega
    rw [hrhs] at hmul
    rcases hD8 with hD' | hD' <;> rw [hD'] at hmul <;>
      rcases hm8 with h | h | h | h | h | h | h | h <;> rw [h] at hmul <;> omega
  · simp only [hc, ↓reduceIte] at hP hD
    have hD8 : ds.prod % 8 = 3 ∨ ds.prod % 8 = 7 := by omega
    have hrhs : (oddProd ds - 1) % 8 = 6 := by omega
    rw [hrhs] at hmul
    rcases hD8 with hD' | hD' <;> rw [hD'] at hmul <;>
      rcases hm8 with h | h | h | h | h | h | h | h <;> rw [h] at hmul <;> omega

/-- Helper for one even element `e` with all other elements odd. -/
private theorem one_even_mod8_mod4 :
    ∀ (l : List Nat), l.Pairwise (fun a b => Nat.gcd a b = 1) →
      ∀ e ∈ l, e % 2 = 0 →
        oddProd l % 8 =
          ((2 * e + 1) % 8 *
            (if (l.length - 1) % 2 = 0 then
              (if countMod4Three l % 2 = 0 then 1 else 5)
            else
              (if countMod4Three l % 2 = 0 then 3 else 7))) % 8 ∧
        ∃ restProd, restProd % 2 = 1 ∧ l.prod = e * restProd
  | [], _, _, hmem, _ => by cases hmem
  | x :: xs, hpw, e, hmem, he => by
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hx_cop, hxs_pw⟩
    cases hmem with
    | head =>
      have hxs_odd : ∀ y ∈ xs, y % 2 = 1 :=
        fun y hy => mem_not_even_of_coprime he (hx_cop y hy)
      have ⟨hPxs, hDxs⟩ := all_odd_mod8_mod4 xs hxs_odd
      have hbeq : (x % 4 == 3) = false := by
        have : x % 4 ≠ 3 := by omega
        simp [this]
      constructor
      · rw [oddProd_cons, List.length_cons, Nat.add_sub_cancel, countMod4Three_cons, hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [Nat.mul_mod, hPxs]
      · refine ⟨xs.prod, ?_, rfl⟩
        by_cases hc : countMod4Three xs % 2 = 0 <;> simp only [hc, ↓reduceIte] at hDxs <;> omega
    | tail _ hmem_xs =>
      have hx_odd : x % 2 = 1 := by
        have hcop := hx_cop e hmem_xs
        have hcop' : Nat.gcd e x = 1 := by rw [Nat.gcd_comm]; exact hcop
        exact mem_not_even_of_coprime he hcop'
      have ⟨ihP, restProd, hrest_odd, hrest_eq⟩ := one_even_mod8_mod4 xs hxs_pw e hmem_xs he
      have hxs_len : 1 ≤ xs.length := by
        cases xs with
        | nil => cases hmem_xs
        | cons _ _ => simp
      have hlen_eq : (x :: xs).length - 1 = (xs.length - 1) + 1 := by simp; omega
      constructor
      · rw [oddProd_cons, hlen_eq, countMod4Three_cons, Nat.mul_mod, ihP]
        have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
        rcases hx4 with hx1 | hx3
        · have hbeq : (x % 4 == 3) = false := by simp [hx1]
          have hx8 : (2 * x + 1) % 8 = 3 := by omega
          have he8 : (2 * e + 1) % 8 = 1 ∨ (2 * e + 1) % 8 = 5 := by omega
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hx8]
          rcases he8 with he' | he' <;> rw [he'] <;>
            by_cases hl : (xs.length - 1) % 2 = 0 <;> by_cases hc : countMod4Three xs % 2 = 0
          · have hl1 : ((xs.length - 1) + 1) % 2 ≠ 0 := by omega
            simp [hl, hl1, hc]
          · have hl1 : ((xs.length - 1) + 1) % 2 ≠ 0 := by omega
            simp [hl, hl1, hc]
          · have hl1 : ((xs.length - 1) + 1) % 2 = 0 := by omega
            simp [hl, hl1, hc]
          · have hl1 : ((xs.length - 1) + 1) % 2 = 0 := by omega
            simp [hl, hl1, hc]
          · have hl1 : ((xs.length - 1) + 1) % 2 ≠ 0 := by omega
            simp [hl, hl1, hc]
          · have hl1 : ((xs.length - 1) + 1) % 2 ≠ 0 := by omega
            simp [hl, hl1, hc]
          · have hl1 : ((xs.length - 1) + 1) % 2 = 0 := by omega
            simp [hl, hl1, hc]
          · have hl1 : ((xs.length - 1) + 1) % 2 = 0 := by omega
            simp [hl, hl1, hc]
        · have hbeq : (x % 4 == 3) = true := by simp [hx3]
          have hx8 : (2 * x + 1) % 8 = 7 := by omega
          have he8 : (2 * e + 1) % 8 = 1 ∨ (2 * e + 1) % 8 = 5 := by omega
          simp only [hbeq, ↓reduceIte, hx8]
          rcases he8 with he' | he' <;> rw [he'] <;>
            by_cases hl : (xs.length - 1) % 2 = 0 <;> by_cases hc : countMod4Three xs % 2 = 0
          · have hl1 : ((xs.length - 1) + 1) % 2 ≠ 0 := by omega
            have hc1 : (1 + countMod4Three xs) % 2 ≠ 0 := by omega
            simp [hl, hl1, hc, hc1]
          · have hl1 : ((xs.length - 1) + 1) % 2 ≠ 0 := by omega
            have hc1 : (1 + countMod4Three xs) % 2 = 0 := by omega
            simp [hl, hl1, hc, hc1]
          · have hl1 : ((xs.length - 1) + 1) % 2 = 0 := by omega
            have hc1 : (1 + countMod4Three xs) % 2 ≠ 0 := by omega
            simp [hl, hl1, hc, hc1]
          · have hl1 : ((xs.length - 1) + 1) % 2 = 0 := by omega
            have hc1 : (1 + countMod4Three xs) % 2 = 0 := by omega
            simp [hl, hl1, hc, hc1]
          · have hl1 : ((xs.length - 1) + 1) % 2 ≠ 0 := by omega
            have hc1 : (1 + countMod4Three xs) % 2 ≠ 0 := by omega
            simp [hl, hl1, hc, hc1]
          · have hl1 : ((xs.length - 1) + 1) % 2 ≠ 0 := by omega
            have hc1 : (1 + countMod4Three xs) % 2 = 0 := by omega
            simp [hl, hl1, hc, hc1]
          · have hl1 : ((xs.length - 1) + 1) % 2 = 0 := by omega
            have hc1 : (1 + countMod4Three xs) % 2 ≠ 0 := by omega
            simp [hl, hl1, hc, hc1]
          · have hl1 : ((xs.length - 1) + 1) % 2 = 0 := by omega
            have hc1 : (1 + countMod4Three xs) % 2 = 0 := by omega
            simp [hl, hl1, hc, hc1]
      · refine ⟨x * restProd, ?_, ?_⟩
        · rw [Nat.mul_mod, hx_odd, hrest_odd]
        · rw [List.prod_cons, hrest_eq]; ac_rfl

/-- **Case B1 (One `d_e ≡ 2 (mod 4)` Parity Lock)**:
    For odd `k` with pairwise-coprime `ds`, if `e ∈ ds` satisfies `e % 4 = 2`
    and `2 * m * ds.prod = oddProd ds - 1`, then
    `m % 2 = (countMod4Three ds + 1) % 2`. -/
theorem odd_k_one_mod4_two_m_parity
    (ds : List Nat) (m e : Nat)
    (hodd : ds.length % 2 = 1)
    (hpw : ds.Pairwise (fun a b => Nat.gcd a b = 1))
    (he_mem : e ∈ ds)
    (he2 : e % 4 = 2)
    (heq : 2 * m * ds.prod = oddProd ds - 1) :
    m % 2 = (countMod4Three ds + 1) % 2 := by
  have he_even : e % 2 = 0 := by omega
  have ⟨hP, restProd, hrest_odd, hprod_eq⟩ := one_even_mod8_mod4 ds hpw e he_mem he_even
  have hlen_even : (ds.length - 1) % 2 = 0 := by omega
  have he8 : (2 * e + 1) % 8 = 5 := by omega
  simp only [hlen_even, ↓reduceIte, he8] at hP
  have hPpos : 1 ≤ oddProd ds := oddProd_pos ds
  have hmul : (2 * m * ds.prod) % 8 = (oddProd ds - 1) % 8 := congrArg (· % 8) heq
  rw [hprod_eq] at hmul
  have hlhs_mod8 : (2 * m * (e * restProd)) % 8 = (4 * (m % 2)) % 8 := by
    rw [show 2 * m * (e * restProd) = (2 * e) * (m * restProd) by ac_rfl]
    rw [Nat.mul_mod, show (2 * e) % 8 = 4 by omega, Nat.mul_mod m restProd 8]
    have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
    have hr8 : restProd % 8 = 1 ∨ restProd % 8 = 3 ∨ restProd % 8 = 5 ∨ restProd % 8 = 7 := by omega
    have hm8 : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
               m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
    rcases hr8 with hr | hr | hr | hr <;>
      rcases hm8 with hm | hm | hm | hm | hm | hm | hm | hm <;>
        simp [hr, hm] <;> omega
  rw [hlhs_mod8] at hmul
  by_cases hc : countMod4Three ds % 2 = 0
  · simp only [hc, ↓reduceIte] at hP
    have hrhs : (oddProd ds - 1) % 8 = 4 := by omega
    rw [hrhs] at hmul
    omega
  · simp only [hc, ↓reduceIte] at hP
    have hrhs : (oddProd ds - 1) % 8 = 0 := by omega
    rw [hrhs] at hmul
    omega

/-- **Case B2 (One `d_e ≡ 0 (mod 4)` Obstruction)**:
    For odd `k` with pairwise-coprime `ds`, if `e ∈ ds` satisfies `e % 4 = 0`
    and `2 * m * ds.prod = oddProd ds - 1`, then `countMod4Three ds` must be even. -/
theorem odd_k_one_mod4_zero_count_even
    (ds : List Nat) (m e : Nat)
    (hodd : ds.length % 2 = 1)
    (hpw : ds.Pairwise (fun a b => Nat.gcd a b = 1))
    (he_mem : e ∈ ds)
    (he0 : e % 4 = 0)
    (heq : 2 * m * ds.prod = oddProd ds - 1) :
    countMod4Three ds % 2 = 0 := by
  have he_even : e % 2 = 0 := by omega
  have ⟨hP, restProd, _, hprod_eq⟩ := one_even_mod8_mod4 ds hpw e he_mem he_even
  have hlen_even : (ds.length - 1) % 2 = 0 := by omega
  have he8 : (2 * e + 1) % 8 = 1 := by omega
  simp only [hlen_even, ↓reduceIte, he8, Nat.one_mul] at hP
  have hPpos : 1 ≤ oddProd ds := oddProd_pos ds
  have hmul : (2 * m * ds.prod) % 8 = (oddProd ds - 1) % 8 := congrArg (· % 8) heq
  rw [hprod_eq] at hmul
  have hlhs_zero : (2 * m * (e * restProd)) % 8 = 0 := by
    rcases Nat.dvd_of_mod_eq_zero he0 with ⟨q, hq⟩
    have : 2 * m * (e * restProd) = 8 * (m * q * restProd) := by rw [hq]; ac_rfl
    rw [this, Nat.mul_mod_right]
  rw [hlhs_zero] at hmul
  by_cases hc : countMod4Three ds % 2 = 0
  · exact hc
  · simp only [hc, ↓reduceIte] at hP
    omega

/-! ### Part 2: 3-Adic & Combined Mod-12 Locks for Odd `k` -/

private theorem pow2_mod3 : ∀ (n : Nat), (2 ^ n) % 3 = if n % 2 = 0 then 1 else 2
  | 0 => rfl
  | n + 1 => by
    have ih := pow2_mod3 n
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1]

private theorem all_mod2_mod3 :
    ∀ (l : List Nat), (∀ d ∈ l, d % 3 = 2) →
      oddProd l % 3 = (2 ^ l.length) % 3 ∧ l.prod % 3 = (2 ^ l.length) % 3
  | [], _ => by simp [oddProd_nil]
  | x :: xs, hall => by
    have hx : x % 3 = 2 := hall x (List.Mem.head xs)
    have ⟨ihP, ihD⟩ := all_mod2_mod3 xs (fun y hy => hall y (List.Mem.tail x hy))
    rw [oddProd_cons, List.prod_cons, List.length_cons, Nat.pow_succ]
    have hx3 : (2 * x + 1) % 3 = 2 := by omega
    constructor
    · rw [Nat.mul_mod, hx3, ihP, Nat.mul_mod (2 ^ xs.length) 2 3, Nat.mul_comm 2 _]
    · rw [Nat.mul_mod, hx, ihD, Nat.mul_mod (2 ^ xs.length) 2 3, Nat.mul_comm 2 _]

/-- **3-Adic Lock (all `d_i ≡ 2 mod 3`)**:
    For odd `k` with every `d ∈ ds` satisfying `d % 3 = 2`, `m % 3 = 1`. -/
theorem odd_k_mod3_lock_all_mod2
    (ds : List Nat) (m : Nat)
    (hodd : ds.length % 2 = 1)
    (hmod3 : ∀ d ∈ ds, d % 3 = 2)
    (heq : 2 * m * ds.prod = oddProd ds - 1) :
    m % 3 = 1 := by
  have ⟨hP, hD⟩ := all_mod2_mod3 ds hmod3
  rw [pow2_mod3] at hP hD
  have hlen : ds.length % 2 ≠ 0 := by omega
  simp only [hlen, ↓reduceIte] at hP hD
  have hPpos : 1 ≤ oddProd ds := oddProd_pos ds
  have hmul : (2 * m * ds.prod) % 3 = (oddProd ds - 1) % 3 := congrArg (· % 3) heq
  rw [Nat.mul_mod (2 * m) ds.prod 3, Nat.mul_mod 2 m 3, hD] at hmul
  omega

/-- **3-Adic Lock (`ds = 1 :: rest`, tail all `≡ 2 mod 3`)**:
    For odd `k` with `ds = 1 :: rest` and every `d ∈ rest` satisfying `d % 3 = 2`,
    `m % 3 = 1`. -/
theorem odd_k_mod3_lock_d1_eq_1
    (rest : List Nat) (m : Nat)
    (hodd : (1 :: rest).length % 2 = 1)
    (hmod3 : ∀ d ∈ rest, d % 3 = 2)
    (heq : 2 * m * (1 :: rest).prod = oddProd (1 :: rest) - 1) :
    m % 3 = 1 := by
  have ⟨_, hD⟩ := all_mod2_mod3 rest hmod3
  rw [pow2_mod3] at hD
  have hrest_even : rest.length % 2 = 0 := by simp at hodd; omega
  simp only [hrest_even, ↓reduceIte] at hD
  have hP3 : oddProd (1 :: rest) % 3 = 0 := by
    rw [oddProd_cons]
    simp
  have hPpos : 1 ≤ oddProd (1 :: rest) := oddProd_pos _
  have hmul : (2 * m * (1 :: rest).prod) % 3 = (oddProd (1 :: rest) - 1) % 3 :=
    congrArg (· % 3) heq
  simp only [List.prod_cons, Nat.one_mul] at hmul
  rw [Nat.mul_mod (2 * m) rest.prod 3, Nat.mul_mod 2 m 3, hD] at hmul
  omega

/-- **Combined Mod-12 Lock (all `d_i ≡ 5 mod 6`)**:
    For odd `k`, if every `d ∈ ds` is odd and `≡ 2 (mod 3)`, then `m ≡ 1 (mod 12)`. -/
theorem odd_k_mod12_lock_all_mod2
    (ds : List Nat) (m : Nat)
    (hodd : ds.length % 2 = 1)
    (hall_odd : ∀ d ∈ ds, d % 2 = 1)
    (hmod3 : ∀ d ∈ ds, d % 3 = 2)
    (heq : 2 * m * ds.prod = oddProd ds - 1) :
    m % 12 = 1 := by
  have h4 := odd_k_all_odd_m_mod4_one ds m hodd hall_odd heq
  have h3 := odd_k_mod3_lock_all_mod2 ds m hodd hmod3 heq
  omega

/-- **Combined Mod-12 Lock (`ds = 1 :: rest`, tail all `≡ 5 mod 6`)**:
    For odd `k`, if `ds = 1 :: rest` with every `d ∈ rest` odd and `≡ 2 (mod 3)`,
    then `m ≡ 1 (mod 12)`. -/
theorem odd_k_mod12_lock_d1_eq_1
    (rest : List Nat) (m : Nat)
    (hodd : (1 :: rest).length % 2 = 1)
    (hall_odd : ∀ d ∈ rest, d % 2 = 1)
    (hmod3 : ∀ d ∈ rest, d % 3 = 2)
    (heq : 2 * m * (1 :: rest).prod = oddProd (1 :: rest) - 1) :
    m % 12 = 1 := by
  have hall' : ∀ d ∈ (1 :: rest), d % 2 = 1 := by
    intro d hd
    cases hd with
    | head => rfl
    | tail _ ht => exact hall_odd d ht
  have h4 := odd_k_all_odd_m_mod4_one (1 :: rest) m hodd hall' heq
  have h3 := odd_k_mod3_lock_d1_eq_1 rest m hodd hmod3 heq
  omega

/-- For `k = 7`, `m % 12 = 1` and `m > 64` imply `m ≥ 73`. -/
theorem k7_m_ge_73_of_mod12
    (ds : List Nat) (m : Nat)
    (hlen : ds.length = 7)
    (hpos : ∀ d ∈ ds, 1 ≤ d)
    (hm12 : m % 12 = 1)
    (heq : 2 * m * ds.prod = oddProd ds - 1) :
    73 ≤ m := by
  have hgt := m_gt_two_pow_k_sub_one_ge2 ds m (by omega) hpos heq
  rw [hlen] at hgt
  have : 64 < m := hgt
  omega

/-! ### Part 3: `k = 7` All-Odd, `3 ∤ D` Collapse Theorems -/

private theorem odd_ratio_le {a b : Nat} (hle : a ≤ b) :
    (2 * b + 1) * a ≤ (2 * a + 1) * b := by
  have h1 : (2 * b + 1) * a = 2 * a * b + a := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  have h2 : (2 * a + 1) * b = 2 * a * b + b := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- 7-factor upper bound lemma from componentwise lower bounds `a_i ≤ d_i`. -/
private theorem k7_m_lt_of_bounds
    {d1 d2 d3 d4 d5 d6 d7 a1 a2 a3 a4 a5 a6 a7 m M : Nat}
    (h1 : a1 ≤ d1) (h2 : a2 ≤ d2) (h3 : a3 ≤ d3) (h4 : a4 ≤ d4)
    (h5 : a5 ≤ d5) (h6 : a6 ≤ d6) (h7 : a7 ≤ d7)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (ha5 : 1 ≤ a5) (ha6 : 1 ≤ a6) (ha7 : 1 ≤ a7)
    (heq : 2 * m * (d1 * d2 * d3 * d4 * d5 * d6 * d7) =
           (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) *
           (2 * d5 + 1) * (2 * d6 + 1) * (2 * d7 + 1) - 1)
    (hbound : (2 * a1 + 1) * (2 * a2 + 1) * (2 * a3 + 1) * (2 * a4 + 1) *
              (2 * a5 + 1) * (2 * a6 + 1) * (2 * a7 + 1) ≤
              2 * M * (a1 * a2 * a3 * a4 * a5 * a6 * a7)) :
    m < M := by
  have hd_pos : 0 < d1 * d2 * d3 * d4 * d5 * d6 * d7 := by
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;> omega
  have ha_pos : 0 < a1 * a2 * a3 * a4 * a5 * a6 * a7 := by
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;> omega
  have hP_pos : 0 < (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) *
      (2 * d5 + 1) * (2 * d6 + 1) * (2 * d7 + 1) := by
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;> omega
  have hlt1 : 2 * m * (d1 * d2 * d3 * d4 * d5 * d6 * d7) <
      (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) *
      (2 * d5 + 1) * (2 * d6 + 1) * (2 * d7 + 1) := by omega
  have hr1 := odd_ratio_le h1
  have hr2 := odd_ratio_le h2
  have hr3 := odd_ratio_le h3
  have hr4 := odd_ratio_le h4
  have hr5 := odd_ratio_le h5
  have hr6 := odd_ratio_le h6
  have hr7 := odd_ratio_le h7
  have hprod_le :
      ((2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) *
       (2 * d5 + 1) * (2 * d6 + 1) * (2 * d7 + 1)) *
      (a1 * a2 * a3 * a4 * a5 * a6 * a7) ≤
      ((2 * a1 + 1) * (2 * a2 + 1) * (2 * a3 + 1) * (2 * a4 + 1) *
       (2 * a5 + 1) * (2 * a6 + 1) * (2 * a7 + 1)) *
      (d1 * d2 * d3 * d4 * d5 * d6 * d7) := by
    have hstep := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul hr1 hr2) hr3) hr4) hr5) hr6) hr7
    calc ((2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) *
          (2 * d5 + 1) * (2 * d6 + 1) * (2 * d7 + 1)) *
         (a1 * a2 * a3 * a4 * a5 * a6 * a7)
        = ((((((2 * d1 + 1) * a1) * ((2 * d2 + 1) * a2)) * ((2 * d3 + 1) * a3)) *
            ((2 * d4 + 1) * a4)) * ((2 * d5 + 1) * a5)) * ((2 * d6 + 1) * a6) *
            ((2 * d7 + 1) * a7) := by ac_rfl
      _ ≤ ((((((2 * a1 + 1) * d1) * ((2 * a2 + 1) * d2)) * ((2 * a3 + 1) * d3)) *
            ((2 * a4 + 1) * d4)) * ((2 * a5 + 1) * d5)) * ((2 * a6 + 1) * d6) *
            ((2 * a7 + 1) * d7) := hstep
      _ = ((2 * a1 + 1) * (2 * a2 + 1) * (2 * a3 + 1) * (2 * a4 + 1) *
           (2 * a5 + 1) * (2 * a6 + 1) * (2 * a7 + 1)) *
          (d1 * d2 * d3 * d4 * d5 * d6 * d7) := by ac_rfl
  let D := d1 * d2 * d3 * d4 * d5 * d6 * d7
  let A := a1 * a2 * a3 * a4 * a5 * a6 * a7
  let K := 2 * D * A
  have hK_pos : 0 < K := Nat.mul_pos (Nat.mul_pos (by omega) hd_pos) ha_pos
  have hlt_K : m * K < M * K := by
    calc m * K
        = (2 * m * D) * A := by dsimp [K]; ac_rfl
      _ < ((2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) *
           (2 * d5 + 1) * (2 * d6 + 1) * (2 * d7 + 1)) * A :=
          Nat.mul_lt_mul_of_pos_right hlt1 ha_pos
      _ ≤ ((2 * a1 + 1) * (2 * a2 + 1) * (2 * a3 + 1) * (2 * a4 + 1) *
           (2 * a5 + 1) * (2 * a6 + 1) * (2 * a7 + 1)) * D := hprod_le
      _ ≤ (2 * M * A) * D := Nat.mul_le_mul_right D hbound
      _ = M * K := by dsimp [K]; ac_rfl
  exact Nat.lt_of_mul_lt_mul_right hlt_K

private theorem k7_eq_unpack {d1 d2 d3 d4 d5 d6 d7 m : Nat}
    (heq : 2 * m * [d1, d2, d3, d4, d5, d6, d7].prod =
           oddProd [d1, d2, d3, d4, d5, d6, d7] - 1) :
    2 * m * (d1 * d2 * d3 * d4 * d5 * d6 * d7) =
    (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) *
    (2 * d5 + 1) * (2 * d6 + 1) * (2 * d7 + 1) - 1 := by
  simpa [oddProd, List.prod_cons, Nat.mul_assoc] using heq

/-- Helper: `NatPrime 35` is false (since `5 ∣ 35`). -/
private theorem not_prime_35 : ¬ NatPrime 35 := by
  intro ⟨_, h⟩
  have h5 : 5 ∣ 35 := ⟨7, by omega⟩
  have := h 5 h5
  omega

/-- **`k = 7` Collapse (`d₁ ≥ 17`, primality-free)**:
    No strictly increasing 7-tuple with `d₁ ≥ 17`, all odd, all `≡ 2 (mod 3)`, satisfies
    the Carmichael divisibility condition. -/
theorem k7_collapse_d1_ge_17_empty
    (d1 d2 d3 d4 d5 d6 d7 m : Nat)
    (h12 : d1 < d2) (h23 : d2 < d3) (h34 : d3 < d4)
    (h45 : d4 < d5) (h56 : d5 < d6) (h67 : d6 < d7)
    (hd1_ge : 17 ≤ d1)
    (hall_odd : ∀ d ∈ [d1, d2, d3, d4, d5, d6, d7], d % 2 = 1)
    (hmod3 : ∀ d ∈ [d1, d2, d3, d4, d5, d6, d7], d % 3 = 2)
    (heq : 2 * m * [d1, d2, d3, d4, d5, d6, d7].prod =
           oddProd [d1, d2, d3, d4, d5, d6, d7] - 1) :
    False := by
  have hm12 := odd_k_mod12_lock_all_mod2 [d1, d2, d3, d4, d5, d6, d7] m (by simp)
    hall_odd hmod3 heq
  have hpos : ∀ d ∈ [d1, d2, d3, d4, d5, d6, d7], 1 ≤ d := by
    intro d hd; simp at hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hm73 := k7_m_ge_73_of_mod12 [d1, d2, d3, d4, d5, d6, d7] m rfl hpos hm12 heq
  have h2_odd := hall_odd d2 (by simp); have h2_3 := hmod3 d2 (by simp)
  have h3_odd := hall_odd d3 (by simp); have h3_3 := hmod3 d3 (by simp)
  have h4_odd := hall_odd d4 (by simp); have h4_3 := hmod3 d4 (by simp)
  have h5_odd := hall_odd d5 (by simp); have h5_3 := hmod3 d5 (by simp)
  have h6_odd := hall_odd d6 (by simp); have h6_3 := hmod3 d6 (by simp)
  have h7_odd := hall_odd d7 (by simp); have h7_3 := hmod3 d7 (by simp)
  have hm_lt : m < 73 := k7_m_lt_of_bounds
    hd1_ge (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (k7_eq_unpack heq)
    (by decide : (2 * 17 + 1) * (2 * 23 + 1) * (2 * 29 + 1) * (2 * 35 + 1) *
                 (2 * 41 + 1) * (2 * 47 + 1) * (2 * 53 + 1) ≤
                 2 * 73 * (17 * 23 * 29 * 35 * 41 * 47 * 53))
  omega

/-- **`k = 7` Collapse (`d₁ ≥ 11`, prime-factor case)**:
    Since `2 * 17 + 1 = 35` is composite, `d₁ = 11` forces `d₂ ≥ 23`, and
    `(11, 23, 29, 35, 41, 47, 53)` has ratio `72.836 < 73`. Combined with
    `d₁ ≥ 17`, NO solution exists for any `d₁ ≥ 11`. -/
theorem k7_collapse_d1_ge_11_prime_empty
    (d1 d2 d3 d4 d5 d6 d7 m : Nat)
    (h12 : d1 < d2) (h23 : d2 < d3) (h34 : d3 < d4)
    (h45 : d4 < d5) (h56 : d5 < d6) (h67 : d6 < d7)
    (hd1_ge : 11 ≤ d1)
    (hall_odd : ∀ d ∈ [d1, d2, d3, d4, d5, d6, d7], d % 2 = 1)
    (hmod3 : ∀ d ∈ [d1, d2, d3, d4, d5, d6, d7], d % 3 = 2)
    (hp2 : NatPrime (2 * d2 + 1))
    (heq : 2 * m * [d1, d2, d3, d4, d5, d6, d7].prod =
           oddProd [d1, d2, d3, d4, d5, d6, d7] - 1) :
    False := by
  have h1_odd := hall_odd d1 (by simp); have h1_3 := hmod3 d1 (by simp)
  by_cases hd1_17 : 17 ≤ d1
  · exact k7_collapse_d1_ge_17_empty d1 d2 d3 d4 d5 d6 d7 m h12 h23 h34 h45 h56 h67
      hd1_17 hall_odd hmod3 heq
  · have hd1_eq : d1 = 11 := by omega
    have hm12 := odd_k_mod12_lock_all_mod2 [d1, d2, d3, d4, d5, d6, d7] m (by simp)
      hall_odd hmod3 heq
    have hpos : ∀ d ∈ [d1, d2, d3, d4, d5, d6, d7], 1 ≤ d := by
      intro d hd; simp at hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hm73 := k7_m_ge_73_of_mod12 [d1, d2, d3, d4, d5, d6, d7] m rfl hpos hm12 heq
    have h2_odd := hall_odd d2 (by simp); have h2_3 := hmod3 d2 (by simp)
    have h2_ne_17 : d2 ≠ 17 := by
      intro h; subst h; exact not_prime_35 hp2
    have h3_odd := hall_odd d3 (by simp); have h3_3 := hmod3 d3 (by simp)
    have h4_odd := hall_odd d4 (by simp); have h4_3 := hmod3 d4 (by simp)
    have h5_odd := hall_odd d5 (by simp); have h5_3 := hmod3 d5 (by simp)
    have h6_odd := hall_odd d6 (by simp); have h6_3 := hmod3 d6 (by simp)
    have h7_odd := hall_odd d7 (by simp); have h7_3 := hmod3 d7 (by simp)
    have hm_lt : m < 73 := k7_m_lt_of_bounds
      (by omega : 11 ≤ d1) (by omega : 23 ≤ d2) (by omega : 29 ≤ d3) (by omega : 35 ≤ d4)
      (by omega : 41 ≤ d5) (by omega : 47 ≤ d6) (by omega : 53 ≤ d7)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (k7_eq_unpack heq)
      (by decide : (2 * 11 + 1) * (2 * 23 + 1) * (2 * 29 + 1) * (2 * 35 + 1) *
                   (2 * 41 + 1) * (2 * 47 + 1) * (2 * 53 + 1) ≤
                   2 * 73 * (11 * 23 * 29 * 35 * 41 * 47 * 53))
    omega

/-- **`k = 7` Collapse (`d₁ = 5`)**:
    Forces `m < 85`; combined with `m ≡ 1 (mod 12)` and `m ≥ 73`, forces `m = 73`. -/
theorem k7_collapse_d1_eq_5_forces_m_73
    (d2 d3 d4 d5 d6 d7 m : Nat)
    (h12 : 5 < d2) (h23 : d2 < d3) (h34 : d3 < d4)
    (h45 : d4 < d5) (h56 : d5 < d6) (h67 : d6 < d7)
    (hall_odd : ∀ d ∈ [5, d2, d3, d4, d5, d6, d7], d % 2 = 1)
    (hmod3 : ∀ d ∈ [5, d2, d3, d4, d5, d6, d7], d % 3 = 2)
    (heq : 2 * m * [5, d2, d3, d4, d5, d6, d7].prod =
           oddProd [5, d2, d3, d4, d5, d6, d7] - 1) :
    m = 73 := by
  have hm12 := odd_k_mod12_lock_all_mod2 [5, d2, d3, d4, d5, d6, d7] m (by simp)
    hall_odd hmod3 heq
  have hpos : ∀ d ∈ [5, d2, d3, d4, d5, d6, d7], 1 ≤ d := by
    intro d hd; simp at hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hm73 := k7_m_ge_73_of_mod12 [5, d2, d3, d4, d5, d6, d7] m rfl hpos hm12 heq
  have h2_odd := hall_odd d2 (by simp); have h2_3 := hmod3 d2 (by simp)
  have h3_odd := hall_odd d3 (by simp); have h3_3 := hmod3 d3 (by simp)
  have h4_odd := hall_odd d4 (by simp); have h4_3 := hmod3 d4 (by simp)
  have h5_odd := hall_odd d5 (by simp); have h5_3 := hmod3 d5 (by simp)
  have h6_odd := hall_odd d6 (by simp); have h6_3 := hmod3 d6 (by simp)
  have h7_odd := hall_odd d7 (by simp); have h7_3 := hmod3 d7 (by simp)
  have hm_lt : m < 85 := k7_m_lt_of_bounds
    (Nat.le_refl 5) (by omega : 11 ≤ d2) (by omega : 17 ≤ d3) (by omega : 23 ≤ d4)
    (by omega : 29 ≤ d5) (by omega : 35 ≤ d6) (by omega : 41 ≤ d7)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (k7_eq_unpack heq)
    (by decide : (2 * 5 + 1) * (2 * 11 + 1) * (2 * 17 + 1) * (2 * 23 + 1) *
                 (2 * 29 + 1) * (2 * 35 + 1) * (2 * 41 + 1) ≤
                 2 * 85 * (5 * 11 * 17 * 23 * 29 * 35 * 41))
  omega

/-- **`k = 7` Collapse (`d₁ = 1`)**:
    Forces `m > 96` via `strict_prefix_gap` (`r = 1, d₁ = 1, p₁ = 3`) and `m < 121`;
    combined with `m ≡ 1 (mod 12)`, forces `m ∈ {97, 109}`. -/
theorem k7_collapse_d1_eq_1_forces_m_in
    (d2 d3 d4 d5 d6 d7 m : Nat)
    (h12 : 1 < d2) (h23 : d2 < d3) (h34 : d3 < d4)
    (h45 : d4 < d5) (h56 : d5 < d6) (h67 : d6 < d7)
    (hall_odd : ∀ d ∈ [d2, d3, d4, d5, d6, d7], d % 2 = 1)
    (hmod3 : ∀ d ∈ [d2, d3, d4, d5, d6, d7], d % 3 = 2)
    (heq : 2 * m * [1, d2, d3, d4, d5, d6, d7].prod =
           oddProd [1, d2, d3, d4, d5, d6, d7] - 1) :
    m = 97 ∨ m = 109 := by
  have hm12 := odd_k_mod12_lock_d1_eq_1 [d2, d3, d4, d5, d6, d7] m (by simp)
    hall_odd hmod3 heq
  have hgap := MinimallyNonCyclicPolynomialNoGo.strict_prefix_gap
    [1] [d2, d3, d4, d5, d6, d7] m
    (by simp) (by simp)
    (by intro d hd; simp at hd; omega)
    (by intro d hd; simp at hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    heq
  have hm96 : 96 < m := by
    simpa [MinimallyNonCyclicPolynomialNoGo.oddProd] using hgap
  have h2_odd := hall_odd d2 (by simp); have h2_3 := hmod3 d2 (by simp)
  have h3_odd := hall_odd d3 (by simp); have h3_3 := hmod3 d3 (by simp)
  have h4_odd := hall_odd d4 (by simp); have h4_3 := hmod3 d4 (by simp)
  have h5_odd := hall_odd d5 (by simp); have h5_3 := hmod3 d5 (by simp)
  have h6_odd := hall_odd d6 (by simp); have h6_3 := hmod3 d6 (by simp)
  have h7_odd := hall_odd d7 (by simp); have h7_3 := hmod3 d7 (by simp)
  have hm_lt : m < 121 := k7_m_lt_of_bounds
    (Nat.le_refl 1) (by omega : 5 ≤ d2) (by omega : 11 ≤ d3) (by omega : 17 ≤ d4)
    (by omega : 23 ≤ d5) (by omega : 29 ≤ d6) (by omega : 35 ≤ d7)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (k7_eq_unpack heq)
    (by decide : (2 * 1 + 1) * (2 * 5 + 1) * (2 * 11 + 1) * (2 * 17 + 1) *
                 (2 * 23 + 1) * (2 * 29 + 1) * (2 * 35 + 1) ≤
                 2 * 121 * (1 * 5 * 11 * 17 * 23 * 29 * 35))
  omega

end MinimallyNonCyclicOddParityLock
