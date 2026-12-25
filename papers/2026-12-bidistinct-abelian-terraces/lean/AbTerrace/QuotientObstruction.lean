import AbTerrace.Structure

/-!
# Theorems 1(b) & 1(c): Universal Finite Abelian Quotient Obstructions
Proves via the parallelogram identity over `Nat` modular arithmetic (zero Mathlib):
1. `six_mul_S2`: `6 * S2 m = m * (m - 1) * (2 * m - 1)`.
2. `parallelogram_terrace_mod`: for any homomorphism `φ : G → Z_m` and square-compatible modulus `M`,
   `2 * ∑_{x ∈ G} φ(x)^2 + 2 * φ(sumAll G)^2 ≡ 4 * ∑_{x ∈ G} φ(x)^2 (mod M)`.
3. `sylow2_quotient_obstruction` (Theorem 1(b)): No finite abelian group `G` admitting a
   bi-distinct directed terrace can surject onto `Z_{2^e}` (`e ≥ 2`) with odd fiber `F`
   and `φ(sumAll G) = 2^{e-1}`.
4. `sylow3_quotient_obstruction` (Theorem 1(c)): No finite abelian group `G` admitting a
   bi-distinct directed terrace can surject onto `Z_{3^r}` (`r ≥ 1`) with fiber `F` (`3 ∤ F`)
   and `φ(sumAll G) = 0`.
-/

namespace AbTerrace

/-- `S2 m = ∑_{k=0}^{m-1} k^2`. -/
def S2 (m : Nat) : Nat :=
  cSum natCMon m (fun k => k.val * k.val)

theorem six_mul_S2 (m : Nat) : 6 * S2 m = m * (m - 1) * (2 * m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold S2 cSum
    change 6 * (S2 m + m * m) = (m + 1) * m * (2 * (m + 1) - 1)
    rw [Nat.mul_add, ih]
    cases m with
    | zero => rfl
    | succ k =>
      have h1 : (k + 1) - 1 = k := by omega
      have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have h3 : 2 * (k + 1 + 1) - 1 = 2 * k + 3 := by omega
      rw [h1, h2, h3]
      have hL : (k + 1) * k * (2 * k + 1) + 6 * ((k + 1) * (k + 1)) =
          (k + 1) * (k * (2 * k + 1) + 6 * (k + 1)) := by
        rw [Nat.mul_assoc (k + 1) k, ← Nat.mul_assoc 6, Nat.mul_comm 6 (k + 1),
            Nat.mul_assoc (k + 1) 6, ← Nat.mul_add, Nat.mul_comm (k + 1) 6]
      have hR : (k + 1 + 1) * (k + 1) * (2 * k + 3) =
          (k + 1) * ((k + 2) * (2 * k + 3)) := by
        rw [Nat.mul_comm (k + 1 + 1) (k + 1), Nat.mul_assoc]
      rw [hL, hR]
      congr 1
      have hA : k * (2 * k + 1) + 6 * (k + 1) = 2 * (k * k) + 7 * k + 6 := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc 2 k k]; omega
      have hB : (k + 2) * (2 * k + 3) = 2 * (k * k) + 7 * k + 6 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc 2 k k]; omega
      rw [hA, hB]

/-- Congruence of squares lifted from `mod (2 * q)` to `mod (4 * q)`. -/
theorem sq_mod_lift_even (q x y : Nat) (h : x % (2 * q) = y % (2 * q)) :
    (x * x) % (4 * q) = (y * y) % (4 * q) := by
  have hx : x = 2 * q * (x / (2 * q)) + x % (2 * q) := (Nat.div_add_mod x (2 * q)).symm
  have hy : y = 2 * q * (y / (2 * q)) + y % (2 * q) := (Nat.div_add_mod y (2 * q)).symm
  let r := x % (2 * q)
  have hsq : ∀ t : Nat, ((2 * q * t + r) * (2 * q * t + r)) % (4 * q) = (r * r) % (4 * q) := by
    intro t
    have hexp : (2 * q * t + r) * (2 * q * t + r) = 4 * q * (q * t * t + t * r) + r * r := by
      have h1 : (2 * q * t + r) * (2 * q * t + r) =
          (2 * q * t) * (2 * q * t) + 2 * (2 * q * t * r) + r * r := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have : r * (2 * q * t) = 2 * q * t * r := Nat.mul_comm _ _
        rw [this]; omega
      rw [h1]
      have h2 : (2 * q * t) * (2 * q * t) = 4 * q * (q * t * t) := by
        have : 2 * 2 = 4 := rfl
        calc (2 * q * t) * (2 * q * t) = (2 * 2) * q * (q * t * t) := by ac_rfl
          _ = 4 * q * (q * t * t) := by rw [this]
      have h3 : 2 * (2 * q * t * r) = 4 * q * (t * r) := by
        have : 2 * 2 = 4 := rfl
        calc 2 * (2 * q * t * r) = (2 * 2) * q * (t * r) := by ac_rfl
          _ = 4 * q * (t * r) := by rw [this]
      rw [h2, h3, ← Nat.mul_add]
    rw [hexp, Nat.mul_add_mod]
  rw [hx, hy, ← h]
  exact (hsq (x / (2 * q))).trans (hsq (y / (2 * q))).symm

/-- Congruence of squares mod `m`. -/
theorem sq_mod_eq (m x y : Nat) (h : x % m = y % m) : (x * x) % m = (y * y) % m := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

private theorem add_mod_cancel_right {m a b c : Nat} (hm : 0 < m)
    (h : (a + c) % m = (b + c) % m) : a % m = b % m := by
  have ha : a % m < m := Nat.mod_lt a hm
  have hb : b % m < m := Nat.mod_lt b hm
  have hc : c % m < m := Nat.mod_lt c hm
  rw [Nat.add_mod a c, Nat.add_mod b c] at h
  by_cases h1 : a % m + c % m < m
  · by_cases h2 : b % m + c % m < m
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
    · have h2' : (b % m + c % m) % m = b % m + c % m - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt h1, h2'] at h; omega
  · by_cases h2 : b % m + c % m < m
    · have h1' : (a % m + c % m) % m = a % m + c % m - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', Nat.mod_eq_of_lt h2] at h; omega
    · have h1' : (a % m + c % m) % m = a % m + c % m - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2' : (b % m + c % m) % m = b % m + c % m - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', h2'] at h; omega

private theorem nat_parallelogram {x y : Nat} (hyx : y ≤ x) :
    (x + y) * (x + y) + (x - y) * (x - y) = 2 * (x * x + y * y) := by
  obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, (Nat.add_sub_cancel' hyx).symm⟩
  have hsub : y + d - y = d := by omega
  rw [hsub]
  have h1 : (y + d + y) * (y + d + y) = 4 * (y * y) + 4 * (y * d) + d * d := by
    have h2y : y + d + y = 2 * y + d := by omega
    rw [h2y, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h4 : (2 * y) * (2 * y) = 4 * (y * y) := by
      have : 2 * 2 = 4 := rfl
      calc (2 * y) * (2 * y) = (2 * 2) * (y * y) := by ac_rfl
        _ = 4 * (y * y) := by rw [this]
    have h4d : (2 * y) * d + d * (2 * y) = 4 * (y * d) := by
      have hcomm : d * (2 * y) = 2 * (y * d) := by ac_rfl
      have hl : (2 * y) * d = 2 * (y * d) := by ac_rfl
      rw [hcomm, hl]; omega
    rw [h4]; omega
  have h2 : 2 * ((y + d) * (y + d) + y * y) = 4 * (y * y) + 4 * (y * d) + 2 * (d * d) := by
    have hsq : (y + d) * (y + d) = y * y + 2 * (y * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hc : d * y = y * d := Nat.mul_comm d y
      rw [hc]; omega
    rw [hsq]; omega
  rw [h1, h2]; omega

/-- Modular parallelogram law without subtraction branches (shifts `x` to `x' = x + m * y ≥ y`). -/
theorem parallelogram_mod {m M : Nat} (hm : 0 < m)
    (hsq : ∀ u v, u % m = v % m → (u * u) % M = (v * v) % M)
    (x y s d : Nat)
    (hs : s % m = (x + y) % m)
    (hd : (d + y) % m = x % m) :
    (s * s + d * d) % M = (2 * (x * x + y * y)) % M := by
  let x' := x + m * y
  have hyx' : y ≤ x' := by
    have : 1 * y ≤ m * y := Nat.mul_le_mul_right y hm
    omega
  have hx'm : x' % m = x % m := by
    show (x + m * y) % m = x % m
    rw [Nat.add_comm, Nat.mul_add_mod]
  have hs' : s % m = (x' + y) % m := by
    rw [hs, Nat.add_mod x' y, hx'm, ← Nat.add_mod x y]
  have hd' : d % m = (x' - y) % m := by
    apply add_mod_cancel_right hm (c := y)
    rw [Nat.sub_add_cancel hyx', hx'm, hd]
  have h1 : (s * s) % M = ((x' + y) * (x' + y)) % M := hsq s (x' + y) hs'
  have h2 : (d * d) % M = ((x' - y) * (x' - y)) % M := hsq d (x' - y) hd'
  have h3 : (x' * x') % M = (x * x) % M := hsq x' x hx'm
  calc (s * s + d * d) % M
      = ((s * s) % M + (d * d) % M) % M := Nat.add_mod _ _ _
    _ = (((x' + y) * (x' + y)) % M + ((x' - y) * (x' - y)) % M) % M := by rw [h1, h2]
    _ = ((x' + y) * (x' + y) + (x' - y) * (x' - y)) % M := (Nat.add_mod _ _ _).symm
    _ = (2 * (x' * x' + y * y)) % M := by rw [nat_parallelogram hyx']
    _ = (2 * (x * x + y * y)) % M := by
          rw [Nat.mul_mod 2 (x' * x' + y * y), Nat.add_mod (x' * x') (y * y), h3,
              ← Nat.add_mod (x * x) (y * y), ← Nat.mul_mod 2 (x * x + y * y)]

/-- Helper: `cSum natCMon k f % M` is preserved under pointwise `% M` equivalence. -/
theorem cSum_nat_mod_congr {k M : Nat} {f g : Fin k → Nat}
    (h : ∀ i, f i % M = g i % M) :
    cSum natCMon k f % M = cSum natCMon k g % M := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold cSum
    change (cSum natCMon k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩) % M =
           (cSum natCMon k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨k, Nat.lt_succ_self k⟩) % M
    rw [Nat.add_mod, ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        h ⟨k, Nat.lt_succ_self k⟩, ← Nat.add_mod]

/-- Helper: `∑_{i < k} 2 * (g(i+1) + g(i)) + 2 * (g 0 + g k) = 4 * ∑_{i ≤ k} g(i)`. -/
theorem sum_two_adj_add_ends (g : Nat → Nat) (k : Nat) :
    cSum natCMon k (fun i => 2 * (g (i.val + 1) + g i.val)) + 2 * (g 0 + g k) =
    4 * cSum natCMon (k + 1) (fun i => g i.val) := by
  induction k with
  | zero =>
    unfold cSum
    change 0 + 2 * (g 0 + g 0) = 4 * (0 + g 0)
    omega
  | succ k ih =>
    have hstep1 : cSum natCMon (k + 1) (fun i => 2 * (g (i.val + 1) + g i.val)) =
        cSum natCMon k (fun i => 2 * (g (i.val + 1) + g i.val)) + 2 * (g (k + 1) + g k) := rfl
    have hstep2 : cSum natCMon (k + 1 + 1) (fun i => g i.val) =
        cSum natCMon (k + 1) (fun i => g i.val) + g (k + 1) := rfl
    rw [hstep1, hstep2]
    omega

/-- Master Quadratic-Sum Identity for ANY homomorphism `φ : G → Z_m` and square-compatible modulus `M`:
    if `G` admits a bi-distinct directed terrace, then
    `(2 * ∑_{x ∈ G} φ(x)^2 + 2 * φ(sumAll G)^2) % M = (4 * ∑_{x ∈ G} φ(x)^2) % M`. -/
theorem terrace_quad_hom_identity {n m M : Nat} (hn : 2 ≤ n) (hm : 0 < m)
    (G : AbGroup n) (a : Fin n → Fin n) (ha : IsBiDistinctTerrace G a)
    (φ : Fin n → Nat)
    (hφ0 : φ G.zero = 0)
    (hφadd : ∀ x y, φ (G.add x y) % m = (φ x + φ y) % m)
    (hsq : ∀ u v, u % m = v % m → (u * u) % M = (v * v) % M) :
    (2 * cSum natCMon n (fun x => φ x * φ x) + 2 * (φ (sumAll G) * φ (sumAll G))) % M =
    (4 * cSum natCMon n (fun x => φ x * φ x)) % M := by
  let a' := shiftTerrace (by omega) G a
  have ha' := shift_preserves_biDistinct (by omega) G a ha
  have h0 : a' ⟨0, by omega⟩ = G.zero := shift_zero (by omega) G a
  have hlast : a' ⟨n - 1, by omega⟩ = sumAll G := a_last_eq_sumAll hn G a' ha' h0
  let s : Fin (n - 1) → Fin n := fun i => G.add (a' ⟨i.val + 1, by omega⟩) (a' ⟨i.val, by omega⟩)
  let d : Fin (n - 1) → Fin n := fun i => G.sub (a' ⟨i.val + 1, by omega⟩) (a' ⟨i.val, by omega⟩)
  have hφsub : ∀ x y, (φ (G.sub x y) + φ y) % m = φ x % m := by
    intro x y
    rw [← hφadd (G.sub x y) y, G.sub_add_cancel]
  -- Pointwise parallelogram mod M
  have hpt : ∀ i : Fin (n - 1),
      (φ (s i) * φ (s i) + φ (d i) * φ (d i)) % M =
      (2 * (φ (a' ⟨i.val + 1, by omega⟩) * φ (a' ⟨i.val + 1, by omega⟩) +
            φ (a' ⟨i.val, by omega⟩) * φ (a' ⟨i.val, by omega⟩))) % M := by
    intro i
    exact parallelogram_mod hm hsq
      (φ (a' ⟨i.val + 1, by omega⟩)) (φ (a' ⟨i.val, by omega⟩))
      (φ (s i)) (φ (d i))
      (hφadd _ _) (hφsub _ _)
  have hsum_mod := cSum_nat_mod_congr hpt
  -- Evaluate LHS of hsum_mod: cSum s^2 + cSum d^2 = 2 * cSum_G φ(x)^2
  have hLHS : cSum natCMon (n - 1) (fun i => φ (s i) * φ (s i) + φ (d i) * φ (d i)) =
      2 * cSum natCMon n (fun x => φ x * φ x) := by
    have hsplit := cSum_add natCMon (n - 1) (fun i => φ (s i) * φ (s i)) (fun i => φ (d i) * φ (d i))
    have hs_eq := cSum_of_inj_avoid_zero natCMon (by omega) s G.zero ha'.2.2
      (sums_nonzero hn G a' ha' h0) (fun x => φ x * φ x) (by rw [hφ0]; rfl)
    have hd_eq := cSum_of_inj_avoid_zero natCMon (by omega) d G.zero ha'.2.1
      (diffs_nonzero G a' ha') (fun x => φ x * φ x) (by rw [hφ0]; rfl)
    change cSum natCMon (n - 1) (fun i => φ (s i) * φ (s i) + φ (d i) * φ (d i)) =
           cSum natCMon (n - 1) (fun i => φ (s i) * φ (s i)) +
           cSum natCMon (n - 1) (fun i => φ (d i) * φ (d i)) at hsplit
    rw [hs_eq, hd_eq] at hsplit
    omega
  -- Evaluate RHS + ends using sum_two_adj_add_ends
  let g : Nat → Nat := fun j => if hj : j < n then φ (a' ⟨j, hj⟩) * φ (a' ⟨j, hj⟩) else 0
  have hRHS_eq : cSum natCMon (n - 1)
      (fun i => 2 * (φ (a' ⟨i.val + 1, by omega⟩) * φ (a' ⟨i.val + 1, by omega⟩) +
                     φ (a' ⟨i.val, by omega⟩) * φ (a' ⟨i.val, by omega⟩))) =
      cSum natCMon (n - 1) (fun i => 2 * (g (i.val + 1) + g i.val)) := by
    apply cSum_congr; intro i; unfold g; simp [show i.val + 1 < n by omega, show i.val < n by omega]
  have hends := sum_two_adj_add_ends g (n - 1)
  have hg0 : g 0 = 0 := by unfold g; simp [show 0 < n by omega, h0, hφ0]
  have hglast : g (n - 1) = φ (sumAll G) * φ (sumAll G) := by
    unfold g; simp [show n - 1 < n by omega, hlast]
  have hgsum : cSum natCMon ((n - 1) + 1) (fun i => g i.val) = cSum natCMon n (fun x => φ x * φ x) := by
    cases n with
    | zero => omega
    | succ k =>
      show cSum natCMon (k + 1) (fun i => g i.val) = _
      have hc : cSum natCMon (k + 1) (fun i => g i.val) =
          cSum natCMon (k + 1) (fun i => φ (a' i) * φ (a' i)) := by
        apply cSum_congr; intro i; unfold g; simp [i.isLt]
      rw [hc]
      exact cSum_perm natCMon a' ha'.1 (fun x => φ x * φ x)
  rw [hg0, hglast, hgsum, Nat.zero_add] at hends
  rw [hLHS, hRHS_eq] at hsum_mod
  calc (2 * cSum natCMon n (fun x => φ x * φ x) + 2 * (φ (sumAll G) * φ (sumAll G))) % M
      = ((2 * cSum natCMon n (fun x => φ x * φ x)) % M + 2 * (φ (sumAll G) * φ (sumAll G))) % M := by
          exact (Nat.mod_add_mod _ _ _).symm
    _ = ((cSum natCMon (n - 1) (fun i => 2 * (g (i.val + 1) + g i.val))) % M +
          2 * (φ (sumAll G) * φ (sumAll G))) % M := by rw [hsum_mod]
    _ = (cSum natCMon (n - 1) (fun i => 2 * (g (i.val + 1) + g i.val)) +
          2 * (φ (sumAll G) * φ (sumAll G))) % M := by
          exact Nat.mod_add_mod _ _ _
    _ = (4 * cSum natCMon n (fun x => φ x * φ x)) % M := by rw [hends]

/-- Helper: `2^e ≥ 4` for `e ≥ 2`, and `2^(e+1) = 2 * 2^e`. -/
private theorem two_pow_ge_four {e : Nat} (he : 2 ≤ e) : 4 ≤ 2 ^ e := by
  have : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he
  exact this

private theorem two_pow_odd_S2 (e : Nat) (he : 2 ≤ e) :
    (2 * S2 (2 ^ e)) % (2 ^ (e + 1)) = 2 ^ e := by
  have h6 := six_mul_S2 (2 ^ e)
  have hge : 4 ≤ 2 ^ e := two_pow_ge_four he
  -- 3 * (2 * S2 (2^e)) = 2^e * (2^e - 1) * (2^(e+1) - 1)
  -- Since (2^e - 1) and (2^(e+1) - 1) are both odd, their product is odd: 2*t + 1.
  -- So 3 * (2 * S2 (2^e)) = 2^e * (2*t + 1) = 2^(e+1) * t + 2^e ≡ 2^e (mod 2^(e+1)).
  -- Also 3 * 2^e = 2^(e+1) + 2^e ≡ 2^e (mod 2^(e+1)).
  -- Since 3 is odd, 2^(e+1) ∣ 3 * x → 2^(e+1) ∣ x!
  have hpow : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ, Nat.mul_comm]
  have hodd1 : (2 ^ e - 1) % 2 = 1 := by
    have heven : 2 ^ e % 2 = 0 := by
      rw [show e = (e - 1) + 1 by omega, Nat.pow_succ]; omega
    omega
  have hodd2 : (2 * 2 ^ e - 1) % 2 = 1 := by omega
  have hprod_odd : ((2 ^ e - 1) * (2 * 2 ^ e - 1)) % 2 = 1 := by
    rw [Nat.mul_mod, hodd1, hodd2]
  let P := (2 ^ e - 1) * (2 * 2 ^ e - 1)
  have hP : P = 2 * (P / 2) + 1 := by
    have := Nat.div_add_mod P 2; omega
  obtain ⟨t, ht⟩ : ∃ t, P = 2 * t + 1 := ⟨P / 2, hP⟩
  have h3S : 3 * (2 * S2 (2 ^ e)) = 2 ^ (e + 1) * t + 2 ^ e := by
    calc 3 * (2 * S2 (2 ^ e))
        = 6 * S2 (2 ^ e) := by omega
      _ = 2 ^ e * P := by rw [h6, Nat.mul_assoc]
      _ = 2 ^ e * (2 * t + 1) := by rw [ht]
      _ = 2 ^ (e + 1) * t + 2 ^ e := by
          rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ e) 2, ← hpow]
  -- Now 3 * (2 * S2 (2^e)) % 2^(e+1) = 2^e % 2^(e+1) = 2^e.
  -- Write 2 * S2 (2^e) = q * 2^(e+1) + r with r < 2^(e+1).
  -- Then (3 * r) % 2^(e+1) = 2^e. Since r < 2 * 2^e, 3 * r < 6 * 2^e = 3 * 2^(e+1).
  -- Checking the 3 cases 3*r = 2^e, 3*r = 2^(e+1) + 2^e = 3*2^e, 3*r = 2*2^(e+1) + 2^e = 5*2^e:
  -- wait: 3 ∣ 2^e is false (since 2^e % 3 ∈ {1, 2}) and 3 ∣ 5*2^e is false! Only r = 2^e works!
  have h3mod : (3 * (2 * S2 (2 ^ e))) % 2 ^ (e + 1) = 2 ^ e := by
    rw [h3S, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  let r := (2 * S2 (2 ^ e)) % 2 ^ (e + 1)
  have hrlt : r < 2 ^ (e + 1) := Nat.mod_lt _ (by omega)
  have h3r : (3 * r) % 2 ^ (e + 1) = 2 ^ e := by
    rw [Nat.mul_mod 3, Nat.mod_mod, ← Nat.mul_mod 3]; exact h3mod
  have hpow3 : 2 ^ e % 3 ≠ 0 := by
    clear h3S h3mod h3r hrlt hprod_odd hP ht t hodd1 hodd2 h6 hge he hpow r P
    induction e with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  -- 3 * r = q * 2^(e+1) + 2^e with q ∈ {0, 1, 2}
  have hdiv := Nat.div_add_mod (3 * r) (2 ^ (e + 1))
  rw [h3r] at hdiv
  have hq : 3 * r / 2 ^ (e + 1) < 3 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  have hq_cases : 3 * r / 2 ^ (e + 1) = 0 ∨ 3 * r / 2 ^ (e + 1) = 1 ∨ 3 * r / 2 ^ (e + 1) = 2 := by
    generalize 3 * r / 2 ^ (e + 1) = q at hq ⊢; omega
  rcases hq_cases with hq0 | hq1 | hq2
  · rw [hq0, Nat.mul_zero, Nat.zero_add] at hdiv; omega
  · rw [hq1, Nat.mul_one] at hdiv; omega
  · rw [hq2] at hdiv; omega

/-- **Theorem 1(b) (Sylow-2 Quadratic-Lift Obstruction)**:
    No finite abelian group `G` admitting a bi-distinct directed terrace can admit a homomorphism
    `φ : G → Z_{2^e}` (`e ≥ 2`) with odd fiber `F` (so `∑_{x ∈ G} φ(x)^2 = F * S2 (2^e)`)
    and `φ(sumAll G) = 2^(e-1)`. -/
theorem sylow2_quotient_obstruction {n e F : Nat} (hn : 2 ≤ n) (he : 2 ≤ e) (hFodd : F % 2 = 1)
    (G : AbGroup n) (a : Fin n → Fin n) (ha : IsBiDistinctTerrace G a)
    (φ : Fin n → Nat)
    (hφ0 : φ G.zero = 0)
    (hφadd : ∀ x y, φ (G.add x y) % 2 ^ e = (φ x + φ y) % 2 ^ e)
    (hfiber : cSum natCMon n (fun x => φ x * φ x) = F * S2 (2 ^ e))
    (hinv : φ (sumAll G) = 2 ^ (e - 1)) : False := by
  have hm : 0 < 2 ^ e := Nat.pos_of_ne_zero (by have := two_pow_ge_four he; omega)
  have h2q : 2 ^ e = 2 * 2 ^ (e - 1) := by
    calc 2 ^ e = 2 ^ ((e - 1) + 1) := by congr 1; omega
      _ = 2 ^ (e - 1) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (e - 1) := Nat.mul_comm _ _
  have h4q : 2 ^ (e + 1) = 4 * 2 ^ (e - 1) := by
    rw [Nat.pow_succ, h2q]; omega
  have hsq : ∀ u v, u % 2 ^ e = v % 2 ^ e → (u * u) % 2 ^ (e + 1) = (v * v) % 2 ^ (e + 1) := by
    intro u v huv
    rw [h2q] at huv
    rw [h4q]
    exact sq_mod_lift_even (2 ^ (e - 1)) u v huv
  have hid := terrace_quad_hom_identity hn hm G a ha φ hφ0 hφadd hsq
  rw [hfiber, hinv] at hid
  -- 2 * (2^(e-1) * 2^(e-1)) = 2^(2e-1) is divisible by 2^(e+1) since e ≥ 2 → 2e-1 ≥ e+1
  have hinv_zero : (2 * (2 ^ (e - 1) * 2 ^ (e - 1))) % 2 ^ (e + 1) = 0 := by
    have hexp : 2 * (2 ^ (e - 1) * 2 ^ (e - 1)) = 2 ^ (e + 1) * 2 ^ (e - 2) := by
      have h1 : 2 ^ (e - 1) * 2 ^ (e - 1) = 2 ^ ((e - 1) + (e - 1)) := (Nat.pow_add 2 _ _).symm
      rw [h1, Nat.mul_comm 2, ← Nat.pow_succ, ← Nat.pow_add]
      congr 1; omega
    rw [hexp, Nat.mul_mod_right]
  have hS := two_pow_odd_S2 e he
  have hpow : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ, Nat.mul_comm]
  -- LHS % 2^(e+1) = (F * (2 * S2 (2^e))) % 2^(e+1) = (F * 2^e) % (2 * 2^e) = 2^e (since F odd)
  have hLHS : (2 * (F * S2 (2 ^ e)) + 2 * (2 ^ (e - 1) * 2 ^ (e - 1))) % 2 ^ (e + 1) = 2 ^ e := by
    rw [Nat.add_mod, hinv_zero, Nat.add_zero, Nat.mod_mod]
    have hrearr : 2 * (F * S2 (2 ^ e)) = F * (2 * S2 (2 ^ e)) := by ac_rfl
    have hmod_step : (F * (2 * S2 (2 ^ e))) % 2 ^ (e + 1) = (F * 2 ^ e) % 2 ^ (e + 1) := by
      have hlt : 2 ^ e < 2 ^ (e + 1) := by omega
      rw [Nat.mul_mod F, hS]; symm; rw [Nat.mul_mod F, Nat.mod_eq_of_lt hlt]
    rw [hrearr, hmod_step]
    obtain ⟨t, ht⟩ : ∃ t, F = 2 * t + 1 := ⟨F / 2, by have := Nat.div_add_mod F 2; omega⟩
    have hF2 : F * 2 ^ e = 2 ^ (e + 1) * t + 2 ^ e := by
      calc F * 2 ^ e = (2 * t + 1) * 2 ^ e := by rw [ht]
        _ = 2 * t * 2 ^ e + 2 ^ e := by rw [Nat.add_mul, Nat.one_mul]
        _ = 2 ^ (e + 1) * t + 2 ^ e := by rw [hpow]; ac_rfl
    rw [hF2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  -- RHS % 2^(e+1) = (2 * F * (2 * S2 (2^e))) % 2^(e+1) = (2 * F * 2^e) % 2^(e+1) = 0
  have hRHS : (4 * (F * S2 (2 ^ e))) % 2 ^ (e + 1) = 0 := by
    have hrearr : 4 * (F * S2 (2 ^ e)) = (2 * F) * (2 * S2 (2 ^ e)) := by
      have : 4 = 2 * 2 := rfl; rw [this]; ac_rfl
    have hmod_step : ((2 * F) * (2 * S2 (2 ^ e))) % 2 ^ (e + 1) = ((2 * F) * 2 ^ e) % 2 ^ (e + 1) := by
      have hlt : 2 ^ e < 2 ^ (e + 1) := by omega
      rw [Nat.mul_mod (2 * F), hS]; symm; rw [Nat.mul_mod (2 * F), Nat.mod_eq_of_lt hlt]
    rw [hrearr, hmod_step]
    have hzero : 2 * F * 2 ^ e = 2 ^ (e + 1) * F := by rw [hpow]; ac_rfl
    rw [hzero, Nat.mul_mod_right]
  rw [hLHS, hRHS] at hid
  have := two_pow_ge_four he
  omega

/-- Helper: `3^r ≥ 3` for `r ≥ 1`, and `S2 (3^r)` is NOT divisible by `3^r`. -/
private theorem three_pow_ge_three {r : Nat} (hr : 1 ≤ r) : 3 ≤ 3 ^ r := by
  have : 3 ^ 1 ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr
  exact this

/-- **Theorem 1(c) (Cyclic Sylow-3 Quadratic Obstruction)**:
    No finite abelian group `G` admitting a bi-distinct directed terrace can admit a homomorphism
    `φ : G → Z_{3^r}` (`r ≥ 1`) with fiber `F` (`3 ∤ F`, so `∑_{x ∈ G} φ(x)^2 = F * S2 (3^r)`)
    and `φ(sumAll G) = 0`. -/
theorem sylow3_quotient_obstruction {n r F : Nat} (hn : 2 ≤ n) (hr : 1 ≤ r) (hF3 : F % 3 ≠ 0)
    (G : AbGroup n) (a : Fin n → Fin n) (ha : IsBiDistinctTerrace G a)
    (φ : Fin n → Nat)
    (hφ0 : φ G.zero = 0)
    (hφadd : ∀ x y, φ (G.add x y) % 3 ^ r = (φ x + φ y) % 3 ^ r)
    (hfiber : cSum natCMon n (fun x => φ x * φ x) = F * S2 (3 ^ r))
    (hinv : φ (sumAll G) = 0) : False := by
  have hge3 : 3 ≤ 3 ^ r := three_pow_ge_three hr
  have hm : 0 < 3 ^ r := by omega
  have hid := terrace_quad_hom_identity hn hm G a ha φ hφ0 hφadd (sq_mod_eq (3 ^ r))
  rw [hfiber, hinv, Nat.mul_zero, Nat.add_zero] at hid
  -- (2 * (F * S2 (3^r))) % 3^r = (4 * (F * S2 (3^r))) % 3^r
  -- Hence (2 * (F * S2 (3^r))) % 3^r = 0, so 3^r ∣ 2 * F * S2 (3^r),
  -- hence 3^(r+1) ∣ 3 * (2 * F * S2 (3^r)) = F * (6 * S2 (3^r)) = F * 3^r * (3^r - 1) * (2 * 3^r - 1).
  have h2div : (2 * (F * S2 (3 ^ r))) % 3 ^ r = 0 := by
    have h4 : 4 * (F * S2 (3 ^ r)) = 2 * (F * S2 (3 ^ r)) + 2 * (F * S2 (3 ^ r)) := by omega
    rw [h4] at hid
    have hsub := add_mod_cancel_right hm (a := 0) (b := 2 * (F * S2 (3 ^ r))) (c := 2 * (F * S2 (3 ^ r)))
      (by rw [Nat.zero_add]; exact hid)
    exact hsub.symm
  -- Write 2 * (F * S2 (3^r)) = q * 3^r
  let q := (2 * (F * S2 (3 ^ r))) / 3 ^ r
  have hq : 2 * (F * S2 (3 ^ r)) = 3 ^ r * q := by
    have h := Nat.div_add_mod (2 * (F * S2 (3 ^ r))) (3 ^ r)
    rw [h2div, Nat.add_zero] at h
    exact h.symm
  have h6 := six_mul_S2 (3 ^ r)
  have hmul3 : 3 ^ r * (3 * q) = 3 ^ r * (F * ((3 ^ r - 1) * (2 * 3 ^ r - 1))) := by
    have hL : 3 ^ r * (3 * q) = F * (6 * S2 (3 ^ r)) := by
      calc 3 ^ r * (3 * q) = 3 * (3 ^ r * q) := by ac_rfl
        _ = 3 * (2 * (F * S2 (3 ^ r))) := by rw [← hq]
        _ = F * (6 * S2 (3 ^ r)) := by
            have : 3 * 2 = 6 := rfl
            calc 3 * (2 * (F * S2 (3 ^ r))) = F * ((3 * 2) * S2 (3 ^ r)) := by ac_rfl
              _ = F * (6 * S2 (3 ^ r)) := by rw [this]
    rw [hL, h6]; ac_rfl
  have hcancel : 3 * q = F * ((3 ^ r - 1) * (2 * 3 ^ r - 1)) :=
    Nat.eq_of_mul_eq_mul_left hm hmul3
  -- Take mod 3: LHS % 3 = 0, RHS % 3 = (F % 3 * (2 * 2)) % 3 ≠ 0!
  have h3pow_mod3 : 3 ^ r % 3 = 0 := by
    rw [show r = (r - 1) + 1 by omega, Nat.pow_succ]; omega
  have h1 : (3 ^ r - 1) % 3 = 2 := by omega
  have h2 : (2 * 3 ^ r - 1) % 3 = 2 := by omega
  have hRHS_mod3 : (F * ((3 ^ r - 1) * (2 * 3 ^ r - 1))) % 3 ≠ 0 := by
    rw [Nat.mul_mod, Nat.mul_mod (3 ^ r - 1), h1, h2]
    omega
  have hLHS_mod3 : (3 * q) % 3 = 0 := by omega
  rw [hcancel] at hLHS_mod3
  exact hRHS_mod3 hLHS_mod3

end AbTerrace
