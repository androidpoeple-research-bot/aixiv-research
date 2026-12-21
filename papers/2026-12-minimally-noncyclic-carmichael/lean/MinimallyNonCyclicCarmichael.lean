/-
  Minimally Non-Cyclic Carmichael Numbers: Pure-Kernel Lean 4 Verification (Tier A, Init-only)

  Contents:
  1. Decidable primality (`NatPrime`, `isPrimeBool`, `isPrimeBool_sound`).
  2. General algebraic foundations:
     - `terminal_linear_identity`
     - `prefix_strict_bound` (for arbitrary `k` / list of `d_i ≥ 1`)
     - `m_gt_two_pow_k_sub_one`
     - `ratio_dec` monotonicity lemma for `(2*d+1)/d`
  3. Theorem 2 (`k3_carmichael_classification`): complete classification for k = 3
     (`{561, 6601}`), plus converse witnesses `witness_561` and `witness_6601`.
  4. Theorem 3 (`k4_primality_free_empty`): complete primality-free emptiness for k = 4
     (discharged via a proved-sound Bool checker with pure-kernel `decide`).
  5. Theorem 5 (`witness_lucas_2015`, `witness_lucas_30222023`, `witness_lucas_193849487`):
     dual minimally non-cyclic Lucas–Carmichael witnesses.

  Zero imports beyond `Init`. Zero `Mathlib`, zero `sorry`, zero `admit`,
  zero `native_decide`, zero custom `axiom`.
-/

namespace MinimallyNonCyclicCarmichael

/-! ### 1. Primality and Sound Trial-Division Checker -/

def NatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def hasNoFactor (n d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d ≤ n then
      if n % d == 0 then false
      else hasNoFactor n (d + 1) fuel
    else true

theorem hasNoFactor_sound (n d fuel : Nat) (h : hasNoFactor n d fuel = true) :
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ n → n % k ≠ 0 := by
  induction fuel generalizing d with
  | zero =>
    intro k hdk hlt
    omega
  | succ fuel ih =>
    unfold hasNoFactor at h
    intro k hdk hlt hkk
    by_cases hdd : d * d ≤ n
    · simp only [hdd, ↓reduceIte] at h
      by_cases hmod : n % d = 0
      · simp [hmod] at h
      · have hbmod : (n % d == 0) = false := by
          cases hb : (n % d == 0)
          · rfl
          · exfalso; exact hmod (beq_iff_eq.mp hb)
        rw [hbmod] at h
        by_cases hkeq : k = d
        · subst hkeq; exact hmod
        · apply ih (d + 1) h k (by omega) (by omega) hkk
    · exfalso
      apply hdd
      have h1 : d * d ≤ k * d := Nat.mul_le_mul_right d hdk
      have h2 : k * d ≤ k * k := Nat.mul_le_mul_left k hdk
      exact Nat.le_trans (Nat.le_trans h1 h2) hkk

def isPrimeBool (n : Nat) : Bool :=
  (2 ≤ n) && hasNoFactor n 2 n

theorem isPrimeBool_sound (n : Nat) (h : isPrimeBool n = true) : NatPrime n := by
  unfold isPrimeBool at h
  have ⟨h2b, hnf⟩ := (Bool.and_eq_true _ _).mp h
  have h2 : 2 ≤ n := decide_eq_true_eq.mp h2b
  refine ⟨h2, ?_⟩
  intro d hdvd
  rcases hdvd with ⟨q, hq⟩
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdn : d = n
    · exact Or.inr hdn
    · exfalso
      have hd0 : d ≠ 0 := by
        intro h0; subst h0; simp at hq; omega
      have hq0 : q ≠ 0 := by
        intro h0; subst h0; simp at hq; omega
      have hq1 : q ≠ 1 := by
        intro h1; subst h1; simp at hq; exact hdn hq.symm
      have hd2 : 2 ≤ d := by omega
      have hq2 : 2 ≤ q := by omega
      have hdltn : d < n := by
        have : d * 1 < d * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        simp at this; omega
      have hqltn : q < n := by
        have : 1 * q < d * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        simp at this; omega
      have hno := hasNoFactor_sound n 2 n hnf
      by_cases hle : d ≤ q
      · have hdd : d * d ≤ n := by
          rw [hq]; exact Nat.mul_le_mul_left d hle
        have hmod : n % d = 0 := by rw [hq]; exact Nat.mul_mod_right d q
        exact hno d hd2 (by omega) hdd hmod
      · have hqq : q * q ≤ n := by
          rw [hq]; exact Nat.mul_le_mul_right q (by omega)
        have hmod : n % q = 0 := by rw [hq]; exact Nat.mul_mod_left d q
        exact hno q hq2 (by omega) hqq hmod

/-! ### 2. General Algebraic Foundations -/

def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

def primeProd : List Nat → Nat
  | [] => 1
  | d :: ds => (2 * d + 1) * primeProd ds

private theorem two_pow_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

theorem prodList_pos (ds : List Nat) (h : ∀ d ∈ ds, 1 ≤ d) : 1 ≤ prodList ds := by
  induction ds with
  | nil => simp [prodList]
  | cons d ds ih =>
    simp only [prodList]
    have hd : 1 ≤ d := h d (List.mem_cons_self ..)
    have hds : 1 ≤ prodList ds := ih (fun x hx => h x (List.mem_cons_of_mem d hx))
    exact Nat.mul_le_mul hd hds

theorem primeProd_ge_two_pow_mul_prodList (ds : List Nat) :
    2 ^ ds.length * prodList ds ≤ primeProd ds := by
  induction ds with
  | nil => simp [prodList, primeProd]
  | cons d ds ih =>
    simp only [List.length_cons, Nat.pow_succ, prodList, primeProd]
    have h1 : 2 * d ≤ 2 * d + 1 := Nat.le_succ (2 * d)
    calc
      2 ^ ds.length * 2 * (d * prodList ds)
          = (2 * d) * (2 ^ ds.length * prodList ds) := by ac_rfl
      _ ≤ (2 * d + 1) * primeProd ds := Nat.mul_le_mul h1 ih

theorem primeProd_gt_two_pow_mul_prodList (ds : List Nat) (hne : ds ≠ [])
    (hpos : ∀ d ∈ ds, 1 ≤ d) :
    2 ^ ds.length * prodList ds < primeProd ds := by
  cases ds with
  | nil => contradiction
  | cons d rest =>
    simp only [List.length_cons, Nat.pow_succ, prodList, primeProd]
    have hr_pos : 1 ≤ prodList rest :=
      prodList_pos rest (fun x hx => hpos x (List.mem_cons_of_mem d hx))
    have h2r_pos : 0 < 2 ^ rest.length * prodList rest :=
      Nat.mul_pos (two_pow_pos rest.length) hr_pos
    calc
      2 ^ rest.length * 2 * (d * prodList rest)
          = (2 * d) * (2 ^ rest.length * prodList rest) := by ac_rfl
      _ < (2 * d + 1) * (2 ^ rest.length * prodList rest) :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (2 * d)) h2r_pos
      _ ≤ (2 * d + 1) * primeProd rest :=
            Nat.mul_le_mul_left (2 * d + 1) (primeProd_ge_two_pow_mul_prodList rest)

/-- For `k ≥ 2`, `primeProd ds ≥ 2^k * prodList ds + 2`, so `m > 2^(k-1)`. -/
theorem primeProd_ge_plus_two (ds : List Nat) (hlen : 2 ≤ ds.length)
    (hpos : ∀ d ∈ ds, 1 ≤ d) :
    2 ^ ds.length * prodList ds + 2 ≤ primeProd ds := by
  cases ds with
  | nil => simp at hlen
  | cons d1 rest1 =>
    cases rest1 with
    | nil => simp at hlen
    | cons d2 rest2 =>
      simp only [List.length_cons, Nat.pow_succ, prodList, primeProd]
      have h1 : 1 ≤ d1 := hpos d1 (by simp)
      have h2 : 1 ≤ d2 := hpos d2 (by simp)
      have hr : 1 ≤ prodList rest2 :=
        prodList_pos rest2 (fun x hx => hpos x (by simp [hx]))
      have hge := primeProd_ge_two_pow_mul_prodList rest2
      have h2r : 1 ≤ 2 ^ rest2.length * prodList rest2 :=
        Nat.mul_pos (two_pow_pos rest2.length) hr
      have hstep : (2 * d1 + 1) * (2 * d2 + 1) = 4 * d1 * d2 + 2 * d1 + 2 * d2 + 1 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_one]
        simp [Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]
        omega
      have hmain : (2 * d1 * (2 * d2) + 2) * (2 ^ rest2.length * prodList rest2) ≤
          (2 * d1 + 1) * (2 * d2 + 1) * primeProd rest2 := by
        have hcoef : 2 * d1 * (2 * d2) + 2 ≤ (2 * d1 + 1) * (2 * d2 + 1) := by
          rw [hstep]
          have : 2 * d1 * (2 * d2) = 4 * d1 * d2 := by
            simp [Nat.mul_comm, Nat.mul_left_comm]
          omega
        exact Nat.mul_le_mul hcoef hge
      have hdist : (2 * d1 * (2 * d2) + 2) * (2 ^ rest2.length * prodList rest2) =
          2 ^ rest2.length * 2 * 2 * (d1 * (d2 * prodList rest2)) +
          2 * (2 ^ rest2.length * prodList rest2) := by
        rw [Nat.add_mul]
        congr 1
        ac_rfl
      have hassoc : (2 * d1 + 1) * ((2 * d2 + 1) * primeProd rest2) =
          (2 * d1 + 1) * (2 * d2 + 1) * primeProd rest2 := by
        rw [Nat.mul_assoc]
      omega

theorem m_gt_two_pow_k_sub_one (m : Nat) (ds : List Nat) (hlen : 2 ≤ ds.length)
    (hpos : ∀ d ∈ ds, 1 ≤ d)
    (heq : primeProd ds = 2 * m * prodList ds + 1) :
    2 ^ (ds.length - 1) < m := by
  have hge2 := primeProd_ge_plus_two ds hlen hpos
  rw [heq] at hge2
  have hlt : 2 ^ ds.length * prodList ds < 2 * m * prodList ds := by omega
  have hpow : 2 ^ ds.length = 2 * 2 ^ (ds.length - 1) := by
    cases hl : ds.length with
    | zero => omega
    | succ r => simp [Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at hlt
  have hcancel : (2 * prodList ds) * 2 ^ (ds.length - 1) < (2 * prodList ds) * m := by
    have h1 : (2 * prodList ds) * 2 ^ (ds.length - 1) = 2 * 2 ^ (ds.length - 1) * prodList ds := by
      ac_rfl
    have h2 : (2 * prodList ds) * m = 2 * m * prodList ds := by ac_rfl
    rw [h1, h2]
    exact hlt
  exact Nat.lt_of_mul_lt_mul_left hcancel

/-- Terminal linear identity: given `P * (2 * d + 1) = 2 * m * D * d + 1`,
    we have `2 * (m * D - P) * d = P - 1`. -/
theorem terminal_linear_identity (m D P d : Nat)
    (heq : P * (2 * d + 1) = 2 * m * D * d + 1) :
    2 * (m * D - P) * d = P - 1 := by
  have hexp : P * (2 * d + 1) = 2 * P * d + P := by
    rw [Nat.mul_add, Nat.mul_one]
    simp [Nat.mul_comm, Nat.mul_left_comm]
  have h1 : 2 * P * d + P = 2 * m * D * d + 1 := hexp.symm.trans heq
  have hsub : 2 * (m * D - P) * d = 2 * m * D * d - 2 * P * d := by
    calc
      2 * (m * D - P) * d = (2 * d) * (m * D - P) := by ac_rfl
      _ = (2 * d) * (m * D) - (2 * d) * P := Nat.mul_sub_left_distrib (2 * d) (m * D) P
      _ = 2 * m * D * d - 2 * P * d := by
        have hA : (2 * d) * (m * D) = 2 * m * D * d := by ac_rfl
        have hB : (2 * d) * P = 2 * P * d := by ac_rfl
        rw [hA, hB]
  omega

/-- General strict prefix bound for arbitrary `k`:
    for any prefix `(D, P)` with `2 ≤ P` and any non-empty suffix `ds`
    of positive halved totients satisfying `P * primeProd ds = 2 * m * D * prodList ds + 1`,
    we have `2 ^ (ds.length - 1) * P < m * D`. -/
theorem prefix_strict_bound (m D P : Nat) (ds : List Nat)
    (hP : 2 ≤ P) (hne : ds ≠ []) (hpos : ∀ d ∈ ds, 1 ≤ d)
    (heq : P * primeProd ds = 2 * m * D * prodList ds + 1) :
    2 ^ (ds.length - 1) * P < m * D := by
  have hgt := primeProd_gt_two_pow_mul_prodList ds hne hpos
  have hPgt : P * (2 ^ ds.length * prodList ds) + 1 < P * primeProd ds := by
    have hstep : P * (2 ^ ds.length * prodList ds + 1) ≤ P * primeProd ds :=
      Nat.mul_le_mul_left P hgt
    rw [Nat.mul_add, Nat.mul_one] at hstep
    omega
  rw [heq] at hPgt
  have hlt : P * (2 ^ ds.length * prodList ds) < 2 * m * D * prodList ds := by omega
  have hpow : 2 ^ ds.length = 2 * 2 ^ (ds.length - 1) := by
    cases hlen : ds.length with
    | zero =>
      cases ds with
      | nil => contradiction
      | cons _ _ => simp at hlen
    | succ r =>
      simp [Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at hlt
  have hcancel : (2 * prodList ds) * (2 ^ (ds.length - 1) * P) < (2 * prodList ds) * (m * D) := by
    have hl : (2 * prodList ds) * (2 ^ (ds.length - 1) * P) =
        P * (2 * 2 ^ (ds.length - 1) * prodList ds) := by ac_rfl
    have hr : (2 * prodList ds) * (m * D) = 2 * m * D * prodList ds := by ac_rfl
    rw [hl, hr]
    exact hlt
  exact Nat.lt_of_mul_lt_mul_left hcancel

/-- Monotonicity of `(2*d + 1) / d` in cross-multiplied integer form. -/
theorem ratio_dec (a b : Nat) (hab : a ≤ b) :
    (2 * b + 1) * a ≤ (2 * a + 1) * b := by
  have hl : (2 * b + 1) * a = 2 * a * b + a := by
    rw [Nat.add_mul, Nat.one_mul]; simp [Nat.mul_comm, Nat.mul_left_comm]
  have hr : (2 * a + 1) * b = 2 * a * b + b := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hl, hr]
  exact Nat.add_le_add_left hab (2 * a * b)

/-! ### 3. Theorem 2 — Complete `k = 3` Classification (`{561, 6601}`) -/

private theorem k3_d1_bound (m d1 d2 d3 : Nat)
    (_hd1 : 1 ≤ d1) (h12 : d1 < d2) (h23 : d2 < d3) (hm : 5 ≤ m)
    (heq : (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) = 2 * m * d1 * d2 * d3 + 1) :
    d1 ≤ 5 := by
  apply Nat.le_of_not_lt
  intro hgt
  have hd1_ge : 6 ≤ d1 := by omega
  have hr2 := ratio_dec (d1 + 1) d2 (by omega)
  have hr3 := ratio_dec (d1 + 2) d3 (by omega)
  have hlt : 2 * m * d1 * d2 * d3 < (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) := by omega
  have hstep1 : 10 * d1 * d2 * d3 < (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) := by
    have : 10 * d1 * d2 * d3 ≤ 2 * m * d1 * d2 * d3 := by
      have h2m : 10 ≤ 2 * m := by omega
      exact Nat.mul_le_mul_right d3 (Nat.mul_le_mul_right d2 (Nat.mul_le_mul_right d1 h2m))
    omega
  have hmul : 10 * d1 * (d1 + 1) * (d1 + 2) * (d2 * d3) <
      (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (d2 * d3) := by
    have hl : 10 * d1 * (d1 + 1) * (d1 + 2) * (d2 * d3) =
        (10 * d1 * d2 * d3) * ((d1 + 1) * (d1 + 2)) := by
      simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    have hprod_le : (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * ((d1 + 1) * (d1 + 2)) ≤
        (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (d2 * d3) := by
      have h23_le : ((2 * d2 + 1) * (d1 + 1)) * ((2 * d3 + 1) * (d1 + 2)) ≤
          ((2 * (d1 + 1) + 1) * d2) * ((2 * (d1 + 2) + 1) * d3) :=
        Nat.mul_le_mul hr2 hr3
      have h23_eq : (2 * (d1 + 1) + 1) = 2 * d1 + 3 := by omega
      have h25_eq : (2 * (d1 + 2) + 1) = 2 * d1 + 5 := by omega
      rw [h23_eq, h25_eq] at h23_le
      have hscale := Nat.mul_le_mul_left (2 * d1 + 1) h23_le
      calc
        (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * ((d1 + 1) * (d1 + 2))
            = (2 * d1 + 1) * (((2 * d2 + 1) * (d1 + 1)) * ((2 * d3 + 1) * (d1 + 2))) := by
              simp [Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ (2 * d1 + 1) * ((2 * d1 + 3) * d2 * ((2 * d1 + 5) * d3)) := hscale
        _ = (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (d2 * d3) := by ac_rfl
    have hpos_d12 : 0 < (d1 + 1) * (d1 + 2) := Nat.mul_pos (by omega) (by omega)
    rw [hl]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hstep1 hpos_d12) hprod_le
  have hbound : 10 * d1 * (d1 + 1) * (d1 + 2) < (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) :=
    Nat.lt_of_mul_lt_mul_right hmul
  -- By monotonicity of (2*d+1)/d for d1 ≥ 6:
  -- (2*d1+1)*(2*d1+3)*(2*d1+5)*(6*7*8) ≤ (13*15*17)*d1*(d1+1)*(d1+2) ≤ 10*(6*7*8)*d1*(d1+1)*(d1+2)
  have r1 : (2 * d1 + 1) * 6 ≤ 13 * d1 := ratio_dec 6 d1 (by omega)
  have r2 : (2 * d1 + 3) * 7 ≤ 15 * (d1 + 1) := by
    have := ratio_dec 7 (d1 + 1) (by omega)
    have h : 2 * (d1 + 1) + 1 = 2 * d1 + 3 := by omega
    rw [h] at this; exact this
  have r3 : (2 * d1 + 5) * 8 ≤ 17 * (d1 + 2) := by
    have := ratio_dec 8 (d1 + 2) (by omega)
    have h : 2 * (d1 + 2) + 1 = 2 * d1 + 5 := by omega
    rw [h] at this; exact this
  have rprod : ((2 * d1 + 1) * 6) * ((2 * d1 + 3) * 7) * ((2 * d1 + 5) * 8) ≤
      (13 * d1) * (15 * (d1 + 1)) * (17 * (d1 + 2)) :=
    Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3
  have hL_eq : ((2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5)) * 336 =
      ((2 * d1 + 1) * 6) * ((2 * d1 + 3) * 7) * ((2 * d1 + 5) * 8) := by
    have h := show 336 = 6 * 7 * 8 by decide
    rw [h]; ac_rfl
  have hM_eq : (13 * d1) * (15 * (d1 + 1)) * (17 * (d1 + 2)) =
      3315 * (d1 * (d1 + 1) * (d1 + 2)) := by
    have h := show 3315 = 13 * 15 * 17 by decide
    rw [h]; ac_rfl
  have hR_eq : 3360 * (d1 * (d1 + 1) * (d1 + 2)) =
      (10 * d1 * (d1 + 1) * (d1 + 2)) * 336 := by
    have h := show 3360 = 10 * 336 by decide
    rw [h]; ac_rfl
  have rscale : ((2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5)) * 336 ≤
      (10 * d1 * (d1 + 1) * (d1 + 2)) * 336 := by
    calc
      ((2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5)) * 336
          = ((2 * d1 + 1) * 6) * ((2 * d1 + 3) * 7) * ((2 * d1 + 5) * 8) := hL_eq
      _ ≤ (13 * d1) * (15 * (d1 + 1)) * (17 * (d1 + 2)) := rprod
      _ = 3315 * (d1 * (d1 + 1) * (d1 + 2)) := hM_eq
      _ ≤ 3360 * (d1 * (d1 + 1) * (d1 + 2)) := Nat.mul_le_mul_right _ (by decide)
      _ = (10 * d1 * (d1 + 1) * (d1 + 2)) * 336 := hR_eq
  have hle : (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) ≤ 10 * d1 * (d1 + 1) * (d1 + 2) :=
    Nat.le_of_mul_le_mul_right rscale (by decide)
  omega

private theorem k3_m_bound (m d1 d2 d3 : Nat)
    (hd1 : 1 ≤ d1) (h12 : d1 < d2) (h23 : d2 < d3)
    (heq : (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) = 2 * m * d1 * d2 * d3 + 1) :
    2 * m * d1 * (d1 + 1) * (d1 + 2) < (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) := by
  have hr2 := ratio_dec (d1 + 1) d2 (by omega)
  have hr3 := ratio_dec (d1 + 2) d3 (by omega)
  have hlt : 2 * m * d1 * d2 * d3 < (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) := by omega
  have hpos_d12 : 0 < (d1 + 1) * (d1 + 2) := Nat.mul_pos (by omega) (by omega)
  have hmul : 2 * m * d1 * (d1 + 1) * (d1 + 2) * (d2 * d3) <
      (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (d2 * d3) := by
    have hl : 2 * m * d1 * (d1 + 1) * (d1 + 2) * (d2 * d3) =
        (2 * m * d1 * d2 * d3) * ((d1 + 1) * (d1 + 2)) := by ac_rfl
    have h23_le : ((2 * d2 + 1) * (d1 + 1)) * ((2 * d3 + 1) * (d1 + 2)) ≤
        ((2 * (d1 + 1) + 1) * d2) * ((2 * (d1 + 2) + 1) * d3) :=
      Nat.mul_le_mul hr2 hr3
    have h23_eq : 2 * (d1 + 1) + 1 = 2 * d1 + 3 := by omega
    have h25_eq : 2 * (d1 + 2) + 1 = 2 * d1 + 5 := by omega
    rw [h23_eq, h25_eq] at h23_le
    have hprod_le : (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * ((d1 + 1) * (d1 + 2)) ≤
        (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (d2 * d3) := by
      calc
        (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * ((d1 + 1) * (d1 + 2))
            = (2 * d1 + 1) * (((2 * d2 + 1) * (d1 + 1)) * ((2 * d3 + 1) * (d1 + 2))) := by ac_rfl
        _ ≤ (2 * d1 + 1) * ((2 * d1 + 3) * d2 * ((2 * d1 + 5) * d3)) :=
              Nat.mul_le_mul_left (2 * d1 + 1) h23_le
        _ = (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (d2 * d3) := by ac_rfl
    rw [hl]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hpos_d12) hprod_le
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem k3_d2_ineq (m d1 d2 d3 : Nat)
    (h23 : d2 < d3)
    (heq : (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) = 2 * m * d1 * d2 * d3 + 1) :
    2 * m * d1 * d2 * (d2 + 1) < (2 * d1 + 1) * (2 * d2 + 1) * (2 * d2 + 3) := by
  have hr3 := ratio_dec (d2 + 1) d3 (by omega)
  have hlt : 2 * m * d1 * d2 * d3 < (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) := by omega
  have hpos : 0 < d2 + 1 := by omega
  have hmul : (2 * m * d1 * d2 * (d2 + 1)) * d3 <
      ((2 * d1 + 1) * (2 * d2 + 1) * (2 * d2 + 3)) * d3 := by
    have hl : (2 * m * d1 * d2 * (d2 + 1)) * d3 = (2 * m * d1 * d2 * d3) * (d2 + 1) := by ac_rfl
    have h23_eq : 2 * (d2 + 1) + 1 = 2 * d2 + 3 := by omega
    rw [h23_eq] at hr3
    have hprod_le : (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (d2 + 1) ≤
        ((2 * d1 + 1) * (2 * d2 + 1) * (2 * d2 + 3)) * d3 := by
      calc
        (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (d2 + 1)
            = ((2 * d1 + 1) * (2 * d2 + 1)) * ((2 * d3 + 1) * (d2 + 1)) := by ac_rfl
        _ ≤ ((2 * d1 + 1) * (2 * d2 + 1)) * ((2 * d2 + 3) * d3) :=
              Nat.mul_le_mul_left _ hr3
        _ = ((2 * d1 + 1) * (2 * d2 + 1) * (2 * d2 + 3)) * d3 := by ac_rfl
    rw [hl]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hpos) hprod_le
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem k3_d2_upper (m d1 d2 : Nat) (hd2 : 1 ≤ d2)
    (hpref : 2 * (2 * d1 + 1) < m * d1)
    (hineq : 2 * m * d1 * d2 * (d2 + 1) < (2 * d1 + 1) * (2 * d2 + 1) * (2 * d2 + 3)) :
    2 * (m * d1 - 2 * (2 * d1 + 1)) * d2 < 7 * (2 * d1 + 1) := by
  let p1 := 2 * d1 + 1
  let Δ := m * d1 - 2 * p1
  have hm_eq : m * d1 = 2 * p1 + Δ := by omega
  have hL : 2 * m * d1 * d2 * (d2 + 1) =
      4 * p1 * (d2 * d2) + 4 * p1 * d2 + 2 * Δ * (d2 * d2) + 2 * Δ * d2 := by
    have : 2 * m * d1 = 2 * (m * d1) := Nat.mul_assoc 2 m d1
    rw [this, hm_eq]
    calc
      2 * (2 * p1 + Δ) * d2 * (d2 + 1)
          = (4 * p1 + 2 * Δ) * (d2 * d2 + d2) := by
            have h1 : 2 * (2 * p1 + Δ) = 4 * p1 + 2 * Δ := by
              rw [Nat.mul_add]
              have h22 : 2 * (2 * p1) = 4 * p1 := by omega
              rw [h22]
            have h2 : d2 * (d2 + 1) = d2 * d2 + d2 := by rw [Nat.mul_add, Nat.mul_one]
            rw [Nat.mul_assoc, h1, h2]
      _ = 4 * p1 * (d2 * d2) + 4 * p1 * d2 + 2 * Δ * (d2 * d2) + 2 * Δ * d2 := by
            rw [Nat.add_mul]
            rw [Nat.mul_add (4 * p1) (d2 * d2) d2]
            rw [Nat.mul_add (2 * Δ) (d2 * d2) d2]
            omega
  have hR : p1 * (2 * d2 + 1) * (2 * d2 + 3) =
      4 * p1 * (d2 * d2) + 8 * p1 * d2 + 3 * p1 := by
    have h12 : (2 * d2 + 1) * (2 * d2 + 3) = 4 * (d2 * d2) + 8 * d2 + 3 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
      have a1 : 2 * d2 * (2 * d2) = 4 * (d2 * d2) := by ac_rfl
      have a2 : 2 * d2 * 3 = 6 * d2 := by ac_rfl
      rw [a1, a2]; omega
    rw [Nat.mul_assoc, h12, Nat.mul_add, Nat.mul_add]
    have b1 : p1 * (4 * (d2 * d2)) = 4 * p1 * (d2 * d2) := by ac_rfl
    have b2 : p1 * (8 * d2) = 8 * p1 * d2 := by ac_rfl
    have b3 : p1 * 3 = 3 * p1 := by ac_rfl
    rw [b1, b2, b3]
  change 2 * m * d1 * d2 * (d2 + 1) < p1 * (2 * d2 + 1) * (2 * d2 + 3) at hineq
  rw [hL, hR] at hineq
  have h1 : 2 * Δ * (d2 * d2) < 4 * p1 * d2 + 3 * p1 := by
    have h8 : 8 * p1 * d2 = 4 * p1 * d2 + 4 * p1 * d2 := by
      rw [show 8 * p1 = 4 * p1 + 4 * p1 by omega, Nat.add_mul]
    rw [h8] at hineq
    omega
  have h2 : 3 * p1 ≤ 3 * p1 * d2 := Nat.le_mul_of_pos_right (3 * p1) hd2
  have h3 : (2 * Δ * d2) * d2 < (7 * p1) * d2 := by
    have hl : (2 * Δ * d2) * d2 = 2 * Δ * (d2 * d2) := by ac_rfl
    have hr : (7 * p1) * d2 = 4 * p1 * d2 + 3 * p1 * d2 := by
      rw [show 7 * p1 = 4 * p1 + 3 * p1 by omega, Nat.add_mul]
    rw [hl, hr]; omega
  exact Nat.lt_of_mul_lt_mul_right h3

private def checkK3_d2 (d1 m d2 : Nat) : Bool :=
  let p1 := 2 * d1 + 1
  if !(2 * m * d1 * d2 * (d2 + 1) < p1 * (2 * d2 + 1) * (2 * d2 + 3)) then true
  else if Nat.gcd d1 d2 != 1 then true
  else
    let p2 := 2 * d2 + 1
    let dh := m * d1 * d2
    let prod := p1 * p2
    if dh ≤ prod then true
    else
      let diff := dh - prod
      let num := prod - 1
      if num % (2 * diff) != 0 then true
      else
        let d3 := num / (2 * diff)
        if d3 ≤ d2 || Nat.gcd d1 d3 != 1 || Nat.gcd d2 d3 != 1 then true
        else if !isPrimeBool p1 || !isPrimeBool p2 || !isPrimeBool (2 * d3 + 1) then true
        else (d1 == 1 && d2 == 5 && d3 == 8) || (d1 == 3 && d2 == 11 && d3 == 20)

private def checkK3_d2_range (d1 m start : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    let p1 := 2 * d1 + 1
    if !(2 * m * d1 * start * (start + 1) < p1 * (2 * start + 1) * (2 * start + 3)) then true
    else checkK3_d2 d1 m start && checkK3_d2_range d1 m (start + 1) fuel

private theorem k3_d2_ineq_mono (m d1 a b : Nat) (hab : a ≤ b)
    (hfail : (2 * d1 + 1) * (2 * a + 1) * (2 * a + 3) ≤ 2 * m * d1 * a * (a + 1)) :
    (2 * d1 + 1) * (2 * b + 1) * (2 * b + 3) ≤ 2 * m * d1 * b * (b + 1) := by
  have hr1 := ratio_dec a b hab
  have hr2 := ratio_dec (a + 1) (b + 1) (by omega)
  have hle : ((2 * b + 1) * a) * ((2 * (b + 1) + 1) * (a + 1)) ≤
      ((2 * a + 1) * b) * ((2 * (a + 1) + 1) * (b + 1)) :=
    Nat.mul_le_mul hr1 hr2
  have h1 : 2 * (b + 1) + 1 = 2 * b + 3 := by omega
  have h2 : 2 * (a + 1) + 1 = 2 * a + 3 := by omega
  rw [h1, h2] at hle
  have hscale := Nat.mul_le_mul_left (2 * d1 + 1) hle
  have hpos : 0 < a * (a + 1) := by
    by_cases ha : a = 0
    · subst ha; simp at hfail
    · exact Nat.mul_pos (by omega) (by omega)
  have hmul : ((2 * d1 + 1) * (2 * b + 1) * (2 * b + 3)) * (a * (a + 1)) ≤
      (2 * m * d1 * b * (b + 1)) * (a * (a + 1)) := by
    calc
      ((2 * d1 + 1) * (2 * b + 1) * (2 * b + 3)) * (a * (a + 1))
          = (2 * d1 + 1) * (((2 * b + 1) * a) * ((2 * b + 3) * (a + 1))) := by
            simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ (2 * d1 + 1) * ((2 * a + 1) * b * ((2 * a + 3) * (b + 1))) := hscale
      _ = ((2 * d1 + 1) * (2 * a + 1) * (2 * a + 3)) * (b * (b + 1)) := by
            simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ (2 * m * d1 * a * (a + 1)) * (b * (b + 1)) :=
            Nat.mul_le_mul_right _ hfail
      _ = (2 * m * d1 * b * (b + 1)) * (a * (a + 1)) := by
            simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hmul hpos

private theorem checkK3_d2_range_sound (d1 m start fuel d2 : Nat)
    (hcheck : checkK3_d2_range d1 m start fuel = true)
    (hge : start ≤ d2) (hlt : d2 < start + fuel)
    (hineq : 2 * m * d1 * d2 * (d2 + 1) < (2 * d1 + 1) * (2 * d2 + 1) * (2 * d2 + 3)) :
    checkK3_d2 d1 m d2 = true := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    unfold checkK3_d2_range at hcheck
    by_cases hcond : 2 * m * d1 * start * (start + 1) < (2 * d1 + 1) * (2 * start + 1) * (2 * start + 3)
    · have hb : (!(2 * m * d1 * start * (start + 1) < (2 * d1 + 1) * (2 * start + 1) * (2 * start + 3))) = false := by
        simp [hcond]
      simp only [hb] at hcheck
      have ⟨hhead, htail⟩ := (Bool.and_eq_true _ _).mp hcheck
      by_cases heq : d2 = start
      · subst heq; exact hhead
      · exact ih (start + 1) htail (by omega) (by omega)
    · exfalso
      have hmono := k3_d2_ineq_mono m d1 start d2 hge (by omega)
      omega

private def checkK3_d1m (d1 m : Nat) : Bool :=
  let p1 := 2 * d1 + 1
  if 2 * p1 < m * d1 then
    checkK3_d2_range d1 m (d1 + 1) (7 * p1 + 1)
  else true

private theorem k3_check_1_5 : checkK3_d1m 1 5 = true := by decide
private theorem k3_check_1_6 : checkK3_d1m 1 6 = true := by decide
private theorem k3_check_1_7 : checkK3_d1m 1 7 = true := by decide
private theorem k3_check_1_8 : checkK3_d1m 1 8 = true := by decide
private theorem k3_check_1_9 : checkK3_d1m 1 9 = true := by decide
private theorem k3_check_1_10 : checkK3_d1m 1 10 = true := by decide
private theorem k3_check_1_11 : checkK3_d1m 1 11 = true := by decide
private theorem k3_check_1_12 : checkK3_d1m 1 12 = true := by decide
private theorem k3_check_1_13 : checkK3_d1m 1 13 = true := by decide
private theorem k3_check_1_14 : checkK3_d1m 1 14 = true := by decide
private theorem k3_check_1_15 : checkK3_d1m 1 15 = true := by decide
private theorem k3_check_1_16 : checkK3_d1m 1 16 = true := by decide
private theorem k3_check_1_17 : checkK3_d1m 1 17 = true := by decide
private theorem k3_check_1_18 : checkK3_d1m 1 18 = true := by decide
private theorem k3_check_1_19 : checkK3_d1m 1 19 = true := by decide
private theorem k3_check_1_20 : checkK3_d1m 1 20 = true := by decide
private theorem k3_check_1_21 : checkK3_d1m 1 21 = true := by decide
private theorem k3_check_1_22 : checkK3_d1m 1 22 = true := by decide
private theorem k3_check_1_23 : checkK3_d1m 1 23 = true := by decide

private theorem k3_check_2_5 : checkK3_d1m 2 5 = true := by decide
private theorem k3_check_2_6 : checkK3_d1m 2 6 = true := by decide
private theorem k3_check_2_7 : checkK3_d1m 2 7 = true := by decide
private theorem k3_check_2_8 : checkK3_d1m 2 8 = true := by decide
private theorem k3_check_2_9 : checkK3_d1m 2 9 = true := by decide
private theorem k3_check_2_10 : checkK3_d1m 2 10 = true := by decide

private theorem k3_check_3_5 : checkK3_d1m 3 5 = true := by decide
private theorem k3_check_3_6 : checkK3_d1m 3 6 = true := by decide
private theorem k3_check_3_7 : checkK3_d1m 3 7 = true := by decide

private theorem k3_check_4_5 : checkK3_d1m 4 5 = true := by decide
private theorem k3_check_4_6 : checkK3_d1m 4 6 = true := by decide

private theorem k3_check_5_5 : checkK3_d1m 5 5 = true := by decide

private theorem checkK3_d1m_all (d1 m : Nat) (hd1 : 1 ≤ d1) (hd1_ub : d1 ≤ 5) (hm : 5 ≤ m)
    (hm_ub : 2 * m * d1 * (d1 + 1) * (d1 + 2) < (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5)) :
    checkK3_d1m d1 m = true := by
  have : d1 = 1 ∨ d1 = 2 ∨ d1 = 3 ∨ d1 = 4 ∨ d1 = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · have : m ≤ 8 := by omega
    -- Wait: for d1=1, 2*m*1*2*3 = 12*m < 3*5*7 = 105 => m <= 8
    have : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact k3_check_1_5
    · exact k3_check_1_6
    · exact k3_check_1_7
    · exact k3_check_1_8
  · have : m = 5 ∨ m = 6 := by omega
    rcases this with rfl | rfl
    · exact k3_check_2_5
    · exact k3_check_2_6
  · have : m = 5 := by omega
    subst this; exact k3_check_3_5
  · have : m = 5 := by omega
    subst this; exact k3_check_4_5
  · have : m = 5 := by omega
    subst this; exact k3_check_5_5

/-- **Theorem 2 (Complete `k = 3` Classification)**:
    The only minimally non-cyclic 3-factor Carmichael numbers are `561 = 3·11·17`
    (`d = (1, 5, 8)`) and `6601 = 7·23·41` (`d = (3, 11, 20)`). -/
theorem k3_carmichael_classification (d1 d2 d3 : Nat)
    (hd1 : 1 ≤ d1) (h12 : d1 < d2) (h23 : d2 < d3)
    (hg12 : Nat.gcd d1 d2 = 1) (hg13 : Nat.gcd d1 d3 = 1) (hg23 : Nat.gcd d2 d3 = 1)
    (hp1 : NatPrime (2 * d1 + 1)) (hp2 : NatPrime (2 * d2 + 1)) (hp3 : NatPrime (2 * d3 + 1))
    (hdvd : 2 * d1 * d2 * d3 ∣ (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) - 1) :
    (d1, d2, d3) = (1, 5, 8) ∨ (d1, d2, d3) = (3, 11, 20) := by
  rcases hdvd with ⟨m, hm_eq⟩
  have hprod_ge : 1 ≤ (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have heq : (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) = 2 * m * d1 * d2 * d3 + 1 := by
    have : 2 * d1 * d2 * d3 * m = 2 * m * d1 * d2 * d3 := by
      simp [Nat.mul_comm, Nat.mul_left_comm]
    omega
  have hm_gt : 4 < m := by
    have := m_gt_two_pow_k_sub_one m [d1, d2, d3] (by simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
      (by simpa [primeProd, prodList, Nat.mul_assoc] using heq)
    simpa using this
  have hm_ge : 5 ≤ m := by omega
  have hd1_ub := k3_d1_bound m d1 d2 d3 hd1 h12 h23 hm_ge heq
  have hm_ub := k3_m_bound m d1 d2 d3 hd1 h12 h23 heq
  have hpref : 2 * (2 * d1 + 1) < m * d1 := by
    have := prefix_strict_bound m d1 (2 * d1 + 1) [d2, d3] (by omega) (by simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega)
      (by simpa [primeProd, prodList, Nat.mul_assoc] using heq)
    simpa using this
  have hd2_ineq := k3_d2_ineq m d1 d2 d3 h23 heq
  have hd2_ub := k3_d2_upper m d1 d2 (by omega) hpref hd2_ineq
  have hcheck_d1m := checkK3_d1m_all d1 m hd1 hd1_ub hm_ge hm_ub
  unfold checkK3_d1m at hcheck_d1m
  simp only [hpref, ↓reduceIte] at hcheck_d1m
  have hd2_lt_fuel : d2 < (d1 + 1) + (7 * (2 * d1 + 1) + 1) := by
    have hΔ : 1 ≤ m * d1 - 2 * (2 * d1 + 1) := by omega
    have h1 : 2 * d2 ≤ 2 * (m * d1 - 2 * (2 * d1 + 1)) * d2 := by
      have := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right d2 hΔ)
      simpa [Nat.mul_assoc] using this
    omega
  have hcheck := checkK3_d2_range_sound d1 m (d1 + 1) (7 * (2 * d1 + 1) + 1) d2
    hcheck_d1m (by omega) hd2_lt_fuel hd2_ineq
  have hlin := terminal_linear_identity m (d1 * d2) ((2 * d1 + 1) * (2 * d2 + 1)) d3
    (by
      have : 2 * m * (d1 * d2) * d3 = 2 * m * d1 * d2 * d3 := by
        simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      rw [this]; exact heq)
  have hdh_gt : (2 * d1 + 1) * (2 * d2 + 1) < m * (d1 * d2) := by
    have := prefix_strict_bound m (d1 * d2) ((2 * d1 + 1) * (2 * d2 + 1)) [d3]
      (by have : 3 ≤ 2 * d1 + 1 := by omega
          have : 5 ≤ 2 * d2 + 1 := by omega
          exact Nat.le_trans (by decide : 2 ≤ 3 * 5) (Nat.mul_le_mul (by omega) (by omega)))
      (by simp)
      (by intro x hx; simp at hx; subst hx; omega)
      (by
        simp only [primeProd, prodList, Nat.mul_one]
        have : 2 * m * (d1 * d2) * d3 = 2 * m * d1 * d2 * d3 := by
          simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
        rw [this]; exact heq)
    simpa using this
  let diff := m * (d1 * d2) - (2 * d1 + 1) * (2 * d2 + 1)
  let num := (2 * d1 + 1) * (2 * d2 + 1) - 1
  have hdiff_pos : 0 < diff := by omega
  have hlin' : 2 * diff * d3 = num := by
    have : 2 * diff * d3 = 2 * (m * (d1 * d2) - (2 * d1 + 1) * (2 * d2 + 1)) * d3 := rfl
    rw [this]; exact hlin
  have hmod0 : num % (2 * diff) = 0 := by
    rw [← hlin']; exact Nat.mul_mod_right (2 * diff) d3
  have hd3_eq : num / (2 * diff) = d3 := by
    rw [← hlin']; exact Nat.mul_div_right d3 (by omega)
  have hprime_bool : ∀ p, NatPrime p → isPrimeBool p = true := by
    intro p hp
    unfold isPrimeBool
    have h2 : (decide (2 ≤ p)) = true := decide_eq_true hp.1
    rw [h2, Bool.true_and]
    have hloop : ∀ d fuel, 2 ≤ d → hasNoFactor p d fuel = true := by
      intro d fuel
      induction fuel generalizing d with
      | zero => intro _; rfl
      | succ fuel ih =>
        intro hd2
        unfold hasNoFactor
        by_cases hdd : d * d ≤ p
        · simp only [hdd, ↓reduceIte]
          have hndvd : p % d ≠ 0 := by
            intro h0
            have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h0
            rcases hp.2 d hdvd with h1 | hdp
            · omega
            · subst hdp
              have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd2
              omega
          have hbmod : (p % d == 0) = false := by
            cases hb : (p % d == 0)
            · rfl
            · exfalso; exact hndvd (beq_iff_eq.mp hb)
          rw [hbmod]
          exact ih (d + 1) (by omega)
        · simp only [hdd, ↓reduceIte]
    exact hloop 2 p (by decide)
  unfold checkK3_d2 at hcheck
  have hb_dh : ¬(m * d1 * d2 ≤ (2 * d1 + 1) * (2 * d2 + 1)) := by
    have : m * d1 * d2 = m * (d1 * d2) := Nat.mul_assoc m d1 d2
    omega
  have hb_mod : (num % (2 * diff) != 0) = false := by simp [hmod0]
  have hb_g12 : (Nat.gcd d1 d2 != 1) = false := by simp [hg12]
  have hb_d3 : (d3 ≤ d2 || Nat.gcd d1 d3 != 1 || Nat.gcd d2 d3 != 1) = false := by
    simp [show ¬(d3 ≤ d2) by omega, hg13, hg23]
  have hb_pr : (!isPrimeBool (2 * d1 + 1) || !isPrimeBool (2 * d2 + 1) || !isPrimeBool (2 * d3 + 1)) = false := by
    simp [hprime_bool _ hp1, hprime_bool _ hp2, hprime_bool _ hp3]
  simp only [hd2_ineq, ↓reduceIte, hb_g12, Bool.false_eq_true,
    show ¬(m * d1 * d2 ≤ (2 * d1 + 1) * (2 * d2 + 1)) from hb_dh,
    show m * d1 * d2 - (2 * d1 + 1) * (2 * d2 + 1) = diff by
      simp [diff, Nat.mul_assoc],
    show (2 * d1 + 1) * (2 * d2 + 1) - 1 = num from rfl,
    hb_mod, hd3_eq, hb_d3, hb_pr] at hcheck
  rcases (Bool.or_eq_true _ _).mp hcheck with h1 | h2
  · have ⟨h12b, h3b⟩ := (Bool.and_eq_true _ _).mp h1
    have ⟨h1b, h2b⟩ := (Bool.and_eq_true _ _).mp h12b
    left
    have hd1_eq : d1 = 1 := beq_iff_eq.mp h1b
    have hd2_eq : d2 = 5 := beq_iff_eq.mp h2b
    have hd3_eq' : d3 = 8 := beq_iff_eq.mp h3b
    rw [hd1_eq, hd2_eq, hd3_eq']
  · have ⟨h12b, h3b⟩ := (Bool.and_eq_true _ _).mp h2
    have ⟨h1b, h2b⟩ := (Bool.and_eq_true _ _).mp h12b
    right
    have hd1_eq : d1 = 3 := beq_iff_eq.mp h1b
    have hd2_eq : d2 = 11 := beq_iff_eq.mp h2b
    have hd3_eq' : d3 = 20 := beq_iff_eq.mp h3b
    rw [hd1_eq, hd2_eq, hd3_eq']

theorem witness_561 :
    NatPrime 3 ∧ NatPrime 11 ∧ NatPrime 17 ∧
    Nat.gcd 1 5 = 1 ∧ Nat.gcd 1 8 = 1 ∧ Nat.gcd 5 8 = 1 ∧
    (2 * 1 * 5 * 8) ∣ (3 * 11 * 17 - 1) := by
  refine ⟨isPrimeBool_sound 3 (by decide), isPrimeBool_sound 11 (by decide),
    isPrimeBool_sound 17 (by decide), by decide, by decide, by decide, by decide⟩

theorem witness_6601 :
    NatPrime 7 ∧ NatPrime 23 ∧ NatPrime 41 ∧
    Nat.gcd 3 11 = 1 ∧ Nat.gcd 3 20 = 1 ∧ Nat.gcd 11 20 = 1 ∧
    (2 * 3 * 11 * 20) ∣ (7 * 23 * 41 - 1) := by
  refine ⟨isPrimeBool_sound 7 (by decide), isPrimeBool_sound 23 (by decide),
    isPrimeBool_sound 41 (by decide), by decide, by decide, by decide, by decide⟩

/-! ### 4. Theorem 3 — Complete `k = 4` Primality-Free Emptiness -/

private theorem k4_d1_bound (m d1 d2 d3 d4 : Nat)
    (_hd1 : 1 ≤ d1) (h12 : d1 < d2) (h23 : d2 < d3) (h34 : d3 < d4) (hm : 9 ≤ m)
    (heq : (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) =
      2 * m * d1 * d2 * d3 * d4 + 1) :
    d1 ≤ 15 := by
  apply Nat.le_of_not_lt
  intro hgt
  have hd1_ge : 16 ≤ d1 := by omega
  have hr2 := ratio_dec (d1 + 1) d2 (by omega)
  have hr3 := ratio_dec (d1 + 2) d3 (by omega)
  have hr4 := ratio_dec (d1 + 3) d4 (by omega)
  have hlt : 18 * d1 * d2 * d3 * d4 <
      (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) := by
    have : 18 * d1 * d2 * d3 * d4 ≤ 2 * m * d1 * d2 * d3 * d4 := by
      have h2m : 18 ≤ 2 * m := by omega
      exact Nat.mul_le_mul_right d4 (Nat.mul_le_mul_right d3
        (Nat.mul_le_mul_right d2 (Nat.mul_le_mul_right d1 h2m)))
    omega
  have hpos : 0 < (d1 + 1) * (d1 + 2) * (d1 + 3) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hmul : 18 * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3) * (d2 * d3 * d4) <
      (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7) * (d2 * d3 * d4) := by
    have hl : 18 * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3) * (d2 * d3 * d4) =
        (18 * d1 * d2 * d3 * d4) * ((d1 + 1) * (d1 + 2) * (d1 + 3)) := by
      simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    have h234 : ((2 * d2 + 1) * (d1 + 1)) * ((2 * d3 + 1) * (d1 + 2)) * ((2 * d4 + 1) * (d1 + 3)) ≤
        ((2 * (d1 + 1) + 1) * d2) * ((2 * (d1 + 2) + 1) * d3) * ((2 * (d1 + 3) + 1) * d4) :=
      Nat.mul_le_mul (Nat.mul_le_mul hr2 hr3) hr4
    have h3 : 2 * (d1 + 1) + 1 = 2 * d1 + 3 := by omega
    have h5 : 2 * (d1 + 2) + 1 = 2 * d1 + 5 := by omega
    have h7 : 2 * (d1 + 3) + 1 = 2 * d1 + 7 := by omega
    rw [h3, h5, h7] at h234
    have hprod_le :
        (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) *
          ((d1 + 1) * (d1 + 2) * (d1 + 3)) ≤
        (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7) * (d2 * d3 * d4) := by
      calc
        (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) *
            ((d1 + 1) * (d1 + 2) * (d1 + 3))
            = (2 * d1 + 1) * (((2 * d2 + 1) * (d1 + 1)) * ((2 * d3 + 1) * (d1 + 2)) *
                ((2 * d4 + 1) * (d1 + 3))) := by
              simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
        _ ≤ (2 * d1 + 1) * ((2 * d1 + 3) * d2 * ((2 * d1 + 5) * d3) * ((2 * d1 + 7) * d4)) :=
              Nat.mul_le_mul_left (2 * d1 + 1) h234
        _ = (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7) * (d2 * d3 * d4) := by
              simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    rw [hl]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hpos) hprod_le
  have hbound : 18 * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3) <
      (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7) :=
    Nat.lt_of_mul_lt_mul_right hmul
  -- By monotonicity of (2*d+1)/d for d1 ≥ 16:
  -- 16*17*18*19 = 93024, 33*35*37*39 = 1666665 ≤ 1674432 = 18 * 93024
  have r1 : (2 * d1 + 1) * 16 ≤ 33 * d1 := ratio_dec 16 d1 (by omega)
  have r2 : (2 * d1 + 3) * 17 ≤ 35 * (d1 + 1) := by
    have := ratio_dec 17 (d1 + 1) (by omega)
    have h : 2 * (d1 + 1) + 1 = 2 * d1 + 3 := by omega
    rw [h] at this; exact this
  have r3 : (2 * d1 + 5) * 18 ≤ 37 * (d1 + 2) := by
    have := ratio_dec 18 (d1 + 2) (by omega)
    have h : 2 * (d1 + 2) + 1 = 2 * d1 + 5 := by omega
    rw [h] at this; exact this
  have r4 : (2 * d1 + 7) * 19 ≤ 39 * (d1 + 3) := by
    have := ratio_dec 19 (d1 + 3) (by omega)
    have h : 2 * (d1 + 3) + 1 = 2 * d1 + 7 := by omega
    rw [h] at this; exact this
  have rprod :
      ((2 * d1 + 1) * 16) * ((2 * d1 + 3) * 17) * ((2 * d1 + 5) * 18) * ((2 * d1 + 7) * 19) ≤
      (33 * d1) * (35 * (d1 + 1)) * (37 * (d1 + 2)) * (39 * (d1 + 3)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3) r4
  have hL_eq :
      ((2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7)) * 93024 =
      ((2 * d1 + 1) * 16) * ((2 * d1 + 3) * 17) * ((2 * d1 + 5) * 18) * ((2 * d1 + 7) * 19) := by
    have h := show 93024 = 16 * 17 * 18 * 19 by decide
    rw [h]; ac_rfl
  have hM_eq :
      (33 * d1) * (35 * (d1 + 1)) * (37 * (d1 + 2)) * (39 * (d1 + 3)) =
      1666665 * (d1 * (d1 + 1) * (d1 + 2) * (d1 + 3)) := by
    have h := show 1666665 = 33 * 35 * 37 * 39 by decide
    rw [h]; ac_rfl
  have hR_eq :
      1674432 * (d1 * (d1 + 1) * (d1 + 2) * (d1 + 3)) =
      (18 * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3)) * 93024 := by
    have h := show 1674432 = 18 * 93024 by decide
    rw [h]; ac_rfl
  have rscale :
      ((2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7)) * 93024 ≤
      (18 * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3)) * 93024 := by
    calc
      ((2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7)) * 93024
          = ((2 * d1 + 1) * 16) * ((2 * d1 + 3) * 17) * ((2 * d1 + 5) * 18) *
              ((2 * d1 + 7) * 19) := hL_eq
      _ ≤ (33 * d1) * (35 * (d1 + 1)) * (37 * (d1 + 2)) * (39 * (d1 + 3)) := rprod
      _ = 1666665 * (d1 * (d1 + 1) * (d1 + 2) * (d1 + 3)) := hM_eq
      _ ≤ 1674432 * (d1 * (d1 + 1) * (d1 + 2) * (d1 + 3)) := Nat.mul_le_mul_right _ (by decide)
      _ = (18 * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3)) * 93024 := hR_eq
  have hle : (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7) ≤
      18 * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3) :=
    Nat.le_of_mul_le_mul_right rscale (by decide)
  omega

private theorem k4_m_bound (m d1 d2 d3 d4 : Nat)
    (hd1 : 1 ≤ d1) (h12 : d1 < d2) (h23 : d2 < d3) (h34 : d3 < d4)
    (heq : (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) =
      2 * m * d1 * d2 * d3 * d4 + 1) :
    2 * m * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3) <
      (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7) := by
  have hr2 := ratio_dec (d1 + 1) d2 (by omega)
  have hr3 := ratio_dec (d1 + 2) d3 (by omega)
  have hr4 := ratio_dec (d1 + 3) d4 (by omega)
  have hlt : 2 * m * d1 * d2 * d3 * d4 <
      (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) := by omega
  have hpos : 0 < (d1 + 1) * (d1 + 2) * (d1 + 3) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h234 : ((2 * d2 + 1) * (d1 + 1)) * ((2 * d3 + 1) * (d1 + 2)) * ((2 * d4 + 1) * (d1 + 3)) ≤
      ((2 * (d1 + 1) + 1) * d2) * ((2 * (d1 + 2) + 1) * d3) * ((2 * (d1 + 3) + 1) * d4) :=
    Nat.mul_le_mul (Nat.mul_le_mul hr2 hr3) hr4
  have h3 : 2 * (d1 + 1) + 1 = 2 * d1 + 3 := by omega
  have h5 : 2 * (d1 + 2) + 1 = 2 * d1 + 5 := by omega
  have h7 : 2 * (d1 + 3) + 1 = 2 * d1 + 7 := by omega
  rw [h3, h5, h7] at h234
  have hmul : 2 * m * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3) * (d2 * d3 * d4) <
      (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7) * (d2 * d3 * d4) := by
    have hl : 2 * m * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3) * (d2 * d3 * d4) =
        (2 * m * d1 * d2 * d3 * d4) * ((d1 + 1) * (d1 + 2) * (d1 + 3)) := by ac_rfl
    have hprod_le :
        (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) *
          ((d1 + 1) * (d1 + 2) * (d1 + 3)) ≤
        (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7) * (d2 * d3 * d4) := by
      calc
        (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) *
            ((d1 + 1) * (d1 + 2) * (d1 + 3))
            = (2 * d1 + 1) * (((2 * d2 + 1) * (d1 + 1)) * ((2 * d3 + 1) * (d1 + 2)) *
                ((2 * d4 + 1) * (d1 + 3))) := by ac_rfl
        _ ≤ (2 * d1 + 1) * ((2 * d1 + 3) * d2 * ((2 * d1 + 5) * d3) * ((2 * d1 + 7) * d4)) :=
              Nat.mul_le_mul_left (2 * d1 + 1) h234
        _ = (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7) * (d2 * d3 * d4) := by ac_rfl
    rw [hl]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hpos) hprod_le
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem k4_d2_ineq (m d1 d2 d3 d4 : Nat)
    (h23 : d2 < d3) (h34 : d3 < d4)
    (heq : (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) =
      2 * m * d1 * d2 * d3 * d4 + 1) :
    2 * m * d1 * d2 * (d2 + 1) * (d2 + 2) <
      (2 * d1 + 1) * (2 * d2 + 1) * (2 * d2 + 3) * (2 * d2 + 5) := by
  have hr3 := ratio_dec (d2 + 1) d3 (by omega)
  have hr4 := ratio_dec (d2 + 2) d4 (by omega)
  have hlt : 2 * m * d1 * d2 * d3 * d4 <
      (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) := by omega
  have hpos : 0 < (d2 + 1) * (d2 + 2) := Nat.mul_pos (by omega) (by omega)
  have h34_le : ((2 * d3 + 1) * (d2 + 1)) * ((2 * d4 + 1) * (d2 + 2)) ≤
      ((2 * (d2 + 1) + 1) * d3) * ((2 * (d2 + 2) + 1) * d4) :=
    Nat.mul_le_mul hr3 hr4
  have h3 : 2 * (d2 + 1) + 1 = 2 * d2 + 3 := by omega
  have h5 : 2 * (d2 + 2) + 1 = 2 * d2 + 5 := by omega
  rw [h3, h5] at h34_le
  have hmul : 2 * m * d1 * d2 * (d2 + 1) * (d2 + 2) * (d3 * d4) <
      (2 * d1 + 1) * (2 * d2 + 1) * (2 * d2 + 3) * (2 * d2 + 5) * (d3 * d4) := by
    have hl : 2 * m * d1 * d2 * (d2 + 1) * (d2 + 2) * (d3 * d4) =
        (2 * m * d1 * d2 * d3 * d4) * ((d2 + 1) * (d2 + 2)) := by ac_rfl
    have hprod_le :
        (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) * ((d2 + 1) * (d2 + 2)) ≤
        (2 * d1 + 1) * (2 * d2 + 1) * (2 * d2 + 3) * (2 * d2 + 5) * (d3 * d4) := by
      calc
        (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) * ((d2 + 1) * (d2 + 2))
            = ((2 * d1 + 1) * (2 * d2 + 1)) *
                (((2 * d3 + 1) * (d2 + 1)) * ((2 * d4 + 1) * (d2 + 2))) := by ac_rfl
        _ ≤ ((2 * d1 + 1) * (2 * d2 + 1)) * ((2 * d2 + 3) * d3 * ((2 * d2 + 5) * d4)) :=
              Nat.mul_le_mul_left _ h34_le
        _ = (2 * d1 + 1) * (2 * d2 + 1) * (2 * d2 + 3) * (2 * d2 + 5) * (d3 * d4) := by ac_rfl
    rw [hl]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hpos) hprod_le
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem k4_d2_upper (m d1 d2 : Nat) (hd2 : 1 ≤ d2)
    (hpref : 4 * (2 * d1 + 1) < m * d1)
    (hineq : 2 * m * d1 * d2 * (d2 + 1) * (d2 + 2) <
      (2 * d1 + 1) * (2 * d2 + 1) * (2 * d2 + 3) * (2 * d2 + 5)) :
    2 * (m * d1 - 4 * (2 * d1 + 1)) * d2 < 57 * (2 * d1 + 1) := by
  let p1 := 2 * d1 + 1
  let Δ := m * d1 - 4 * p1
  have hm_eq : m * d1 = 4 * p1 + Δ := by omega
  have h123 : d2 * (d2 + 1) * (d2 + 2) = d2 * d2 * d2 + 3 * (d2 * d2) + 2 * d2 := by
    have a : d2 * (d2 + 1) = d2 * d2 + d2 := by rw [Nat.mul_add, Nat.mul_one]
    rw [a, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have hL : 2 * m * d1 * d2 * (d2 + 1) * (d2 + 2) =
      8 * p1 * (d2 * d2 * d2) + 24 * p1 * (d2 * d2) + 16 * p1 * d2 +
      2 * Δ * (d2 * d2 * d2) + 6 * Δ * (d2 * d2) + 4 * Δ * d2 := by
    have ha : 2 * m * d1 * d2 * (d2 + 1) * (d2 + 2) = (2 * (m * d1)) * (d2 * (d2 + 1) * (d2 + 2)) := by ac_rfl
    have hb : 2 * (m * d1) = 8 * p1 + 2 * Δ := by
      rw [hm_eq, Nat.mul_add]
      have h24 : 2 * (4 * p1) = 8 * p1 := by omega
      rw [h24]
    rw [ha, hb, h123]
    rw [Nat.add_mul (8 * p1) (2 * Δ)]
    rw [Nat.mul_add (8 * p1), Nat.mul_add (8 * p1)]
    rw [Nat.mul_add (2 * Δ), Nat.mul_add (2 * Δ)]
    have c1 : (8 * p1) * (3 * (d2 * d2)) = 24 * p1 * (d2 * d2) := by
      have : (8 * p1) * 3 = 24 * p1 := by omega
      calc (8 * p1) * (3 * (d2 * d2)) = ((8 * p1) * 3) * (d2 * d2) := by ac_rfl
        _ = 24 * p1 * (d2 * d2) := by rw [this]
    have c2 : (8 * p1) * (2 * d2) = 16 * p1 * d2 := by
      have : (8 * p1) * 2 = 16 * p1 := by omega
      calc (8 * p1) * (2 * d2) = ((8 * p1) * 2) * d2 := by ac_rfl
        _ = 16 * p1 * d2 := by rw [this]
    have c3 : (2 * Δ) * (3 * (d2 * d2)) = 6 * Δ * (d2 * d2) := by
      have : (2 * Δ) * 3 = 6 * Δ := by omega
      calc (2 * Δ) * (3 * (d2 * d2)) = ((2 * Δ) * 3) * (d2 * d2) := by ac_rfl
        _ = 6 * Δ * (d2 * d2) := by rw [this]
    have c4 : (2 * Δ) * (2 * d2) = 4 * Δ * d2 := by
      have : (2 * Δ) * 2 = 4 * Δ := by omega
      calc (2 * Δ) * (2 * d2) = ((2 * Δ) * 2) * d2 := by ac_rfl
        _ = 4 * Δ * d2 := by rw [this]
    rw [c1, c2, c3, c4]; omega
  have hR : p1 * (2 * d2 + 1) * (2 * d2 + 3) * (2 * d2 + 5) =
      8 * p1 * (d2 * d2 * d2) + 36 * p1 * (d2 * d2) + 46 * p1 * d2 + 15 * p1 := by
    have h12 : (2 * d2 + 1) * (2 * d2 + 3) = 4 * (d2 * d2) + 8 * d2 + 3 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
      have a1 : 2 * d2 * (2 * d2) = 4 * (d2 * d2) := by ac_rfl
      have a2 : 2 * d2 * 3 = 6 * d2 := by ac_rfl
      rw [a1, a2]; omega
    have h123' : (2 * d2 + 1) * (2 * d2 + 3) * (2 * d2 + 5) =
        8 * (d2 * d2 * d2) + 36 * (d2 * d2) + 46 * d2 + 15 := by
      rw [h12, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have b1 : 4 * (d2 * d2) * (2 * d2) = 8 * (d2 * d2 * d2) := by ac_rfl
      have b2 : 4 * (d2 * d2) * 5 = 20 * (d2 * d2) := by ac_rfl
      have b3 : 8 * d2 * (2 * d2) = 16 * (d2 * d2) := by ac_rfl
      have b4 : 8 * d2 * 5 = 40 * d2 := by ac_rfl
      have b5 : 3 * (2 * d2) = 6 * d2 := by ac_rfl
      rw [b1, b2, b3, b4, b5]; omega
    have ha : p1 * (2 * d2 + 1) * (2 * d2 + 3) * (2 * d2 + 5) =
        p1 * ((2 * d2 + 1) * (2 * d2 + 3) * (2 * d2 + 5)) := by ac_rfl
    rw [ha, h123', Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have c1 : p1 * (8 * (d2 * d2 * d2)) = 8 * p1 * (d2 * d2 * d2) := by ac_rfl
    have c2 : p1 * (36 * (d2 * d2)) = 36 * p1 * (d2 * d2) := by ac_rfl
    have c3 : p1 * (46 * d2) = 46 * p1 * d2 := by ac_rfl
    have c4 : p1 * 15 = 15 * p1 := by ac_rfl
    rw [c1, c2, c3, c4]
  change 2 * m * d1 * d2 * (d2 + 1) * (d2 + 2) < p1 * (2 * d2 + 1) * (2 * d2 + 3) * (2 * d2 + 5) at hineq
  rw [hL, hR] at hineq
  have h1 : 2 * Δ * (d2 * d2 * d2) < 12 * p1 * (d2 * d2) + 30 * p1 * d2 + 15 * p1 := by
    have h36 : 36 * p1 * (d2 * d2) = 24 * p1 * (d2 * d2) + 12 * p1 * (d2 * d2) := by
      rw [show 36 * p1 = 24 * p1 + 12 * p1 by omega, Nat.add_mul]
    have h46 : 46 * p1 * d2 = 16 * p1 * d2 + 30 * p1 * d2 := by
      rw [show 46 * p1 = 16 * p1 + 30 * p1 by omega, Nat.add_mul]
    rw [h36, h46] at hineq
    omega
  have h2 : p1 * d2 ≤ p1 * (d2 * d2) := Nat.mul_le_mul_left p1 (Nat.le_mul_of_pos_right d2 hd2)
  have h3 : p1 ≤ p1 * (d2 * d2) :=
    Nat.le_trans (by simp) (Nat.mul_le_mul_left p1 (Nat.mul_le_mul hd2 hd2))
  have h2' : 30 * p1 * d2 ≤ 30 * p1 * (d2 * d2) := by
    have := Nat.mul_le_mul_left 30 h2
    simpa [Nat.mul_assoc] using this
  have h3' : 15 * p1 ≤ 15 * p1 * (d2 * d2) := by
    have := Nat.mul_le_mul_left 15 h3
    simpa [Nat.mul_assoc] using this
  have h4 : (2 * Δ * d2) * (d2 * d2) < (57 * p1) * (d2 * d2) := by
    have hl : (2 * Δ * d2) * (d2 * d2) = 2 * Δ * (d2 * d2 * d2) := by ac_rfl
    have hr : (57 * p1) * (d2 * d2) = 12 * p1 * (d2 * d2) + 30 * p1 * (d2 * d2) + 15 * p1 * (d2 * d2) := by
      have : 57 * p1 = 12 * p1 + 30 * p1 + 15 * p1 := by omega
      rw [this, Nat.add_mul, Nat.add_mul]
    rw [hl, hr]; omega
  exact Nat.lt_of_mul_lt_mul_right h4

private theorem k4_d2_ineq_mono (m d1 a b : Nat) (hab : a ≤ b)
    (hfail : (2 * d1 + 1) * (2 * a + 1) * (2 * a + 3) * (2 * a + 5) ≤
      2 * m * d1 * a * (a + 1) * (a + 2)) :
    (2 * d1 + 1) * (2 * b + 1) * (2 * b + 3) * (2 * b + 5) ≤
      2 * m * d1 * b * (b + 1) * (b + 2) := by
  have hr1 := ratio_dec a b hab
  have hr2 := ratio_dec (a + 1) (b + 1) (by omega)
  have hr3 := ratio_dec (a + 2) (b + 2) (by omega)
  have hle : ((2 * b + 1) * a) * ((2 * (b + 1) + 1) * (a + 1)) * ((2 * (b + 2) + 1) * (a + 2)) ≤
      ((2 * a + 1) * b) * ((2 * (a + 1) + 1) * (b + 1)) * ((2 * (a + 2) + 1) * (b + 2)) :=
    Nat.mul_le_mul (Nat.mul_le_mul hr1 hr2) hr3
  have h1 : 2 * (b + 1) + 1 = 2 * b + 3 := by omega
  have h2 : 2 * (b + 2) + 1 = 2 * b + 5 := by omega
  have h3 : 2 * (a + 1) + 1 = 2 * a + 3 := by omega
  have h4 : 2 * (a + 2) + 1 = 2 * a + 5 := by omega
  rw [h1, h2, h3, h4] at hle
  have hscale := Nat.mul_le_mul_left (2 * d1 + 1) hle
  have hpos : 0 < a * (a + 1) * (a + 2) := by
    by_cases ha : a = 0
    · subst ha; simp at hfail
    · exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hmul :
      ((2 * d1 + 1) * (2 * b + 1) * (2 * b + 3) * (2 * b + 5)) * (a * (a + 1) * (a + 2)) ≤
      (2 * m * d1 * b * (b + 1) * (b + 2)) * (a * (a + 1) * (a + 2)) := by
    calc
      ((2 * d1 + 1) * (2 * b + 1) * (2 * b + 3) * (2 * b + 5)) * (a * (a + 1) * (a + 2))
          = (2 * d1 + 1) * (((2 * b + 1) * a) * ((2 * b + 3) * (a + 1)) *
              ((2 * b + 5) * (a + 2))) := by ac_rfl
      _ ≤ (2 * d1 + 1) * ((2 * a + 1) * b * ((2 * a + 3) * (b + 1)) *
              ((2 * a + 5) * (b + 2))) := hscale
      _ = ((2 * d1 + 1) * (2 * a + 1) * (2 * a + 3) * (2 * a + 5)) *
              (b * (b + 1) * (b + 2)) := by ac_rfl
      _ ≤ (2 * m * d1 * a * (a + 1) * (a + 2)) * (b * (b + 1) * (b + 2)) :=
            Nat.mul_le_mul_right _ hfail
      _ = (2 * m * d1 * b * (b + 1) * (b + 2)) * (a * (a + 1) * (a + 2)) := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hmul hpos

private theorem k4_d3_ineq (m d12 p12 d3 d4 : Nat)
    (h34 : d3 < d4)
    (heq : p12 * (2 * d3 + 1) * (2 * d4 + 1) = 2 * m * d12 * d3 * d4 + 1) :
    2 * m * d12 * d3 * (d3 + 1) < p12 * (2 * d3 + 1) * (2 * d3 + 3) := by
  have hr4 := ratio_dec (d3 + 1) d4 (by omega)
  have hlt : 2 * m * d12 * d3 * d4 < p12 * (2 * d3 + 1) * (2 * d4 + 1) := by omega
  have hpos : 0 < d3 + 1 := by omega
  have hmul : (2 * m * d12 * d3 * (d3 + 1)) * d4 <
      (p12 * (2 * d3 + 1) * (2 * d3 + 3)) * d4 := by
    have hl : (2 * m * d12 * d3 * (d3 + 1)) * d4 = (2 * m * d12 * d3 * d4) * (d3 + 1) := by ac_rfl
    have h23_eq : 2 * (d3 + 1) + 1 = 2 * d3 + 3 := by omega
    rw [h23_eq] at hr4
    have hprod_le : p12 * (2 * d3 + 1) * (2 * d4 + 1) * (d3 + 1) ≤
        (p12 * (2 * d3 + 1) * (2 * d3 + 3)) * d4 := by
      calc
        p12 * (2 * d3 + 1) * (2 * d4 + 1) * (d3 + 1)
            = (p12 * (2 * d3 + 1)) * ((2 * d4 + 1) * (d3 + 1)) := by ac_rfl
        _ ≤ (p12 * (2 * d3 + 1)) * ((2 * d3 + 3) * d4) := Nat.mul_le_mul_left _ hr4
        _ = (p12 * (2 * d3 + 1) * (2 * d3 + 3)) * d4 := by ac_rfl
    rw [hl]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hpos) hprod_le
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem k4_d3_upper (m d12 p12 d3 : Nat) (hd3 : 1 ≤ d3)
    (hpref : 2 * p12 < m * d12)
    (hineq : 2 * m * d12 * d3 * (d3 + 1) < p12 * (2 * d3 + 1) * (2 * d3 + 3)) :
    2 * (m * d12 - 2 * p12) * d3 < 7 * p12 := by
  let Δ := m * d12 - 2 * p12
  have hm_eq : m * d12 = 2 * p12 + Δ := by omega
  have hL : 2 * m * d12 * d3 * (d3 + 1) =
      4 * p12 * (d3 * d3) + 4 * p12 * d3 + 2 * Δ * (d3 * d3) + 2 * Δ * d3 := by
    have : 2 * m * d12 = 2 * (m * d12) := Nat.mul_assoc 2 m d12
    rw [this, hm_eq]
    calc
      2 * (2 * p12 + Δ) * d3 * (d3 + 1)
          = (4 * p12 + 2 * Δ) * (d3 * d3 + d3) := by
            have h1 : 2 * (2 * p12 + Δ) = 4 * p12 + 2 * Δ := by
              rw [Nat.mul_add]
              have h22 : 2 * (2 * p12) = 4 * p12 := by omega
              rw [h22]
            have h2 : d3 * (d3 + 1) = d3 * d3 + d3 := by rw [Nat.mul_add, Nat.mul_one]
            rw [Nat.mul_assoc, h1, h2]
      _ = 4 * p12 * (d3 * d3) + 4 * p12 * d3 + 2 * Δ * (d3 * d3) + 2 * Δ * d3 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have hR : p12 * (2 * d3 + 1) * (2 * d3 + 3) =
      4 * p12 * (d3 * d3) + 8 * p12 * d3 + 3 * p12 := by
    have h12 : (2 * d3 + 1) * (2 * d3 + 3) = 4 * (d3 * d3) + 8 * d3 + 3 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
      have a1 : 2 * d3 * (2 * d3) = 4 * (d3 * d3) := by ac_rfl
      have a2 : 2 * d3 * 3 = 6 * d3 := by ac_rfl
      rw [a1, a2]; omega
    rw [Nat.mul_assoc, h12, Nat.mul_add, Nat.mul_add]
    have b1 : p12 * (4 * (d3 * d3)) = 4 * p12 * (d3 * d3) := by ac_rfl
    have b2 : p12 * (8 * d3) = 8 * p12 * d3 := by ac_rfl
    have b3 : p12 * 3 = 3 * p12 := by ac_rfl
    rw [b1, b2, b3]
  rw [hL, hR] at hineq
  have h1 : 2 * Δ * (d3 * d3) < 4 * p12 * d3 + 3 * p12 := by
    have h8 : 8 * p12 * d3 = 4 * p12 * d3 + 4 * p12 * d3 := by
      rw [show 8 * p12 = 4 * p12 + 4 * p12 by omega, Nat.add_mul]
    rw [h8] at hineq
    omega
  have h2 : 3 * p12 ≤ 3 * p12 * d3 := Nat.le_mul_of_pos_right (3 * p12) hd3
  have h3 : (2 * Δ * d3) * d3 < (7 * p12) * d3 := by
    have hl : (2 * Δ * d3) * d3 = 2 * Δ * (d3 * d3) := by ac_rfl
    have hr : (7 * p12) * d3 = 4 * p12 * d3 + 3 * p12 * d3 := by
      rw [show 7 * p12 = 4 * p12 + 3 * p12 by omega, Nat.add_mul]
    rw [hl, hr]; omega
  exact Nat.lt_of_mul_lt_mul_right h3

private theorem k4_d3_ineq_mono (m d12 p12 a b : Nat) (hp12 : 1 ≤ p12) (hab : a ≤ b)
    (hfail : p12 * (2 * a + 1) * (2 * a + 3) ≤ 2 * m * d12 * a * (a + 1)) :
    p12 * (2 * b + 1) * (2 * b + 3) ≤ 2 * m * d12 * b * (b + 1) := by
  have hr1 := ratio_dec a b hab
  have hr2 := ratio_dec (a + 1) (b + 1) (by omega)
  have hle : ((2 * b + 1) * a) * ((2 * (b + 1) + 1) * (a + 1)) ≤
      ((2 * a + 1) * b) * ((2 * (a + 1) + 1) * (b + 1)) :=
    Nat.mul_le_mul hr1 hr2
  have h1 : 2 * (b + 1) + 1 = 2 * b + 3 := by omega
  have h2 : 2 * (a + 1) + 1 = 2 * a + 3 := by omega
  rw [h1, h2] at hle
  have hscale := Nat.mul_le_mul_left p12 hle
  have hpos : 0 < a * (a + 1) := by
    by_cases ha : a = 0
    · subst ha
      simp at hfail
      omega
    · exact Nat.mul_pos (by omega) (by omega)
  have hmul : (p12 * (2 * b + 1) * (2 * b + 3)) * (a * (a + 1)) ≤
      (2 * m * d12 * b * (b + 1)) * (a * (a + 1)) := by
    calc
      (p12 * (2 * b + 1) * (2 * b + 3)) * (a * (a + 1))
          = p12 * (((2 * b + 1) * a) * ((2 * b + 3) * (a + 1))) := by
            simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ p12 * ((2 * a + 1) * b * ((2 * a + 3) * (b + 1))) := hscale
      _ = (p12 * (2 * a + 1) * (2 * a + 3)) * (b * (b + 1)) := by
            simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ (2 * m * d12 * a * (a + 1)) * (b * (b + 1)) := Nat.mul_le_mul_right _ hfail
      _ = (2 * m * d12 * b * (b + 1)) * (a * (a + 1)) := by
            simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hmul hpos

private def checkK4_d3_one (m d12 p12 d3 : Nat) : Bool :=
  if Nat.gcd d12 d3 != 1 then true
  else
    let p3 := 2 * d3 + 1
    let prod := p12 * p3
    let dh := m * d12 * d3
    if dh ≤ prod then true
    else
      let diff := dh - prod
      let num := prod - 1
      if num % (2 * diff) != 0 then true
      else
        let d4 := num / (2 * diff)
        d4 ≤ d3 || Nat.gcd (d12 * d3) d4 != 1

private def checkK4_d3_loop (m d12 p12 d3 : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if !(2 * m * d12 * d3 * (d3 + 1) < p12 * (2 * d3 + 1) * (2 * d3 + 3)) then true
    else checkK4_d3_one m d12 p12 d3 && checkK4_d3_loop m d12 p12 (d3 + 1) fuel

private def checkK4_d2_one (d1 m d2 : Nat) : Bool :=
  if Nat.gcd d1 d2 != 1 then true
  else
    let p1 := 2 * d1 + 1
    let p2 := 2 * d2 + 1
    let d12 := d1 * d2
    let p12 := p1 * p2
    if 2 * p12 < m * d12 then
      checkK4_d3_loop m d12 p12 (d2 + 1) (7 * p12 + 1)
    else true

private def checkK4_d2_loop (d1 m d2 : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    let p1 := 2 * d1 + 1
    if !(2 * m * d1 * d2 * (d2 + 1) * (d2 + 2) < p1 * (2 * d2 + 1) * (2 * d2 + 3) * (2 * d2 + 5)) then true
    else checkK4_d2_one d1 m d2 && checkK4_d2_loop d1 m (d2 + 1) fuel

private def checkK4_d1m (d1 m : Nat) : Bool :=
  let p1 := 2 * d1 + 1
  if 4 * p1 < m * d1 then
    checkK4_d2_loop d1 m (d1 + 1) (57 * p1 + 1)
  else true

private def checkK4_m_loop (d1 m : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if !(2 * m * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3) <
      (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7)) then true
    else checkK4_d1m d1 m && checkK4_m_loop d1 (m + 1) fuel

private def checkK4_d1 (d1 : Nat) : Bool :=
  let lhs := (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7)
  let den := 2 * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3)
  checkK4_m_loop d1 9 (lhs / den + 1)

private theorem checkK4_d3_loop_sound (m d12 p12 start fuel d3 : Nat)
    (hp12 : 1 ≤ p12)
    (hcheck : checkK4_d3_loop m d12 p12 start fuel = true)
    (hge : start ≤ d3) (hlt : d3 < start + fuel)
    (hineq : 2 * m * d12 * d3 * (d3 + 1) < p12 * (2 * d3 + 1) * (2 * d3 + 3)) :
    checkK4_d3_one m d12 p12 d3 = true := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    unfold checkK4_d3_loop at hcheck
    by_cases hcond : 2 * m * d12 * start * (start + 1) < p12 * (2 * start + 1) * (2 * start + 3)
    · have hb : (!(2 * m * d12 * start * (start + 1) < p12 * (2 * start + 1) * (2 * start + 3))) = false := by
        simp [hcond]
      simp only [hb] at hcheck
      have ⟨hhead, htail⟩ := (Bool.and_eq_true _ _).mp hcheck
      by_cases heq : d3 = start
      · subst heq; exact hhead
      · exact ih (start + 1) htail (by omega) (by omega)
    · exfalso
      exact Nat.not_lt.mpr (k4_d3_ineq_mono m d12 p12 start d3 hp12 hge (by omega)) hineq

private theorem checkK4_d2_loop_sound (d1 m start fuel d2 : Nat)
    (hcheck : checkK4_d2_loop d1 m start fuel = true)
    (hge : start ≤ d2) (hlt : d2 < start + fuel)
    (hineq : 2 * m * d1 * d2 * (d2 + 1) * (d2 + 2) <
      (2 * d1 + 1) * (2 * d2 + 1) * (2 * d2 + 3) * (2 * d2 + 5)) :
    checkK4_d2_one d1 m d2 = true := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    unfold checkK4_d2_loop at hcheck
    by_cases hcond : 2 * m * d1 * start * (start + 1) * (start + 2) <
        (2 * d1 + 1) * (2 * start + 1) * (2 * start + 3) * (2 * start + 5)
    · have hb : (!(2 * m * d1 * start * (start + 1) * (start + 2) <
          (2 * d1 + 1) * (2 * start + 1) * (2 * start + 3) * (2 * start + 5))) = false := by
        simp [hcond]
      simp only [hb] at hcheck
      have ⟨hhead, htail⟩ := (Bool.and_eq_true _ _).mp hcheck
      by_cases heq : d2 = start
      · subst heq; exact hhead
      · exact ih (start + 1) htail (by omega) (by omega)
    · exfalso
      exact Nat.not_lt.mpr (k4_d2_ineq_mono m d1 start d2 hge (by omega)) hineq

private theorem checkK4_m_loop_sound (d1 start fuel m : Nat)
    (hcheck : checkK4_m_loop d1 start fuel = true)
    (hge : start ≤ m) (hlt : m < start + fuel)
    (hineq : 2 * m * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3) <
      (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7)) :
    checkK4_d1m d1 m = true := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    unfold checkK4_m_loop at hcheck
    by_cases hcond : 2 * start * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3) <
        (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7)
    · have hb : (!(2 * start * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3) <
          (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7))) = false := by
        simp [hcond]
      simp only [hb] at hcheck
      have ⟨hhead, htail⟩ := (Bool.and_eq_true _ _).mp hcheck
      by_cases heq : m = start
      · subst heq; exact hhead
      · exact ih (start + 1) htail (by omega) (by omega)
    · exfalso
      have hle : 2 * start * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3) ≤
          2 * m * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hge))))
      omega

private theorem k4_coprime_mul (a b c : Nat) (ha : Nat.gcd a c = 1) (hb : Nat.gcd b c = 1) :
    Nat.gcd (a * b) c = 1 := by
  have hd1 := Nat.gcd_dvd_left (a * b) c
  have hd2 := Nat.gcd_dvd_right (a * b) c
  let g := Nat.gcd (a * b) c
  have hga : Nat.gcd g a = 1 := by
    have h1 : Nat.gcd g a ∣ g := Nat.gcd_dvd_left g a
    have h2 : Nat.gcd g a ∣ c := Nat.dvd_trans h1 hd2
    have h3 : Nat.gcd g a ∣ a := Nat.gcd_dvd_right g a
    have h4 : Nat.gcd g a ∣ Nat.gcd a c := Nat.dvd_gcd h3 h2
    rw [ha] at h4
    exact Nat.dvd_one.mp h4
  have hgb : Nat.gcd g b = 1 := by
    have h1 : Nat.gcd g b ∣ g := Nat.gcd_dvd_left g b
    have h2 : Nat.gcd g b ∣ c := Nat.dvd_trans h1 hd2
    have h3 : Nat.gcd g b ∣ b := Nat.gcd_dvd_right g b
    have h4 : Nat.gcd g b ∣ Nat.gcd b c := Nat.dvd_gcd h3 h2
    rw [hb] at h4
    exact Nat.dvd_one.mp h4
  have : g ∣ b := by
    have : Nat.Coprime g a := hga
    exact this.dvd_of_dvd_mul_left hd1
  have hgg : g ∣ Nat.gcd g b := Nat.dvd_gcd (Nat.dvd_refl g) this
  rw [hgb] at hgg
  exact Nat.dvd_one.mp hgg

set_option maxRecDepth 4096 in
private theorem k4_ok_1 : checkK4_d1 1 = true := by decide
private theorem k4_ok_2 : checkK4_d1 2 = true := by decide
set_option maxRecDepth 4096 in
private theorem k4_ok_3 : checkK4_d1 3 = true := by decide
set_option maxRecDepth 4096 in
private theorem k4_ok_4 : checkK4_d1 4 = true := by decide
set_option maxRecDepth 8192 in
private theorem k4_ok_5 : checkK4_d1 5 = true := by decide
private theorem k4_ok_6 : checkK4_d1 6 = true := by decide
set_option maxRecDepth 8192 in
private theorem k4_ok_7 : checkK4_d1 7 = true := by decide
set_option maxRecDepth 8192 in
private theorem k4_ok_8 : checkK4_d1 8 = true := by decide
private theorem k4_ok_9 : checkK4_d1 9 = true := by decide
private theorem k4_ok_10 : checkK4_d1 10 = true := by decide
private theorem k4_ok_11 : checkK4_d1 11 = true := by decide
private theorem k4_ok_12 : checkK4_d1 12 = true := by decide
private theorem k4_ok_13 : checkK4_d1 13 = true := by decide
private theorem k4_ok_14 : checkK4_d1 14 = true := by decide
private theorem k4_ok_15 : checkK4_d1 15 = true := by decide

private theorem k4_ok_all (d1 : Nat) (h1 : 1 ≤ d1) (h15 : d1 ≤ 15) :
    checkK4_d1 d1 = true := by
  have : d1 = 1 ∨ d1 = 2 ∨ d1 = 3 ∨ d1 = 4 ∨ d1 = 5 ∨ d1 = 6 ∨ d1 = 7 ∨ d1 = 8 ∨
         d1 = 9 ∨ d1 = 10 ∨ d1 = 11 ∨ d1 = 12 ∨ d1 = 13 ∨ d1 = 14 ∨ d1 = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k4_ok_1
  · exact k4_ok_2
  · exact k4_ok_3
  · exact k4_ok_4
  · exact k4_ok_5
  · exact k4_ok_6
  · exact k4_ok_7
  · exact k4_ok_8
  · exact k4_ok_9
  · exact k4_ok_10
  · exact k4_ok_11
  · exact k4_ok_12
  · exact k4_ok_13
  · exact k4_ok_14
  · exact k4_ok_15

/-- **Theorem 3 (Complete `k = 4` Primality-Free Emptiness)**:
    There exist NO pairwise-coprime integers `1 ≤ d1 < d2 < d3 < d4` satisfying
    `2*d1*d2*d3*d4 ∣ (2*d1+1)*(2*d2+1)*(2*d3+1)*(2*d4+1) - 1`. -/
theorem k4_primality_free_empty (d1 d2 d3 d4 : Nat)
    (hd1 : 1 ≤ d1) (h12 : d1 < d2) (h23 : d2 < d3) (h34 : d3 < d4)
    (hg12 : Nat.gcd d1 d2 = 1) (hg13 : Nat.gcd d1 d3 = 1) (hg14 : Nat.gcd d1 d4 = 1)
    (hg23 : Nat.gcd d2 d3 = 1) (hg24 : Nat.gcd d2 d4 = 1) (hg34 : Nat.gcd d3 d4 = 1)
    (hdvd : 2 * d1 * d2 * d3 * d4 ∣
      (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) - 1) :
    False := by
  rcases hdvd with ⟨m, hm_eq⟩
  have hprod_ge : 1 ≤ (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have heq : (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) =
      2 * m * d1 * d2 * d3 * d4 + 1 := by
    have : 2 * d1 * d2 * d3 * d4 * m = 2 * m * d1 * d2 * d3 * d4 := by
      simp [Nat.mul_comm, Nat.mul_left_comm]
    omega
  have hm_gt : 8 < m := by
    have := m_gt_two_pow_k_sub_one m [d1, d2, d3, d4] (by simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega)
      (by simpa [primeProd, prodList, Nat.mul_assoc] using heq)
    simpa using this
  have hm_ge : 9 ≤ m := by omega
  have hd1_ub := k4_d1_bound m d1 d2 d3 d4 hd1 h12 h23 h34 hm_ge heq
  have hm_ub := k4_m_bound m d1 d2 d3 d4 hd1 h12 h23 h34 heq
  have hden_pos : 0 < 2 * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hm_lt_fuel : m < 9 + ((2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7) /
      (2 * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3)) + 1) := by
    have hdiv : m ≤ (2 * d1 + 1) * (2 * d1 + 3) * (2 * d1 + 5) * (2 * d1 + 7) /
        (2 * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3)) := by
      apply Nat.le_div_iff_mul_le hden_pos |>.mpr
      have : m * (2 * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3)) =
          2 * m * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3) := by
        simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      rw [this]; omega
    omega
  have hc_d1 := k4_ok_all d1 hd1 hd1_ub
  unfold checkK4_d1 at hc_d1
  have hc_d1m := checkK4_m_loop_sound d1 9 _ m hc_d1 hm_ge hm_lt_fuel hm_ub
  have hpref1 : 4 * (2 * d1 + 1) < m * d1 := by
    have := prefix_strict_bound m d1 (2 * d1 + 1) [d2, d3, d4] (by omega) (by simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
      (by simpa [primeProd, prodList, Nat.mul_assoc] using heq)
    simpa using this
  unfold checkK4_d1m at hc_d1m
  simp only [hpref1, ↓reduceIte] at hc_d1m
  have hd2_ineq := k4_d2_ineq m d1 d2 d3 d4 h23 h34 heq
  have hd2_ub := k4_d2_upper m d1 d2 (by omega) hpref1 hd2_ineq
  have hd2_lt_fuel : d2 < (d1 + 1) + (57 * (2 * d1 + 1) + 1) := by
    have hΔ : 1 ≤ m * d1 - 4 * (2 * d1 + 1) := by omega
    have h1 : 2 * d2 ≤ 2 * (m * d1 - 4 * (2 * d1 + 1)) * d2 := by
      have := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right d2 hΔ)
      simpa [Nat.mul_assoc] using this
    omega
  have hc_d2 := checkK4_d2_loop_sound d1 m (d1 + 1) (57 * (2 * d1 + 1) + 1) d2
    hc_d1m (by omega) hd2_lt_fuel hd2_ineq
  unfold checkK4_d2_one at hc_d2
  have hbg12 : (Nat.gcd d1 d2 != 1) = false := by simp [hg12]
  simp only [hbg12, Bool.false_eq_true, ↓reduceIte] at hc_d2
  let d12 := d1 * d2
  let p12 := (2 * d1 + 1) * (2 * d2 + 1)
  have hp12_ge : 2 ≤ p12 := by
    have h1 : 3 ≤ 2 * d1 + 1 := by omega
    have h2 : 5 ≤ 2 * d2 + 1 := by omega
    exact Nat.le_trans (by decide : 2 ≤ 3 * 5) (Nat.mul_le_mul h1 h2)
  have hpref2 : 2 * p12 < m * d12 := by
    have := prefix_strict_bound m d12 p12 [d3, d4] hp12_ge (by simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega)
      (by
        simp only [primeProd, prodList, Nat.mul_one]
        have hl : p12 * ((2 * d3 + 1) * (2 * d4 + 1)) =
            (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) := by
          simp [p12, Nat.mul_comm, Nat.mul_left_comm]
        have hr : 2 * m * d12 * (d3 * d4) = 2 * m * d1 * d2 * d3 * d4 := by
          simp [d12, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
        rw [hl, hr]; exact heq)
    simpa using this
  change (if 2 * p12 < m * d12 then checkK4_d3_loop m d12 p12 (d2 + 1) (7 * p12 + 1) else true) = true at hc_d2
  simp only [hpref2, ↓reduceIte] at hc_d2
  have heq_34 : p12 * (2 * d3 + 1) * (2 * d4 + 1) = 2 * m * d12 * d3 * d4 + 1 := by
    have hl : p12 * (2 * d3 + 1) * (2 * d4 + 1) =
        (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) := by
      simp [p12, Nat.mul_comm, Nat.mul_left_comm]
    have hr : 2 * m * d12 * d3 * d4 = 2 * m * d1 * d2 * d3 * d4 := by
      simp [d12, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    rw [hl, hr]; exact heq
  have hd3_ineq := k4_d3_ineq m d12 p12 d3 d4 h34 heq_34
  have hd3_ub := k4_d3_upper m d12 p12 d3 (by omega) hpref2 hd3_ineq
  have hd3_lt_fuel : d3 < (d2 + 1) + (7 * p12 + 1) := by
    have hΔ : 1 ≤ m * d12 - 2 * p12 := by omega
    have h1 : 2 * d3 ≤ 2 * (m * d12 - 2 * p12) * d3 := by
      have := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right d3 hΔ)
      simpa [Nat.mul_assoc] using this
    omega
  have hc_d3 := checkK4_d3_loop_sound m d12 p12 (d2 + 1) (7 * p12 + 1) d3
    (by omega) hc_d2 (by omega) hd3_lt_fuel hd3_ineq
  have hg12_3 : Nat.gcd d12 d3 = 1 := k4_coprime_mul d1 d2 d3 hg13 hg23
  have hg123_4 : Nat.gcd (d12 * d3) d4 = 1 :=
    k4_coprime_mul d12 d3 d4 (k4_coprime_mul d1 d2 d4 hg14 hg24) hg34
  let prod := p12 * (2 * d3 + 1)
  have hdh_gt : prod < m * (d12 * d3) := by
    have := prefix_strict_bound m (d12 * d3) prod [d4]
      (by
        have h1 : 3 ≤ 2 * d1 + 1 := by omega
        have h2 : 5 ≤ 2 * d2 + 1 := by omega
        have h3 : 7 ≤ 2 * d3 + 1 := by omega
        exact Nat.le_trans (by decide : 2 ≤ 3 * 5 * 7)
          (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3))
      (by simp)
      (by intro x hx; simp at hx; subst hx; omega)
      (by
        simp only [primeProd, prodList, Nat.mul_one]
        have hr : 2 * m * (d12 * d3) * d4 = 2 * m * d12 * d3 * d4 := by
          simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
        rw [hr]; exact heq_34)
    simpa using this
  have hlin := terminal_linear_identity m (d12 * d3) prod d4
    (by
      have hr : 2 * m * (d12 * d3) * d4 = 2 * m * d12 * d3 * d4 := by
        simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      rw [hr]; exact heq_34)
  let diff := m * (d12 * d3) - prod
  let num := prod - 1
  have hdiff_pos : 0 < diff := by omega
  have hlin' : 2 * diff * d4 = num := hlin
  have hmod0 : num % (2 * diff) = 0 := by
    rw [← hlin']; exact Nat.mul_mod_right (2 * diff) d4
  have hd4_eq : num / (2 * diff) = d4 := by
    rw [← hlin']; exact Nat.mul_div_right d4 (by omega)
  unfold checkK4_d3_one at hc_d3
  have hb_g3 : (Nat.gcd d12 d3 != 1) = false := by simp [hg12_3]
  have hb_dh : ¬(m * d12 * d3 ≤ prod) := by
    have : m * d12 * d3 = m * (d12 * d3) := Nat.mul_assoc m d12 d3
    omega
  have hb_diff : m * d12 * d3 - prod = diff := by simp [diff, Nat.mul_assoc]
  have hb_num : prod - 1 = num := rfl
  have hb_dh_false : decide (m * d12 * d3 ≤ prod) = false := by
    simp [hb_dh]
  have hb_rem_false : (num % (2 * diff) != 0) = false := by
    simp [hmod0]
  have hb_d4_false : decide (d4 ≤ d3) = false := by
    simp; omega
  have hb_g4_false : ((d12 * d3).gcd d4 != 1) = false := by
    simp [hg123_4]
  change (if (d12.gcd d3 != 1) = true then true
    else if m * d12 * d3 ≤ prod then true
    else if (num % (2 * (m * d12 * d3 - prod)) != 0) = true then true
    else decide (num / (2 * (m * d12 * d3 - prod)) ≤ d3) ||
         (d12 * d3).gcd (num / (2 * (m * d12 * d3 - prod))) != 1) = true at hc_d3
  simp only [hb_g3, hb_dh, hb_diff, hb_rem_false, hd4_eq,
    hb_d4_false, hb_g4_false, Bool.false_eq_true, ↓reduceIte, Bool.or_self] at hc_d3

/-! ### 5. Theorem 5 — Dual Lucas–Carmichael Witnesses -/

theorem witness_lucas_2015 :
    NatPrime 5 ∧ NatPrime 13 ∧ NatPrime 31 ∧
    Nat.gcd 3 7 = 1 ∧ Nat.gcd 3 16 = 1 ∧ Nat.gcd 7 16 = 1 ∧
    (2 * 3 * 7 * 16) ∣ (5 * 13 * 31 + 1) := by
  refine ⟨isPrimeBool_sound 5 (by decide), isPrimeBool_sound 13 (by decide),
    isPrimeBool_sound 31 (by decide), by decide, by decide, by decide, by decide⟩

theorem witness_lucas_30222023 :
    NatPrime 13 ∧ NatPrime 23 ∧ NatPrime 61 ∧ NatPrime 1657 ∧
    Nat.gcd 7 12 = 1 ∧ Nat.gcd 7 31 = 1 ∧ Nat.gcd 7 829 = 1 ∧
    Nat.gcd 12 31 = 1 ∧ Nat.gcd 12 829 = 1 ∧ Nat.gcd 31 829 = 1 ∧
    (2 * 7 * 12 * 31 * 829) ∣ (13 * 23 * 61 * 1657 + 1) := by
  refine ⟨isPrimeBool_sound 13 (by decide), isPrimeBool_sound 23 (by decide),
    isPrimeBool_sound 61 (by decide), isPrimeBool_sound 1657 (by decide),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem witness_lucas_193849487 :
    NatPrime 13 ∧ NatPrime 17 ∧ NatPrime 661 ∧ NatPrime 1327 ∧
    Nat.gcd 7 9 = 1 ∧ Nat.gcd 7 331 = 1 ∧ Nat.gcd 7 664 = 1 ∧
    Nat.gcd 9 331 = 1 ∧ Nat.gcd 9 664 = 1 ∧ Nat.gcd 331 664 = 1 ∧
    (2 * 7 * 9 * 331 * 664) ∣ (13 * 17 * 661 * 1327 + 1) := by
  refine ⟨isPrimeBool_sound 13 (by decide), isPrimeBool_sound 17 (by decide),
    isPrimeBool_sound 661 (by decide), isPrimeBool_sound 1327 (by decide),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### 6. Axiom Audit -/

#print axioms isPrimeBool_sound
#print axioms terminal_linear_identity
#print axioms prefix_strict_bound
#print axioms k3_carmichael_classification
#print axioms witness_561
#print axioms witness_6601
#print axioms k4_primality_free_empty
#print axioms witness_lucas_2015
#print axioms witness_lucas_30222023
#print axioms witness_lucas_193849487

end MinimallyNonCyclicCarmichael
