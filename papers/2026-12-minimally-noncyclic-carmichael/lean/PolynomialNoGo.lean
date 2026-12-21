/-
  PolynomialNoGo.lean — Unconditional Polynomial / Asymptotic Family No-Go
  and Strict Prefix Q-Gap Theorem for minimally non-cyclic Carmichael numbers.
  Pure Lean 4 Init-only: zero external dependencies, zero sorry, zero native_decide.
-/

namespace MinimallyNonCyclicPolynomialNoGo

/-- Product of `2 * d + 1` over a list `ds`. -/
def oddProd (ds : List Nat) : Nat :=
  (ds.map (fun d => 2 * d + 1)).prod

private theorem oddProd_nil : oddProd [] = 1 := rfl

private theorem oddProd_cons (x : Nat) (xs : List Nat) :
    oddProd (x :: xs) = (2 * x + 1) * oddProd xs := rfl

theorem oddProd_append (xs ys : List Nat) :
    oddProd (xs ++ ys) = oddProd xs * oddProd ys := by
  simp [oddProd, List.map_append, List.prod_append]

private theorem prod_pos_of_pos :
    ∀ (l : List Nat), (∀ d ∈ l, 1 ≤ d) → 1 ≤ l.prod
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.prod_cons]
    have hx : 1 ≤ x := h x (List.Mem.head xs)
    have hxs : 1 ≤ xs.prod := prod_pos_of_pos xs (fun y hy => h y (List.Mem.tail x hy))
    exact Nat.mul_pos hx hxs

private theorem oddProd_pos : ∀ (l : List Nat), 1 ≤ oddProd l
  | [] => by simp [oddProd_nil]
  | x :: xs => by
    rw [oddProd_cons]
    exact Nat.mul_pos (by omega) (oddProd_pos xs)

private theorem oddProd_ge_three_of_nonempty :
    ∀ (l : List Nat), 1 ≤ l.length → (∀ d ∈ l, 1 ≤ d) → 3 ≤ oddProd l
  | [], hlen, _ => by simp at hlen
  | x :: xs, _, h => by
    rw [oddProd_cons]
    have hx : 1 ≤ x := h x (List.Mem.head xs)
    have hxs : 1 ≤ oddProd xs := oddProd_pos xs
    have h1 : 3 ≤ 2 * x + 1 := by omega
    calc 3 = 3 * 1 := by omega
      _ ≤ (2 * x + 1) * oddProd xs := Nat.mul_le_mul h1 hxs

private theorem two_pow_mul_prod_pos (l : List Nat) (h : ∀ d ∈ l, 1 ≤ d) :
    1 ≤ 2 ^ l.length * l.prod :=
  Nat.mul_pos (Nat.pow_pos (by omega)) (prod_pos_of_pos l h)

/-- General inequality: `2 ^ l.length * l.prod ≤ oddProd l` for any list `l`. -/
theorem two_pow_prod_le_oddProd :
    ∀ (l : List Nat), 2 ^ l.length * l.prod ≤ oddProd l
  | [] => by simp [oddProd_nil]
  | x :: xs => by
    rw [List.length_cons, Nat.pow_succ, List.prod_cons, oddProd_cons]
    have ih := two_pow_prod_le_oddProd xs
    have hlhs : 2 ^ xs.length * 2 * (x * xs.prod) = (2 * x) * (2 ^ xs.length * xs.prod) := by
      ac_rfl
    rw [hlhs]
    exact Nat.mul_le_mul (by omega) ih

/-- Strict inequality: for any nonempty list `l` with `d ≥ 1`,
    `2 ^ l.length * l.prod + 1 ≤ oddProd l`. -/
theorem two_pow_prod_add_one_le_oddProd :
    ∀ (l : List Nat), 1 ≤ l.length → (∀ d ∈ l, 1 ≤ d) →
      2 ^ l.length * l.prod + 1 ≤ oddProd l
  | [], hlen, _ => by simp at hlen
  | x :: xs, _, h => by
    rw [List.length_cons, Nat.pow_succ, List.prod_cons, oddProd_cons]
    have ih := two_pow_prod_le_oddProd xs
    have hlhs : 2 ^ xs.length * 2 * (x * xs.prod) = (2 * x) * (2 ^ xs.length * xs.prod) := by
      ac_rfl
    rw [hlhs]
    have hpos : 1 ≤ oddProd xs := oddProd_pos xs
    calc (2 * x) * (2 ^ xs.length * xs.prod) + 1
        ≤ (2 * x) * oddProd xs + oddProd xs :=
          Nat.add_le_add (Nat.mul_le_mul_left (2 * x) ih) hpos
      _ = (2 * x + 1) * oddProd xs := by
          rw [Nat.add_mul, Nat.one_mul]

/-- Strengthened inequality for `l.length ≥ 2`:
    `2 ^ l.length * l.prod + 5 ≤ oddProd l`. -/
theorem two_pow_prod_add_five_le_oddProd :
    ∀ (l : List Nat), 2 ≤ l.length → (∀ d ∈ l, 1 ≤ d) →
      2 ^ l.length * l.prod + 5 ≤ oddProd l
  | [], hlen, _ => by simp at hlen
  | [_], hlen, _ => by simp at hlen
  | x :: y :: xs, _, h => by
    have hx : 1 ≤ x := h x (List.Mem.head _)
    have hy : 1 ≤ y := h y (List.Mem.tail x (List.Mem.head _))
    have hxs_pos : 1 ≤ oddProd xs := oddProd_pos xs
    have ih := two_pow_prod_le_oddProd xs
    simp only [List.length_cons, List.prod_cons, oddProd_cons]
    have hpow : 2 ^ (xs.length + 1 + 1) = 4 * 2 ^ xs.length := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, show (2 : Nat) * 2 = 4 from rfl, Nat.mul_comm]
    rw [hpow]
    have hlhs : 4 * 2 ^ xs.length * (x * (y * xs.prod)) =
        (4 * x * y) * (2 ^ xs.length * xs.prod) := by ac_rfl
    rw [hlhs]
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
    calc (4 * x * y) * (2 ^ xs.length * xs.prod) + 5
        ≤ (4 * x * y) * oddProd xs + 5 * oddProd xs :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih) (by omega)
      _ = (4 * x * y + 5) * oddProd xs := by rw [Nat.add_mul]
      _ ≤ ((2 * x + 1) * (2 * y + 1)) * oddProd xs := Nat.mul_le_mul_right _ h5
      _ = (2 * x + 1) * ((2 * y + 1) * oddProd xs) := by ac_rfl

/-- **Prefix-Tail Gap Theorem**:
    For any `prefix_ds` (length `r ≥ 0`) and `tail_ds` (length `t = k - r ≥ 1`) with all
    elements `≥ 1` and `k = r + t ≥ 2`,
    `P_r * (P_tail - 2^t * D_tail) > 1`. -/
theorem prefix_tail_gap_gt_one
    (prefix_ds tail_ds : List Nat)
    (hk : 2 ≤ prefix_ds.length + tail_ds.length)
    (ht : 1 ≤ tail_ds.length)
    (hp : ∀ d ∈ prefix_ds, 1 ≤ d)
    (h_tail : ∀ d ∈ tail_ds, 1 ≤ d) :
    1 < oddProd prefix_ds * (oddProd tail_ds - 2 ^ tail_ds.length * tail_ds.prod) := by
  by_cases hlen : 2 ≤ tail_ds.length
  · have hgap := two_pow_prod_add_five_le_oddProd tail_ds hlen h_tail
    have hPr : 1 ≤ oddProd prefix_ds := oddProd_pos prefix_ds
    have hdiff : 5 ≤ oddProd tail_ds - 2 ^ tail_ds.length * tail_ds.prod := by omega
    calc 1 < 5 := by omega
      _ = 1 * 5 := by omega
      _ ≤ oddProd prefix_ds * (oddProd tail_ds - 2 ^ tail_ds.length * tail_ds.prod) :=
          Nat.mul_le_mul hPr hdiff
  · have hr : 1 ≤ prefix_ds.length := by omega
    have hPr : 3 ≤ oddProd prefix_ds := oddProd_ge_three_of_nonempty prefix_ds hr hp
    have hgap := two_pow_prod_add_one_le_oddProd tail_ds ht h_tail
    have hdiff : 1 ≤ oddProd tail_ds - 2 ^ tail_ds.length * tail_ds.prod := by omega
    calc 1 < 3 := by omega
      _ = 3 * 1 := by omega
      _ ≤ oddProd prefix_ds * (oddProd tail_ds - 2 ^ tail_ds.length * tail_ds.prod) :=
          Nat.mul_le_mul hPr hdiff

/-- **Strict Prefix Gap Theorem**:
    If `2 * m * (D_r * D_tail) = P_r * P_tail - 1` with `k = r + t ≥ 2`, `t ≥ 1`, and all
    elements `≥ 1`, then `m * D_r > 2 ^ (t - 1) * P_r`. -/
theorem strict_prefix_gap
    (prefix_ds tail_ds : List Nat) (m : Nat)
    (hk : 2 ≤ prefix_ds.length + tail_ds.length)
    (ht : 1 ≤ tail_ds.length)
    (hp : ∀ d ∈ prefix_ds, 1 ≤ d)
    (h_tail : ∀ d ∈ tail_ds, 1 ≤ d)
    (heq : 2 * m * (prefix_ds.prod * tail_ds.prod) =
           oddProd prefix_ds * oddProd tail_ds - 1) :
    2 ^ (tail_ds.length - 1) * oddProd prefix_ds < m * prefix_ds.prod := by
  have hle : 2 ^ tail_ds.length * tail_ds.prod ≤ oddProd tail_ds :=
    two_pow_prod_le_oddProd tail_ds
  have hgap : 1 < oddProd prefix_ds * (oddProd tail_ds - 2 ^ tail_ds.length * tail_ds.prod) :=
    prefix_tail_gap_gt_one prefix_ds tail_ds hk ht hp h_tail
  have hsplit : oddProd prefix_ds * oddProd tail_ds =
      oddProd prefix_ds * (2 ^ tail_ds.length * tail_ds.prod) +
      oddProd prefix_ds * (oddProd tail_ds - 2 ^ tail_ds.length * tail_ds.prod) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hgt_rhs : oddProd prefix_ds * (2 ^ tail_ds.length * tail_ds.prod) <
      2 * m * (prefix_ds.prod * tail_ds.prod) := by
    omega
  have hpow : 2 ^ tail_ds.length = 2 * 2 ^ (tail_ds.length - 1) := by
    calc 2 ^ tail_ds.length
        = 2 ^ ((tail_ds.length - 1) + 1) := by congr 1; omega
      _ = 2 ^ (tail_ds.length - 1) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (tail_ds.length - 1) := Nat.mul_comm _ _
  have hDpos : 1 ≤ tail_ds.prod := prod_pos_of_pos tail_ds h_tail
  have hgt_scaled : (2 ^ (tail_ds.length - 1) * oddProd prefix_ds) * (2 * tail_ds.prod) <
      (m * prefix_ds.prod) * (2 * tail_ds.prod) := by
    have hl : (2 ^ (tail_ds.length - 1) * oddProd prefix_ds) * (2 * tail_ds.prod) =
        oddProd prefix_ds * (2 ^ tail_ds.length * tail_ds.prod) := by
      rw [hpow]; ac_rfl
    have hr : (m * prefix_ds.prod) * (2 * tail_ds.prod) =
        2 * m * (prefix_ds.prod * tail_ds.prod) := by ac_rfl
    rw [hl, hr]
    exact hgt_rhs
  exact Nat.lt_of_mul_lt_mul_right hgt_scaled

/-- Monotonicity helper: if `1 ≤ dmin ≤ d`, then `(2 * d + 1) * (2 * dmin) ≤ (2 * dmin + 1) * (2 * d)`. -/
private theorem odd_ratio_le {dmin d : Nat} (hle : dmin ≤ d) :
    (2 * d + 1) * (2 * dmin) ≤ (2 * dmin + 1) * (2 * d) := by
  have h1 : (2 * d + 1) * (2 * dmin) = 4 * d * dmin + 2 * dmin := by
    rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  have h2 : (2 * dmin + 1) * (2 * d) = 4 * d * dmin + 2 * d := by
    rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  omega

/-- Product form of `odd_ratio_le` over any list `l` with `∀ d ∈ l, dmin ≤ d`. -/
theorem oddProd_mul_pow_le :
    ∀ (l : List Nat) (dmin : Nat), (∀ d ∈ l, dmin ≤ d) →
      oddProd l * (2 * dmin) ^ l.length ≤ (2 * dmin + 1) ^ l.length * (2 ^ l.length * l.prod)
  | [], _, _ => by simp [oddProd_nil]
  | x :: xs, dmin, h => by
    have hx : dmin ≤ x := h x (List.Mem.head xs)
    have hxs : ∀ y ∈ xs, dmin ≤ y := fun y hy => h y (List.Mem.tail x hy)
    have ih := oddProd_mul_pow_le xs dmin hxs
    have hstep : (2 * x + 1) * (2 * dmin) ≤ (2 * dmin + 1) * (2 * x) := odd_ratio_le hx
    rw [oddProd_cons, List.length_cons, List.prod_cons,
        Nat.pow_succ (2 * dmin), Nat.pow_succ (2 * dmin + 1), Nat.pow_succ 2]
    calc ((2 * x + 1) * oddProd xs) * ((2 * dmin) ^ xs.length * (2 * dmin))
        = ((2 * x + 1) * (2 * dmin)) * (oddProd xs * (2 * dmin) ^ xs.length) := by ac_rfl
      _ ≤ ((2 * dmin + 1) * (2 * x)) * ((2 * dmin + 1) ^ xs.length * (2 ^ xs.length * xs.prod)) :=
          Nat.mul_le_mul hstep ih
      _ = ((2 * dmin + 1) ^ xs.length * (2 * dmin + 1)) * (2 ^ xs.length * 2 * (x * xs.prod)) := by
          ac_rfl

/-- **Fixed-`k` Prefix Upper Bound (Integer Form)**:
    If `2 * m * (D_r * D_tail) = P_r * P_tail - 1` and every tail element satisfies `dmin ≤ d`,
    then
    `(2 * dmin)^t * (2^(t-1) * P_r + 1) < (2 * dmin + 1)^t * (2^(t-1) * P_r)`. -/
theorem fixed_k_prefix_upper_bound
    (prefix_ds tail_ds : List Nat) (m dmin : Nat)
    (hk : 2 ≤ prefix_ds.length + tail_ds.length)
    (ht : 1 ≤ tail_ds.length)
    (hp : ∀ d ∈ prefix_ds, 1 ≤ d)
    (hdmin : 1 ≤ dmin)
    (h_ge : ∀ d ∈ tail_ds, dmin ≤ d)
    (heq : 2 * m * (prefix_ds.prod * tail_ds.prod) =
           oddProd prefix_ds * oddProd tail_ds - 1) :
    (2 * dmin) ^ tail_ds.length * (2 ^ (tail_ds.length - 1) * oddProd prefix_ds + 1) <
      (2 * dmin + 1) ^ tail_ds.length * (2 ^ (tail_ds.length - 1) * oddProd prefix_ds) := by
  have h_tail_pos : ∀ d ∈ tail_ds, 1 ≤ d := fun d hd => Nat.le_trans hdmin (h_ge d hd)
  have hgap := strict_prefix_gap prefix_ds tail_ds m hk ht hp h_tail_pos heq
  have hm_ge : 2 ^ (tail_ds.length - 1) * oddProd prefix_ds + 1 ≤ m * prefix_ds.prod := hgap
  have hPr_pos : 1 ≤ oddProd prefix_ds := oddProd_pos prefix_ds
  have hPtail_pos : 1 ≤ oddProd tail_ds := oddProd_pos tail_ds
  have hprod_lt : 2 * m * (prefix_ds.prod * tail_ds.prod) < oddProd prefix_ds * oddProd tail_ds := by
    have hmul_pos : 1 ≤ oddProd prefix_ds * oddProd tail_ds := Nat.mul_pos hPr_pos hPtail_pos
    omega
  have hratio := oddProd_mul_pow_le tail_ds dmin h_ge
  let t := tail_ds.length
  let A := 2 ^ (t - 1) * oddProd prefix_ds
  let K := 2 ^ t * tail_ds.prod
  have hK_pos : 0 < K := two_pow_mul_prod_pos tail_ds h_tail_pos
  have hpow2 : 2 ^ t = 2 * 2 ^ (t - 1) := by
    calc 2 ^ t
        = 2 ^ ((t - 1) + 1) := by congr 1; omega
      _ = 2 ^ (t - 1) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (t - 1) := Nat.mul_comm _ _
  have hstep1 : K * (A + 1) ≤ K * (m * prefix_ds.prod) := Nat.mul_le_mul_left K hm_ge
  have hstep2 : K * (m * prefix_ds.prod) = 2 ^ (t - 1) * (2 * m * (prefix_ds.prod * tail_ds.prod)) := by
    dsimp [K]
    rw [hpow2]
    ac_rfl
  have hstep3 : 2 ^ (t - 1) * (2 * m * (prefix_ds.prod * tail_ds.prod)) <
      A * oddProd tail_ds := by
    dsimp [A]
    have h2pos : 0 < 2 ^ (t - 1) := Nat.pow_pos (by omega)
    calc 2 ^ (t - 1) * (2 * m * (prefix_ds.prod * tail_ds.prod))
        < 2 ^ (t - 1) * (oddProd prefix_ds * oddProd tail_ds) :=
          Nat.mul_lt_mul_of_pos_left hprod_lt h2pos
      _ = (2 ^ (t - 1) * oddProd prefix_ds) * oddProd tail_ds := by ac_rfl
  have hlt_K : K * (A + 1) < A * oddProd tail_ds := by
    exact Nat.lt_of_le_of_lt (hstep2 ▸ hstep1) hstep3
  have hdmin_pow_pos : 0 < (2 * dmin) ^ t := Nat.pow_pos (by omega)
  have hscaled : K * ((2 * dmin) ^ t * (A + 1)) < K * ((2 * dmin + 1) ^ t * A) := by
    calc K * ((2 * dmin) ^ t * (A + 1))
        = (K * (A + 1)) * (2 * dmin) ^ t := by ac_rfl
      _ < (A * oddProd tail_ds) * (2 * dmin) ^ t :=
          Nat.mul_lt_mul_of_pos_right hlt_K hdmin_pow_pos
      _ = A * (oddProd tail_ds * (2 * dmin) ^ t) := by ac_rfl
      _ ≤ A * ((2 * dmin + 1) ^ t * K) :=
          Nat.mul_le_mul_left A hratio
      _ = K * ((2 * dmin + 1) ^ t * A) := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left hscaled

/-- Binomial upper bound: for all `t` and `x ≥ 1`,
    `(x + 1)^t ≤ x^t + (2^t - 1) * x^(t - 1)`. -/
private theorem succ_pow_le_add_mul :
    ∀ (t x : Nat), 1 ≤ x → (x + 1) ^ t ≤ x ^ t + (2 ^ t - 1) * x ^ (t - 1)
  | 0, _, _ => by simp
  | 1, _, _ => by simp
  | t + 2, x, hx => by
    have ih := succ_pow_le_add_mul (t + 1) x hx
    have h2pos : 1 ≤ 2 ^ (t + 1) := Nat.pow_pos (by omega)
    have hxp : x ^ (t + 1) = x * x ^ t := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hsub_eq : (2 ^ (t + 1) - 1) * x ^ t ≤ (2 ^ (t + 1) - 1) * x ^ (t + 1) :=
      Nat.mul_le_mul_left _ (by
        rw [hxp]
        exact Nat.le_mul_of_pos_left _ hx)
    have h_step : (x + 1) * (x ^ (t + 1) + (2 ^ (t + 1) - 1) * x ^ t) ≤
        x ^ (t + 2) + (2 ^ (t + 2) - 1) * x ^ (t + 1) := by
      have h1 : (x + 1) * (x ^ (t + 1) + (2 ^ (t + 1) - 1) * x ^ t) =
          x ^ (t + 2) + x ^ (t + 1) + (2 ^ (t + 1) - 1) * x ^ (t + 1) +
          (2 ^ (t + 1) - 1) * x ^ t := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        simp only [Nat.one_mul]
        have hx1 : x * x ^ (t + 1) = x ^ (t + 2) := by
          rw [Nat.mul_comm, ← Nat.pow_succ]
        have hx2 : x * ((2 ^ (t + 1) - 1) * x ^ t) = (2 ^ (t + 1) - 1) * x ^ (t + 1) := by
          calc x * ((2 ^ (t + 1) - 1) * x ^ t)
              = (2 ^ (t + 1) - 1) * (x * x ^ t) := by ac_rfl
            _ = (2 ^ (t + 1) - 1) * x ^ (t + 1) := by rw [hxp]
        rw [hx1, hx2]
        omega
      rw [h1]
      have h2succ : 2 ^ (t + 2) - 1 = 1 + (2 ^ (t + 1) - 1) + (2 ^ (t + 1) - 1) := by
        rw [Nat.pow_succ]
        omega
      have h2mul : (2 ^ (t + 2) - 1) * x ^ (t + 1) =
          x ^ (t + 1) + (2 ^ (t + 1) - 1) * x ^ (t + 1) + (2 ^ (t + 1) - 1) * x ^ (t + 1) := by
        rw [h2succ, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    rw [Nat.pow_succ, Nat.mul_comm _ (x + 1)]
    simp only [Nat.add_sub_cancel] at ih ⊢
    calc (x + 1) * (x + 1) ^ (t + 1)
        ≤ (x + 1) * (x ^ (t + 1) + (2 ^ (t + 1) - 1) * x ^ t) := Nat.mul_le_mul_left _ ih
      _ ≤ x ^ (t + 2) + (2 ^ (t + 2) - 1) * x ^ (t + 1) := h_step

/-- **Asymptotic / Polynomial Family No-Go Corollary**:
    For any fixed `prefix_ds` (all `≥ 1`), fixed tail length `t ≥ 1` with
    `prefix_ds.length + t ≥ 2`, and any family of sequences `tail : Nat → List Nat`
    of length `t` whose minimum element grows unboundedly, there exists `T₀` such that
    for all `s ≥ T₀`, no integer `m` satisfies
    `2 * m * (D_r * D_tail(s)) = P_r * P_tail(s) - 1`. -/
theorem asymptotic_family_no_go
    (prefix_ds : List Nat) (t : Nat) (tail : Nat → List Nat)
    (hk : 2 ≤ prefix_ds.length + t)
    (ht : 1 ≤ t)
    (hp : ∀ d ∈ prefix_ds, 1 ≤ d)
    (hlen : ∀ s, (tail s).length = t)
    (hgrows : ∀ B, ∃ T, ∀ s, T ≤ s → ∀ d ∈ tail s, B ≤ d) :
    ∃ T₀, ∀ s, T₀ ≤ s → ∀ m,
      2 * m * (prefix_ds.prod * (tail s).prod) ≠
        oddProd prefix_ds * oddProd (tail s) - 1 := by
  let A := 2 ^ (t - 1) * oddProd prefix_ds
  let B := max 1 ((2 ^ t - 1) * A)
  rcases hgrows B with ⟨T₀, hT₀⟩
  refine ⟨T₀, fun s hs m heq => ?_⟩
  have hge : ∀ d ∈ tail s, B ≤ d := hT₀ s hs
  have hBpos : 1 ≤ B := Nat.le_max_left _ _
  have hlt := fixed_k_prefix_upper_bound prefix_ds (tail s) m B
    (by rw [hlen s]; exact hk)
    (by rw [hlen s]; exact ht)
    hp hBpos hge heq
  rw [hlen s] at hlt
  -- Contradict `hlt` using `succ_pow_le_add_mul` at `x = 2 * B`
  let x := 2 * B
  have hxpos : 1 ≤ x := by omega
  have hbin := succ_pow_le_add_mul t x hxpos
  have hcoeff : (2 ^ t - 1) * A ≤ x := by
    have : (2 ^ t - 1) * A ≤ B := Nat.le_max_right _ _
    omega
  have hxp : x * x ^ (t - 1) = x ^ t := by
    calc x * x ^ (t - 1)
        = x ^ (t - 1) * x := Nat.mul_comm _ _
      _ = x ^ ((t - 1) + 1) := (Nat.pow_succ _ _).symm
      _ = x ^ t := by congr 1; omega
  have hcontra : (x + 1) ^ t * A ≤ x ^ t * (A + 1) := by
    calc (x + 1) ^ t * A
        ≤ (x ^ t + (2 ^ t - 1) * x ^ (t - 1)) * A := Nat.mul_le_mul_right A hbin
      _ = x ^ t * A + ((2 ^ t - 1) * A) * x ^ (t - 1) := by
          rw [Nat.add_mul]; ac_rfl
      _ ≤ x ^ t * A + x * x ^ (t - 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hcoeff) _
      _ = x ^ t * A + x ^ t := by rw [hxp]
      _ = x ^ t * (A + 1) := by rw [Nat.mul_add, Nat.mul_one]
  exact Nat.not_lt_of_ge hcontra hlt

end MinimallyNonCyclicPolynomialNoGo
