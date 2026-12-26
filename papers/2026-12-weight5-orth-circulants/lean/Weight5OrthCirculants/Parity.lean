import Weight5OrthCirculants.Spec

/-!
# Theorem 1: Odd-Order Weight-Mod-4 Parity Obstruction

Proves unconditionally (in pure Lean 4 `Init`) that for every odd `n ≥ 1` and every
orthogonal binary circulant support `S ⊆ ℤ/nℤ`, `|S| ≡ 1 (mod 4)`.
In particular, no weight-3 orthogonal binary circulant exists for any odd `n`.
-/

namespace Weight5OrthCirculants

/-- Symmetry of cyclic differences: `cdiff n a b = d ↔ cdiff n b a = n - d` for `1 ≤ d < n`. -/
theorem cdiff_neg {n a b d : Nat} (ha : a < n) (hb : b < n) (hd1 : 1 ≤ d) (hdn : d < n) :
    cdiff n a b = d ↔ cdiff n b a = n - d := by
  have hnd : n - d < n := by omega
  rw [cdiff_eq_iff ha hb hdn, cdiff_eq_iff hb ha hnd]
  constructor
  · intro h
    by_cases hbd : b + d < n
    · rw [Nat.mod_eq_of_lt hbd] at h
      have h1 : a + (n - d) = b + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    · have h2 : b + d = (b + d - n) + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      have h1 : a + (n - d) = b := by omega
      rw [h1, Nat.mod_eq_of_lt hb]
  · intro h
    by_cases hand : a + (n - d) < n
    · rw [Nat.mod_eq_of_lt hand] at h
      have h1 : b + d = a + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · have h2 : a + (n - d) = (a + (n - d) - n) + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      have h1 : b + d = a := by omega
      rw [h1, Nat.mod_eq_of_lt ha]

/-- `diffCount n S d = diffCount n S (n - d)` for `1 ≤ d < n`. -/
theorem diffCount_symm {n : Nat} {S : List Nat}
    (_hnd : S.Nodup) (hb : ∀ a ∈ S, a < n) {d : Nat} (hd1 : 1 ≤ d) (hdn : d < n) :
    diffCount n S d = diffCount n S (n - d) := by
  have hzero : ∀ B : List Nat,
      B.foldl (fun acc b => acc + (([] : List Nat).filter (fun a => cdiff n b a == n - d)).length) 0 = 0 := by
    intro B
    induction B with
    | nil => rfl
    | cons b t ih =>
      rw [diffCount_cons_aux, ih]
      rfl
  have hswap : ∀ A B : List Nat, (∀ a ∈ A, a < n) → (∀ b ∈ B, b < n) →
      A.foldl (fun acc a => acc + (B.filter (fun b => cdiff n a b == d)).length) 0 =
      B.foldl (fun acc b => acc + (A.filter (fun a => cdiff n b a == n - d)).length) 0 := by
    intro A
    induction A with
    | nil =>
      intro B _ _
      simp only [List.foldl_nil, hzero B]
    | cons a t ih =>
      intro B hA hB
      have ha : a < n := hA a (List.mem_cons_self ..)
      have ht : ∀ x ∈ t, x < n := fun x hx => hA x (List.mem_cons_of_mem _ hx)
      rw [diffCount_cons_aux, ih B ht hB]
      clear ih ht hA
      induction B with
      | nil => simp
      | cons b u ihu =>
        have hbn : b < n := hB b (List.mem_cons_self ..)
        have hu : ∀ x ∈ u, x < n := fun x hx => hB x (List.mem_cons_of_mem _ hx)
        have hrec := ihu hu
        rw [diffCount_cons_aux, diffCount_cons_aux, List.filter_cons, List.filter_cons]
        have hiff : (cdiff n a b == d) = (cdiff n b a == n - d) := by
          by_cases h : cdiff n a b = d
          · rw [beq_iff_eq.mpr h, beq_iff_eq.mpr ((cdiff_neg ha hbn hd1 hdn).mp h)]
          · have h2 : cdiff n b a ≠ n - d := fun hc => h ((cdiff_neg ha hbn hd1 hdn).mpr hc)
            rw [beq_false_of_ne h, beq_false_of_ne h2]
        rw [hiff]
        cases (cdiff n b a == n - d) <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
  exact hswap S S hb hb

/-- Sum of `diffCount n S d` over `d ∈ [0, ..., n-1]` equals `S.length * S.length`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumRange f k + f k

theorem sumRange_add (f g : Nat → Nat) (k : Nat) :
    sumRange (fun d => f d + g d) k = sumRange f k + sumRange g k := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih]; omega

theorem sumRange_const_indicator (n v : Nat) (hv : v < n) :
    sumRange (fun d => if v == d then 1 else 0) n = 1 := by
  have hgen : ∀ k, sumRange (fun d => if v == d then 1 else 0) k = if v < k then 1 else 0 := by
    intro k
    induction k with
    | zero => simp [sumRange]
    | succ k ih =>
      simp only [sumRange, ih]
      by_cases hvk : v < k
      · have hne : (v == k) = false := beq_false_of_ne (by omega)
        have hlt : v < k + 1 := by omega
        simp [hvk, hne, hlt]
      · by_cases hveq : v = k
        · subst hveq
          simp
        · have hne : (v == k) = false := beq_false_of_ne hveq
          have hnotlt : ¬(v < k + 1) := by omega
          simp [hvk, hne, hnotlt]
  rw [hgen n]
  simp [hv]

theorem sumRange_filter_cdiff {n : Nat} (hn : 0 < n) (a : Nat) (B : List Nat) :
    sumRange (fun d => (B.filter (fun b => cdiff n a b == d)).length) n = B.length := by
  induction B with
  | nil =>
    have : ∀ k, sumRange (fun _ => 0) k = 0 := by
      intro k; induction k with | zero => rfl | succ k ih => simp [sumRange, ih]
    simp [this]
  | cons b t ih =>
    have hstep : ∀ d, ((b :: t).filter (fun x => cdiff n a x == d)).length =
        (if cdiff n a b == d then 1 else 0) + (t.filter (fun x => cdiff n a x == d)).length := by
      intro d
      simp only [List.filter_cons]
      cases (cdiff n a b == d) <;> simp <;> omega
    have hfun : (fun d => ((b :: t).filter (fun x => cdiff n a x == d)).length) =
        (fun d => (if cdiff n a b == d then 1 else 0) + (t.filter (fun x => cdiff n a x == d)).length) :=
      funext hstep
    rw [hfun, sumRange_add, sumRange_const_indicator n (cdiff n a b) (Nat.mod_lt _ hn), ih]
    simp; omega

theorem sumRange_diffCount {n : Nat} (hn : 0 < n) (S : List Nat) :
    sumRange (diffCount n S) n = S.length * S.length := by
  have hgen : ∀ A : List Nat,
      sumRange (fun d => A.foldl (fun acc a => acc + (S.filter (fun b => cdiff n a b == d)).length) 0) n =
      A.length * S.length := by
    intro A
    induction A with
    | nil =>
      have : ∀ k, sumRange (fun _ => 0) k = 0 := by
        intro k; induction k with | zero => rfl | succ k ih => simp [sumRange, ih]
      simp [this]
    | cons a t ih =>
      have hfun : (fun d => (a :: t).foldl (fun acc x => acc + (S.filter (fun b => cdiff n x b == d)).length) 0) =
          (fun d => (S.filter (fun b => cdiff n a b == d)).length +
            t.foldl (fun acc x => acc + (S.filter (fun b => cdiff n x b == d)).length) 0) :=
        funext (fun d => diffCount_cons_aux n d S a t)
      rw [hfun, sumRange_add, sumRange_filter_cdiff hn a S, ih]
      simp [Nat.succ_mul]
      omega
  exact hgen S

/-- `diffCount n S 0 = S.length` when `S.Nodup` and `∀ a ∈ S, a < n`. -/
theorem diffCount_zero {n : Nat} {S : List Nat} (hn : 0 < n)
    (hnd : S.Nodup) (hb : ∀ a ∈ S, a < n) :
    diffCount n S 0 = S.length := by
  rw [diffCount_eq_rowDot hnd hb hn]
  unfold rowDot
  have : S.filter (fun a => S.contains ((a + 0) % n)) = S := by
    apply List.filter_eq_self.mpr
    intro a ha
    rw [Nat.add_zero, Nat.mod_eq_of_lt (hb a ha)]
    exact List.contains_iff_mem.mpr ha
  rw [this]

/-- Pairing identity for odd `n = 2m + 1`:
    `sumRange f (2m + 1) = f 0 + ∑_{j=0}^{m-1} (f (j+1) + f (2m - j))`. -/
theorem sumRange_odd_pair (f : Nat → Nat) (m : Nat) :
    sumRange f (2 * m + 1) = f 0 + sumRange (fun j => f (j + 1) + f (2 * m - j)) m := by
  -- Prove by induction on `k ≤ m`: sum over `[0, k]` plus `[2m+1-k, 2m]`
  have hshift : ∀ a b, sumRange f (a + b) = sumRange f a + sumRange (fun j => f (a + j)) b := by
    intro a b
    induction b with
    | zero => simp [sumRange]
    | succ b ih =>
      rw [← Nat.add_assoc, sumRange, sumRange, ih]
      omega
  have hrev : ∀ g : Nat → Nat, ∀ k,
      sumRange (fun j => g (k - 1 - j)) k = sumRange g k := by
    intro g k
    induction k generalizing g with
    | zero => rfl
    | succ k ih =>
      rw [sumRange]
      have h0 : k + 1 - 1 - k = 0 := by omega
      rw [h0]
      have h1 : sumRange (fun j => g (k + 1 - 1 - j)) k =
          sumRange (fun j => g ((k - 1 - j) + 1)) k := by
        have hcongr : ∀ r, r ≤ k →
            sumRange (fun j => g (k + 1 - 1 - j)) r = sumRange (fun j => g ((k - 1 - j) + 1)) r := by
          intro r hr
          induction r with
          | zero => rfl
          | succ r ihr =>
            simp only [sumRange]
            rw [ihr (by omega)]
            have heq : k + 1 - 1 - r = (k - 1 - r) + 1 := by omega
            rw [heq]
        exact hcongr k (Nat.le_refl k)
      rw [h1, ih (fun x => g (x + 1))]
      -- Now show `sumRange (fun x => g (x + 1)) k + g 0 = sumRange g (k + 1)`
      have hpull : ∀ r, g 0 + sumRange (fun x => g (x + 1)) r = sumRange g (r + 1) := by
        intro r
        induction r with
        | zero => simp [sumRange]
        | succ r ihr =>
          simp only [sumRange]
          rw [← Nat.add_assoc, ihr]
          rfl
      rw [Nat.add_comm, hpull k]
  have h1 : 2 * m + 1 = (1 + m) + m := by omega
  rw [h1, hshift (1 + m) m, hshift 1 m]
  have hsum1 : sumRange f 1 = f 0 := by simp [sumRange]
  rw [hsum1, sumRange_add]
  have hmid : sumRange (fun j => f (1 + j)) m = sumRange (fun j => f (j + 1)) m := by
    have hcongr : ∀ r, sumRange (fun j => f (1 + j)) r = sumRange (fun j => f (j + 1)) r := by
      intro r; induction r with | zero => rfl | succ r _ => simp only [sumRange, Nat.add_comm]
    exact hcongr m
  have htail : sumRange (fun j => f (1 + m + j)) m = sumRange (fun j => f (2 * m - j)) m := by
    rw [← hrev (fun j => f (1 + m + j)) m]
    have hcongr : ∀ r, r ≤ m →
        sumRange (fun j => f (1 + m + (m - 1 - j))) r = sumRange (fun j => f (2 * m - j)) r := by
      intro r hr
      induction r with
      | zero => rfl
      | succ r ihr =>
        simp only [sumRange]
        rw [ihr (by omega)]
        have heq : 1 + m + (m - 1 - r) = 2 * m - r := by omega
        rw [heq]
    exact hcongr m (Nat.le_refl m)
  rw [hmid, htail]
  omega

/-- If every term `g j` is divisible by `4`, then `sumRange g m % 4 = 0`. -/
theorem sumRange_mod4_zero (g : Nat → Nat) (m : Nat) (hg : ∀ j, j < m → g j % 4 = 0) :
    sumRange g m % 4 = 0 := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun j hj => hg j (by omega))
    have h2 := hg m (by omega)
    omega

/-- **Theorem 1 (Odd-Order Weight-Mod-4 Parity Obstruction)**:
    For every odd `n ≥ 1` and every orthogonal binary circulant support `S ⊆ ℤ/nℤ`,
    `|S| ≡ 1 (mod 4)`. -/
theorem odd_orth_wt_mod4 {n : Nat} {S : List Nat}
    (hodd : n % 2 = 1) (h : OrthSupport n S) :
    S.length % 4 = 1 := by
  have hn : 0 < n := by omega
  let m := n / 2
  have hnm : n = 2 * m + 1 := by omega
  have htot := sumRange_diffCount hn S
  have h0 := diffCount_zero hn h.nodup h.bound
  have htot' : sumRange (diffCount n S) (2 * m + 1) = S.length * S.length := by
    conv => lhs; rhs; rw [← hnm]
    exact htot
  rw [sumRange_odd_pair (diffCount n S) m, h0] at htot'
  have hdiv4 : sumRange (fun j => diffCount n S (j + 1) + diffCount n S (2 * m - j)) m % 4 = 0 := by
    apply sumRange_mod4_zero
    intro j hj
    have hd1 : 1 ≤ j + 1 := by omega
    have hdn : j + 1 < n := by omega
    have hsym := diffCount_symm h.nodup h.bound hd1 hdn
    have hsub : n - (j + 1) = 2 * m - j := by omega
    rw [hsub] at hsym
    have hev := h.even_diff (j + 1) hd1 hdn
    omega
  have hmul : S.length * S.length = S.length + sumRange (fun j => diffCount n S (j + 1) + diffCount n S (2 * m - j)) m := htot'.symm
  have hmod4 : (S.length * S.length - S.length) % 4 = 0 := by omega
  have hodd_len := h.odd_len
  -- Case split on `S.length % 4 ∈ {0, 1, 2, 3}`
  have hsq : (S.length * S.length) % 4 = ((S.length % 4) * (S.length % 4)) % 4 := by
    rw [Nat.mul_mod]
  have hrem : S.length % 4 = 1 ∨ S.length % 4 = 3 := by omega
  rcases hrem with h1 | h3
  · exact h1
  · -- If `w % 4 = 3`, then `(w * w) % 4 = 1`, so `(w * w - w) % 4 = 2 ≠ 0`
    exfalso
    rw [h3] at hsq
    have hge : S.length ≤ S.length * S.length := by
      cases hw : S.length with
      | zero => omega
      | succ k => exact Nat.le_mul_self (k + 1)
    omega

/-- **Corollary**: No weight-3 orthogonal binary circulant exists for any odd `n`. -/
theorem odd_no_wt3_orth {n : Nat} {S : List Nat}
    (hodd : n % 2 = 1) (h : OrthSupport n S) :
    S.length ≠ 3 := by
  have h4 := odd_orth_wt_mod4 hodd h
  omega

end Weight5OrthCirculants
