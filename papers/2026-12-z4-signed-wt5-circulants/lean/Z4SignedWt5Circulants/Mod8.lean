import Z4SignedWt5Circulants.Spec

namespace Z4SignedWt5Circulants

/-- Sum of `f d` for `d = 0, 1, ..., k - 1`. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumRange k f + f k

theorem sumRange_zero (k : Nat) : sumRange k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]

theorem sumRange_congr {k : Nat} {f g : Nat → Int} (h : ∀ d, d < k → f d = g d) :
    sumRange k f = sumRange k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun d hd => h d (by omega)), h k (by omega)]

theorem sumRange_add (k : Nat) (f g : Nat → Int) :
    sumRange k (fun d => f d + g d) = sumRange k f + sumRange k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_indicator (k c : Nat) (v : Int) :
    sumRange k (fun d => if c = d then v else 0) = if c < k then v else 0 := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    by_cases hck : c < k
    · have hne : c ≠ k := by omega
      have hlt : c < k + 1 := by omega
      simp [hck, hne, hlt]
    · by_cases heq : c = k
      · subst heq; simp
      · have hlt : ¬ (c < k + 1) := by omega
        simp [hck, heq, hlt]

theorem sumRange_sumInt (k : Nat) (L : List α) (f : Nat → α → Int) :
    sumRange k (fun d => sumInt L (fun x => f d x)) =
    sumInt L (fun x => sumRange k (fun d => f d x)) := by
  induction L with
  | nil => simp [sumInt_nil, sumRange_zero]
  | cons x xs ih =>
    simp only [sumInt_cons, sumRange_add, ih]

/-- Double-counting identity: `(∑ ε_s)^2 = ∑_{d=0}^{n-1} c_d`. -/
theorem sumRange_autocorr_eq_sq (n : Nat) (L : List (Nat × Int)) (hv : ValidSigned n L) :
    sumRange n (fun d => autocorr n L d) = (sumInt L Prod.snd) * (sumInt L Prod.snd) := by
  unfold autocorr
  rw [sumRange_sumInt]
  have h1 : ∀ p ∈ L,
      sumRange n (fun d => sumInt L fun q => if cdiff n p.1 q.1 = d then p.2 * q.2 else 0) =
      p.2 * sumInt L Prod.snd := by
    intro p hp
    rw [sumRange_sumInt]
    have h2 : ∀ q ∈ L,
        sumRange n (fun d => if cdiff n p.1 q.1 = d then p.2 * q.2 else 0) = p.2 * q.2 := by
      intro q hq
      rw [sumRange_indicator]
      have hlt : cdiff n p.1 q.1 < n := Nat.mod_lt _ hv.hn
      simp [hlt]
    rw [sumInt_congr h2, sumInt_mul_left]
  rw [sumInt_congr h1, sumInt_mul_right]

theorem sumRange_shift (a b : Nat) (f : Nat → Int) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h, sumRange, ih, sumRange]
    omega

theorem sumRange_rev (k : Nat) (f : Nat → Int) :
    sumRange k (fun i => f (k - 1 - i)) = sumRange k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : sumRange (k + 1) (fun i => f (k + 1 - 1 - i)) =
        sumRange (1 + k) (fun i => f (k - i)) := by
      have hlen : k + 1 = 1 + k := by omega
      rw [hlen]
      apply sumRange_congr; intro i _; congr 1; omega
    rw [h1, sumRange_shift 1 k (fun i => f (k - i))]
    have h0 : sumRange 1 (fun i => f (k - i)) = f k := by simp [sumRange]
    have htail : sumRange k (fun i => f (k - (1 + i))) = sumRange k (fun i => f (k - 1 - i)) := by
      apply sumRange_congr; intro i _; congr 1; omega
    rw [h0, htail, ih, sumRange]
    omega

/-- Pairing decomposition for odd `n = 2*m + 1`:
    `∑_{d=0}^{2m} c_d = c_0 + 2 * ∑_{d=1}^{m} c_d`. -/
theorem sumRange_odd_pair (m : Nat) (f : Nat → Int)
    (hsym : ∀ d, 1 ≤ d → d ≤ m → f (2 * m + 1 - d) = f d) :
    sumRange (2 * m + 1) f = f 0 + 2 * sumRange m (fun i => f (i + 1)) := by
  have h1 : 2 * m + 1 = (1 + m) + m := by omega
  rw [h1, sumRange_shift (1 + m) m f, sumRange_shift 1 m f]
  have h0 : sumRange 1 f = f 0 := by simp [sumRange]
  rw [h0]
  have hmid : sumRange m (fun i => f (1 + i)) = sumRange m (fun i => f (i + 1)) := by
    apply sumRange_congr; intro i _; congr 1; omega
  have htop : sumRange m (fun i => f (1 + m + i)) = sumRange m (fun i => f (i + 1)) := by
    rw [← sumRange_rev m (fun i => f (i + 1))]
    apply sumRange_congr
    intro i hi
    have hd1 : 1 ≤ m - i := by omega
    have hdm : m - i ≤ m := by omega
    have heq1 : 1 + m + i = 2 * m + 1 - (m - i) := by omega
    have heq2 : m - 1 - i + 1 = m - i := by omega
    rw [heq1, heq2, hsym (m - i) hd1 hdm]
  rw [hmid, htop]
  omega

/-- Pairing decomposition for even `n = 2*m` (`m ≥ 1`):
    `∑_{d=0}^{2m-1} c_d = c_0 + c_m + 2 * ∑_{d=1}^{m-1} c_d`. -/
theorem sumRange_even_pair (m : Nat) (hm : 1 ≤ m) (f : Nat → Int)
    (hsym : ∀ d, 1 ≤ d → d < m → f (2 * m - d) = f d) :
    sumRange (2 * m) f = f 0 + f m + 2 * sumRange (m - 1) (fun i => f (i + 1)) := by
  have h1 : 2 * m = (m + 1) + (m - 1) := by omega
  rw [h1, sumRange_shift (m + 1) (m - 1) f]
  have hm_eq : m = 1 + (m - 1) := by omega
  have hlow : sumRange (m + 1) f = f 0 + sumRange (m - 1) (fun i => f (i + 1)) + f m := by
    rw [sumRange]
    have h0 : sumRange 1 f = f 0 := by simp [sumRange]
    have hmid : sumRange (m - 1) (fun i => f (1 + i)) = sumRange (m - 1) (fun i => f (i + 1)) := by
      apply sumRange_congr; intro i _; congr 1; omega
    have hlen : sumRange m f = f 0 + sumRange (m - 1) (fun i => f (i + 1)) := by
      conv => lhs; rw [hm_eq]
      rw [sumRange_shift 1 (m - 1) f, h0, hmid]
    rw [hlen]
  have htop : sumRange (m - 1) (fun i => f (m + 1 + i)) = sumRange (m - 1) (fun i => f (i + 1)) := by
    rw [← sumRange_rev (m - 1) (fun i => f (i + 1))]
    apply sumRange_congr
    intro i hi
    have hd1 : 1 ≤ m - 1 - i := by omega
    have hdm : m - 1 - i < m := by omega
    have heq1 : m + 1 + i = 2 * m - (m - 1 - i) := by omega
    have heq2 : m - 1 - 1 - i + 1 = m - 1 - i := by omega
    rw [heq1, heq2, hsym (m - 1 - i) hd1 hdm]
  rw [hlow, htop]
  omega

theorem sumRange_mod4_zero (k : Nat) (f : Nat → Int) (h : ∀ d, d < k → f d % 4 = 0) :
    sumRange k f % 4 = 0 := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun d hd => h d (by omega))
    have h2 := h k (by omega)
    omega

theorem sumInt_unit_parity (L : List (Nat × Int)) (hu : ∀ p ∈ L, p.2 = 1 ∨ p.2 = -1) :
    (sumInt L Prod.snd - (L.length : Int)) % 2 = 0 := by
  induction L with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [sumInt_cons, List.length_cons]
    have hx := hu x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))
    rcases hx with h | h <;> omega

theorem odd_sq_mod8 (k : Int) (h : k % 2 = 1) : (k * k) % 8 = 1 := by
  rw [Int.mul_emod]
  have h1 : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by omega
  rcases h1 with h1 | h1 | h1 | h1 <;> rw [h1] <;> decide

/-- Theorem 1: For every odd `n ≥ 1`, every signed orthogonal circulant over `ℤ/4ℤ`
    satisfies `wt(f) ≡ 1 (mod 8)`. -/
theorem odd_signed_orth_wt_mod8 (n : Nat) (L : List (Nat × Int))
    (hodd : n % 2 = 1) (ho : SignedOrth n L) : L.length % 8 = 1 := by
  let m := n / 2
  have hn : n = 2 * m + 1 := by omega
  have hsq : sumRange (2 * m + 1) (fun d => autocorr n L d) = sumInt L Prod.snd * sumInt L Prod.snd := by
    rw [← hn]; exact sumRange_autocorr_eq_sq n L ho.toValidSigned
  have hpair := sumRange_odd_pair m (fun d => autocorr n L d) (by
    intro d hd1 hdm
    have hdn : d < n := by omega
    have heq : 2 * m + 1 - d = n - d := by omega
    rw [heq]
    exact autocorr_symm n L ho.toValidSigned d hd1 hdn)
  have hsum4 : sumRange m (fun i => autocorr n L (i + 1)) % 4 = 0 := by
    apply sumRange_mod4_zero
    intro i hi
    exact ho.cd_mod4 (i + 1) (by omega) (by omega)
  have hc0 : autocorr n L 0 = (L.length : Int) := autocorr_zero_eq_length n L ho.toValidSigned
  have hpar := sumInt_unit_parity L ho.unit
  have hlen_odd : (L.length : Int) % 2 = 1 := by
    have := ho.c0_mod4
    rw [hc0] at this
    omega
  have hs_odd : sumInt L Prod.snd % 2 = 1 := by omega
  have hsq8 := odd_sq_mod8 (sumInt L Prod.snd) hs_odd
  rw [hpair, hc0] at hsq
  have hmod8 : (L.length : Int) % 8 = 1 := by omega
  omega

/-- Corollary 1a: No weight-3 signed orthogonal circulant over `ℤ/4ℤ` exists for odd `n`. -/
theorem odd_no_wt3_z4 (n : Nat) (L : List (Nat × Int))
    (hodd : n % 2 = 1) (ho : SignedOrth n L) : L.length ≠ 3 := by
  have h := odd_signed_orth_wt_mod8 n L hodd ho
  omega

/-- Corollary 1b: No weight-5 signed orthogonal circulant over `ℤ/4ℤ` exists for odd `n`. -/
theorem odd_no_wt5_z4 (n : Nat) (L : List (Nat × Int))
    (hodd : n % 2 = 1) (ho : SignedOrth n L) : L.length ≠ 5 := by
  have h := odd_signed_orth_wt_mod8 n L hodd ho
  omega

/-- Corollary 1c: No weight-7 signed orthogonal circulant over `ℤ/4ℤ` exists for odd `n`. -/
theorem odd_no_wt7_z4 (n : Nat) (L : List (Nat × Int))
    (hodd : n % 2 = 1) (ho : SignedOrth n L) : L.length ≠ 7 := by
  have h := odd_signed_orth_wt_mod8 n L hodd ho
  omega

/-- Theorem 2 (part 1): For even `n = 2*m ≥ 2` and any signed orthogonal circulant over `ℤ/4ℤ`
    of weight `w ≡ 5 (mod 8)`, the antipodal autocorrelation satisfies `c_m ≡ 4 (mod 8)`. -/
theorem even_wt5_mod8_autocorr_mid (m : Nat) (hm : 1 ≤ m) (L : List (Nat × Int))
    (ho : SignedOrth (2 * m) L) (hw : L.length % 8 = 5) :
    autocorr (2 * m) L m % 8 = 4 := by
  have hsq := sumRange_autocorr_eq_sq (2 * m) L ho.toValidSigned
  have hpair := sumRange_even_pair m hm (fun d => autocorr (2 * m) L d) (by
    intro d hd1 hdm
    exact autocorr_symm (2 * m) L ho.toValidSigned d hd1 (by omega))
  have hsum4 : sumRange (m - 1) (fun i => autocorr (2 * m) L (i + 1)) % 4 = 0 := by
    apply sumRange_mod4_zero
    intro i hi
    exact ho.cd_mod4 (i + 1) (by omega) (by omega)
  have hc0 : autocorr (2 * m) L 0 = (L.length : Int) := autocorr_zero_eq_length (2 * m) L ho.toValidSigned
  have hpar := sumInt_unit_parity L ho.unit
  have hs_odd : sumInt L Prod.snd % 2 = 1 := by omega
  have hsq8 := odd_sq_mod8 (sumInt L Prod.snd) hs_odd
  omega

end Z4SignedWt5Circulants
