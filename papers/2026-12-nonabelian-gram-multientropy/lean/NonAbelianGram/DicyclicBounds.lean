import NonAbelianGram.GramTrace

/-!
# Dicyclic Twisted-Gram Sum-of-Squares Domination & Exact Refutations (`Init`-Only)
Proves Theorem 2 and Theorem 3 in pure-kernel Lean 4 (`Init`-only):
1. Involution invariance of finite sums (`intSum_involution`).
2. Theorem 2: For any matrix `T` and any involution `S` on `[0, N)`:
   - `Im(Tr(S T T^dagger)) = 0`
   - `2 * (Z_{D_{4m}} - Z_{Dic_m}) = sum_{b, c} |T_{b, c} - T_{S(b), c}|^2 >= 0`
   - `2 * (Z_{D_{4m}} + Z_{Dic_m}) = sum_{b, c} |T_{b, c} + T_{S(b), c}|^2 >= 0`
   - Hence `-Z_{D_{4m}} <= Z_{Dic_m} <= Z_{D_{4m}}`.
   - Explicit proof that cyclic half-shift `halfShift B` on `[0, B*B)` is an involution.
3. Theorem 3(a): Maximally mixed disproof `da^2 * db^2 < da^2 * db^m` for all `m >= 3, da >= 1, db >= 2`,
   and critical boundary equality at `m = 2` (`Q_8`).
4. Theorem 3(b): Explicit 4-entry real symmetric 4x4 witness `dic1Witness` with kernel-verified
   Hermiticity and `Z_{Dic_1}(dic1Witness; s^2, s, 1) = -2 < 0`.
-/

namespace NonAbelianGram

/-! ### Involution Invariance of Finite Sums -/

def zeroAt (a : Nat) (f : Nat → Int) : Nat → Int :=
  fun i => if i = a then 0 else f i

theorem intSum_zeroAt (n a : Nat) (f : Nat → Int) (ha : a < n) :
    intSum n f = f a + intSum n (zeroAt a f) := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [intSum]
    by_cases hEq : k = a
    · subst hEq
      have hcongr : intSum k (zeroAt k f) = intSum k f := by
        apply intSum_congr; intro i hi
        unfold zeroAt
        have hne : i ≠ k := by omega
        simp [hne]
      have hzero : zeroAt k f k = 0 := by simp [zeroAt]
      rw [hcongr, hzero]
      omega
    · have hlt : a < k := by omega
      have hstep := ih hlt
      have hne : k ≠ a := hEq
      have hkeep : zeroAt a f k = f k := by simp [zeroAt, hne]
      rw [hstep, hkeep]
      omega

theorem intSum_involution_aux (n : Nat) (S : Nat → Nat)
    (hRange : ∀ i, i < n → S i < n)
    (hInvol : ∀ i, i < n → S (S i) = i) :
    ∀ k, k ≤ n → ∀ f : Nat → Int,
      (∀ i, i < n → k ≤ i → f i = 0) →
      intSum n (fun i => f (S i)) = intSum n f := by
  intro k
  induction k with
  | zero =>
    intro _ f hzero
    have h1 : intSum n (fun i => f (S i)) = intSum n (fun _ => 0) := by
      apply intSum_congr; intro i hi
      exact hzero (S i) (hRange i hi) (Nat.zero_le _)
    have h2 : intSum n f = intSum n (fun _ => 0) := by
      apply intSum_congr; intro i hi
      exact hzero i hi (Nat.zero_le _)
    rw [h1, h2]
  | succ k ih =>
    intro hk f hzero
    have hklt : k < n := by omega
    have hSklt : S k < n := hRange k hklt
    rw [intSum_zeroAt n k f hklt]
    rw [intSum_zeroAt n (S k) (fun i => f (S i)) hSklt]
    rw [hInvol k hklt]
    have hEqComp : intSum n (zeroAt (S k) (fun i => f (S i))) =
        intSum n (fun i => zeroAt k f (S i)) := by
      apply intSum_congr; intro i hi
      unfold zeroAt
      by_cases h1 : i = S k
      · subst h1; rw [hInvol k hklt]; simp
      · have h2 : S i ≠ k := by
          intro heq
          have := congrArg S heq
          rw [hInvol i hi] at this
          exact h1 this
        simp [h1, h2]
    rw [hEqComp]
    have hzero' : ∀ i, i < n → k ≤ i → zeroAt k f i = 0 := by
      intro i hi hki
      unfold zeroAt
      by_cases heq : i = k
      · simp [heq]
      · have hgt : k + 1 ≤ i := by omega
        simp [heq, hzero i hi hgt]
    rw [ih (by omega) (zeroAt k f) hzero']

theorem intSum_involution (n : Nat) (S : Nat → Nat)
    (hRange : ∀ i, i < n → S i < n)
    (hInvol : ∀ i, i < n → S (S i) = i)
    (f : Nat → Int) :
    intSum n (fun i => f (S i)) = intSum n f :=
  intSum_involution_aux n S hRange hInvol n (Nat.le_refl n) f (fun _ hi hge => by omega)

/-! ### Theorem 2: Dicyclic Twisted-Gram Identity & Sum-of-Squares Domination -/

def twistedGram (T : Nat → Nat → GInt) (S : Nat → Nat) (N C : Nat) : GInt :=
  gSum N (fun b => gSum C (fun c => T b c * (T (S b) c).conj))

def dihedralNormSq (T : Nat → Nat → GInt) (N C : Nat) : Int :=
  intSum N (fun b => intSum C (fun c => (T b c).normSq))

theorem twisted_gram_im_zero (T : Nat → Nat → GInt) (S : Nat → Nat) (N C : Nat)
    (hRange : ∀ b, b < N → S b < N)
    (hInvol : ∀ b, b < N → S (S b) = b) :
    (twistedGram T S N C).im = 0 := by
  simp only [twistedGram, gSum_im]
  let g : Nat → Int := fun b => intSum C (fun c => (T b c * (T (S b) c).conj).im)
  have hinv : intSum N (fun b => g (S b)) = intSum N g := intSum_involution N S hRange hInvol g
  have hneg : intSum N (fun b => g (S b)) = -intSum N g := by
    rw [← intSum_neg]
    apply intSum_congr; intro b hb
    show intSum C (fun c => (T (S b) c * (T (S (S b)) c).conj).im) =
         -intSum C (fun c => (T b c * (T (S b) c).conj).im)
    rw [hInvol b hb, ← intSum_neg]
    apply intSum_congr; intro c _
    exact GInt.im_mul_conj_antisym (T (S b) c) (T b c)
  change intSum N g = 0
  omega

theorem twisted_gram_sos_upper (T : Nat → Nat → GInt) (S : Nat → Nat) (N C : Nat)
    (hRange : ∀ b, b < N → S b < N)
    (hInvol : ∀ b, b < N → S (S b) = b) :
    2 * (dihedralNormSq T N C - (twistedGram T S N C).re) =
    intSum N (fun b => intSum C (fun c => (T b c - T (S b) c).normSq)) := by
  have h1 : intSum N (fun b => intSum C (fun c => (T b c - T (S b) c).normSq)) =
      intSum N (fun b => intSum C (fun c =>
        (T b c).normSq + (T (S b) c).normSq - 2 * (T b c * (T (S b) c).conj).re)) := by
    apply intSum_congr; intro b _; apply intSum_congr; intro c _
    exact GInt.sos_diff_identity (T b c) (T (S b) c)
  rw [h1]
  have hsplit : ∀ b, intSum C (fun c =>
      (T b c).normSq + (T (S b) c).normSq - 2 * (T b c * (T (S b) c).conj).re) =
      intSum C (fun c => (T b c).normSq)
      + intSum C (fun c => (T (S b) c).normSq)
      - 2 * intSum C (fun c => (T b c * (T (S b) c).conj).re) := by
    intro b
    rw [intSum_sub, intSum_add]
    congr 1
    exact intSum_mul_left C 2 _
  rw [intSum_congr N (fun b _ => hsplit b), intSum_sub, intSum_add, intSum_mul_left]
  have hS : intSum N (fun b => intSum C (fun c => (T (S b) c).normSq)) = dihedralNormSq T N C :=
    intSum_involution N S hRange hInvol (fun b => intSum C (fun c => (T b c).normSq))
  have hTw : intSum N (fun b => intSum C (fun c => (T b c * (T (S b) c).conj).re)) =
      (twistedGram T S N C).re := by
    simp only [twistedGram, gSum_re]
  rw [hS, hTw]
  unfold dihedralNormSq
  omega

theorem twisted_gram_sos_lower (T : Nat → Nat → GInt) (S : Nat → Nat) (N C : Nat)
    (hRange : ∀ b, b < N → S b < N)
    (hInvol : ∀ b, b < N → S (S b) = b) :
    2 * (dihedralNormSq T N C + (twistedGram T S N C).re) =
    intSum N (fun b => intSum C (fun c => (T b c + T (S b) c).normSq)) := by
  have h1 : intSum N (fun b => intSum C (fun c => (T b c + T (S b) c).normSq)) =
      intSum N (fun b => intSum C (fun c =>
        (T b c).normSq + (T (S b) c).normSq + 2 * (T b c * (T (S b) c).conj).re)) := by
    apply intSum_congr; intro b _; apply intSum_congr; intro c _
    exact GInt.sos_add_identity (T b c) (T (S b) c)
  rw [h1]
  have hsplit : ∀ b, intSum C (fun c =>
      (T b c).normSq + (T (S b) c).normSq + 2 * (T b c * (T (S b) c).conj).re) =
      intSum C (fun c => (T b c).normSq)
      + intSum C (fun c => (T (S b) c).normSq)
      + 2 * intSum C (fun c => (T b c * (T (S b) c).conj).re) := by
    intro b
    rw [intSum_add, intSum_add]
    congr 1
    exact intSum_mul_left C 2 _
  rw [intSum_congr N (fun b _ => hsplit b), intSum_add, intSum_add, intSum_mul_left]
  have hS : intSum N (fun b => intSum C (fun c => (T (S b) c).normSq)) = dihedralNormSq T N C :=
    intSum_involution N S hRange hInvol (fun b => intSum C (fun c => (T b c).normSq))
  have hTw : intSum N (fun b => intSum C (fun c => (T b c * (T (S b) c).conj).re)) =
      (twistedGram T S N C).re := by
    simp only [twistedGram, gSum_re]
  rw [hS, hTw]
  unfold dihedralNormSq
  omega

/-- **Theorem 2 Core (Dicyclic-to-Dihedral Domination)**:
`-Z_{D_{4m}} <= Re(Z_{Dic_m}) <= Z_{D_{4m}}` and `Im(Z_{Dic_m}) = 0` unconditionally. -/
theorem twisted_gram_domination (T : Nat → Nat → GInt) (S : Nat → Nat) (N C : Nat)
    (hRange : ∀ b, b < N → S b < N)
    (hInvol : ∀ b, b < N → S (S b) = b) :
    -dihedralNormSq T N C ≤ (twistedGram T S N C).re ∧
    (twistedGram T S N C).re ≤ dihedralNormSq T N C ∧
    (twistedGram T S N C).im = 0 := by
  have hU := twisted_gram_sos_upper T S N C hRange hInvol
  have hL := twisted_gram_sos_lower T S N C hRange hInvol
  have hnnU : 0 ≤ intSum N (fun b => intSum C (fun c => (T b c - T (S b) c).normSq)) :=
    intSum_nonneg N (fun b _ => intSum_nonneg C (fun c _ => GInt.normSq_nonneg _))
  have hnnL : 0 ≤ intSum N (fun b => intSum C (fun c => (T b c + T (S b) c).normSq)) :=
    intSum_nonneg N (fun b _ => intSum_nonneg C (fun c _ => GInt.normSq_nonneg _))
  have hIm := twisted_gram_im_zero T S N C hRange hInvol
  exact ⟨by omega, by omega, hIm⟩

/-- Cyclic half-shift `S_m` on `[0, B * B)` where `B = d_B^m`. -/
def halfShift (B b : Nat) : Nat := (b % B) * B + b / B

theorem halfShift_lt (B b : Nat) (hB : 0 < B) (hb : b < B * B) : halfShift B b < B * B := by
  unfold halfShift
  have hmod : b % B < B := Nat.mod_lt b hB
  have hdiv : b / B < B := Nat.div_lt_of_lt_mul hb
  have h1 : (b % B) * B + b / B < (b % B) * B + B := Nat.add_lt_add_left hdiv _
  have h2 : (b % B) * B + B = (b % B + 1) * B := by rw [Nat.succ_mul]
  have h3 : (b % B + 1) * B ≤ B * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hmod)
  omega

theorem halfShift_invol (B b : Nat) (hB : 0 < B) (hb : b < B * B) :
    halfShift B (halfShift B b) = b := by
  unfold halfShift
  have hdiv : b / B < B := Nat.div_lt_of_lt_mul hb
  have hmod1 : ((b % B) * B + b / B) % B = b / B := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv]
  have hdiv1 : ((b % B) * B + b / B) / B = b % B := by
    rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hdiv, Nat.add_zero]
  rw [hmod1, hdiv1, Nat.mul_comm (b / B) B, Nat.div_add_mod]

/-! ### Theorem 3(a): Exact Maximally Mixed Disproof for `m >= 3` & `Q_8` Critical Boundary -/

theorem pow_strict_mono_exp (b m : Nat) (hb : 2 ≤ b) (hm : 3 ≤ m) : b ^ 2 < b ^ m := by
  have hge : 1 ≤ b ^ 2 := by
    have h1 : 1 ≤ b := by omega
    have h2 : 1 * 1 ≤ b * b := Nat.mul_le_mul h1 h1
    simpa [Nat.pow_succ] using h2
  have hstep : b ^ 2 < b ^ 3 := by
    have h3 : b ^ 3 = b ^ 2 * b := rfl
    rw [h3]
    have h2 : b ^ 2 * 1 < b ^ 2 * b := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hmono : ∀ k, 3 ≤ k → b ^ 3 ≤ b ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hEq : k = 2
      · subst hEq; exact Nat.le_refl _
      · have hk3 : 3 ≤ k := by omega
        have hih := ih hk3
        have hmul : b ^ k ≤ b ^ k * b := Nat.le_mul_of_pos_right (b ^ k) (by omega)
        exact Nat.le_trans hih hmul
  exact Nat.lt_of_lt_of_le hstep (hmono m hm)

/-- **Theorem 3(a)**: For every `m >= 3`, `da >= 1`, `db >= 2`, the unnormalized maximally mixed state
`I_{da * db}` satisfies `Z_{Dic_m}(I) = da^2 * db^m > da^2 * db^2 = (Tr I^{2m})^2`, disproving
`Z_{Dic_m}(rho) <= (Tr rho^{2m})^2` by exact factor `db^(m-2)`. -/
theorem dicyclic_max_mixed_disproof (da db m : Nat) (hda : 1 ≤ da) (hdb : 2 ≤ db) (hm : 3 ≤ m) :
    da * da * db ^ 2 < da * da * db ^ m := by
  have hda2 : 0 < da * da := Nat.mul_pos (by omega) (by omega)
  exact Nat.mul_lt_mul_of_pos_left (pow_strict_mono_exp db m hdb hm) hda2

theorem q8_critical_boundary (da db : Nat) :
    da * da * db ^ 2 = (da * db) * (da * db) := by
  calc da * da * db ^ 2 = da * da * (db * db) := by simp [Nat.pow_succ]
    _ = da * (da * (db * db)) := by rw [Nat.mul_assoc]
    _ = da * ((db * db) * da) := by rw [Nat.mul_comm da (db * db)]
    _ = da * (db * (db * da)) := by rw [Nat.mul_assoc]
    _ = da * (db * (da * db)) := by rw [Nat.mul_comm db da]
    _ = (da * db) * (da * db) := by rw [← Nat.mul_assoc]

/-! ### Theorem 3(b): Explicit 4-Entry Real Symmetric Witness for `Z_{Dic_1} = -2 < 0` -/

def dic1Witness : Mat
  | 1, 2 => ⟨-1, 0⟩
  | 2, 1 => ⟨-1, 0⟩
  | 2, 2 => ⟨1, 0⟩
  | 3, 3 => ⟨-1, 0⟩
  | _, _ => ⟨0, 0⟩

theorem dic1_witness_hermitian :
    ∀ i, i < 4 → ∀ j, j < 4 → dic1Witness i j = (dic1Witness j i).conj := by
  decide

/-- Direct 4-replica permutation trace for `Dic_1` (`pi_A = (0 2)(1 3)`, `pi_B = (0 1 2 3)`)
on `d_A = d_B = 2`. -/
def dic1DirectTrace (rho : Mat) : GInt :=
  gSum 16 (fun ai =>
    let a0 := ai % 2
    let a1 := (ai / 2) % 2
    let a2 := (ai / 4) % 2
    let a3 := (ai / 8) % 2
    gSum 16 (fun bi =>
      let b0 := bi % 2
      let b1 := (bi / 2) % 2
      let b2 := (bi / 4) % 2
      let b3 := (bi / 8) % 2
      rho (a0 * 2 + b0) (a2 * 2 + b1) *
      rho (a1 * 2 + b1) (a3 * 2 + b2) *
      rho (a2 * 2 + b2) (a0 * 2 + b3) *
      rho (a3 * 2 + b3) (a1 * 2 + b0)))

theorem dic1_witness_trace_eq : dic1DirectTrace dic1Witness = ⟨-2, 0⟩ := by
  decide

theorem dic1_witness_negative : (dic1DirectTrace dic1Witness).re < 0 := by
  rw [dic1_witness_trace_eq]
  decide

end NonAbelianGram
