import UniversalKDeck.MagnusAlgebra

/-!
# Node 2: Universal Commutator Lifting Lemma & Left-Normed Switch Family

Pure `Init` formalization of:
1. Base degree-2 commutator pair `(a₁^{x₁} a₂^{x₂}, a₂^{x₂} a₁^{x₁})` with exact length
   `x₁ + x₂` and degree-2 Magnus delta `x₁ x₂ [a₁, a₂] (mod I^3)`.
2. Universal Commutator Lifting Lemma: for any `j ≥ 2`, equal-length `(P₊, P₋)` with
   `μ(P₊) - μ(P₋) ≡ Δ (mod I^{j+1})` (`Δ ∈ I^j`), any `b ∈ Fin q`, and any `e : Nat`,
   `C₊ = P₊ b^e P₋ P₋ P₊` and `C₋ = P₋ b^e P₊ P₊ P₋` satisfy
   `|C₊| = |C₋| = 4|P₊| + e` and `μ(C₊) - μ(C₋) ≡ e [Δ, b] (mod I^{j+2})`.
3. Inductive Left-Normed Switch Family `(W₊, W₋)` for any tuple `(a₁, a₂, b₁, ..., b_m)`
   and positive weights `(x₁, x₂, e₁, ..., e_m)`, realizing `(x₁ x₂ ∏ e_r) [...[[a₁,a₂],b₁],...,b_m]`
   at degree `m + 2` with exact length `switchLenAux (x₁ + x₂) [(b₁,e₁), ..., (b_m,e_m)]`.
-/


namespace UniversalKDeck

namespace Series

theorem add_assoc {q : Nat} (f g h : Series q) :
    add (add f g) h = add f (add g h) := by
  funext u; simp [add]; omega

theorem add_comm {q : Nat} (f g : Series q) : add f g = add g f := by
  funext u; simp [add]; omega

theorem add_zero {q : Nat} (f : Series q) : add f zero = f := by
  funext u; simp [add, zero]

theorem zero_add {q : Nat} (f : Series q) : add zero f = f := by
  funext u; simp [add, zero]

theorem add_sub_cancel {q : Nat} (f g : Series q) : add g (sub f g) = f := by
  funext u; simp [add, sub]; omega

theorem sub_eq_zero_of_eqMod {q : Nat} {d : Nat} {f g : Series q} (h : EqMod d f g) :
    InIdeal d (sub f g) :=
  eqMod_iff_sub_inIdeal.mp h

theorem inIdeal_of_eqMod {q : Nat} {d : Nat} {f g : Series q}
    (heq : EqMod d f g) (hg : InIdeal d g) : InIdeal d f :=
  fun u hu => by rw [heq u hu, hg u hu]

theorem eqMod_mul_of_inIdeal {q : Nat} {d₁ d₂ : Nat} {a₁ a₂ b₁ b₂ : Series q}
    (ha : EqMod (d₁ + 1) a₁ a₂) (hb : EqMod (d₂ + 1) b₁ b₂)
    (ha₂ : InIdeal d₁ a₂) (hb₁ : InIdeal d₂ b₁) :
    EqMod (d₁ + d₂ + 1) (mul a₁ b₁) (mul a₂ b₂) := by
  have hsub : sub (mul a₁ b₁) (mul a₂ b₂) =
      add (mul (sub a₁ a₂) b₁) (mul a₂ (sub b₁ b₂)) := by
    funext u
    simp only [sub, add, mul]
    rw [← list_sum_map_sub_int, ← list_sum_map_add_int]
    apply list_sum_map_congr_int
    intro p _
    rw [Int.sub_mul, Int.mul_sub]
    omega
  rw [eqMod_iff_sub_inIdeal, hsub]
  apply inIdeal_add
  · have h1 := inIdeal_mul (eqMod_iff_sub_inIdeal.mp ha) hb₁
    exact inIdeal_of_le (by omega) h1
  · have h2 := inIdeal_mul ha₂ (eqMod_iff_sub_inIdeal.mp hb)
    exact inIdeal_of_le (by omega) h2

theorem eqMod_comm_of_inIdeal {q : Nat} {d₁ d₂ : Nat} {a₁ a₂ b₁ b₂ : Series q}
    (ha : EqMod (d₁ + 1) a₁ a₂) (hb : EqMod (d₂ + 1) b₁ b₂)
    (ha₁ : InIdeal d₁ a₁) (ha₂ : InIdeal d₁ a₂)
    (hb₁ : InIdeal d₂ b₁) (hb₂ : InIdeal d₂ b₂) :
    EqMod (d₁ + d₂ + 1) (comm a₁ b₁) (comm a₂ b₂) := by
  unfold comm
  apply eqMod_sub
  · exact eqMod_mul_of_inIdeal ha hb ha₂ hb₁
  · have h := eqMod_mul_of_inIdeal hb ha hb₂ ha₁
    exact eqMod_of_le (by omega) h

theorem inIdeal_comm {q : Nat} {d₁ d₂ : Nat} {a b : Series q}
    (ha : InIdeal d₁ a) (hb : InIdeal d₂ b) : InIdeal (d₁ + d₂) (comm a b) := by
  unfold comm
  apply inIdeal_sub
  · exact inIdeal_mul ha hb
  · exact inIdeal_of_le (by omega) (inIdeal_mul hb ha)

theorem comm_smul_left {q : Nat} (c : Int) (f g : Series q) :
    comm (smul c f) g = smul c (comm f g) := by
  unfold comm
  rw [smul_mul, mul_smul]
  funext u; simp [sub, smul, Int.mul_sub]

theorem comm_smul_right {q : Nat} (c : Int) (f g : Series q) :
    comm f (smul c g) = smul c (comm f g) := by
  unfold comm
  rw [mul_smul, smul_mul]
  funext u; simp [sub, smul, Int.mul_sub]

theorem inIdeal_mul_right {q : Nat} {d : Nat} {f g : Series q}
    (hf : InIdeal d f) : InIdeal d (mul f g) := by
  have h0 : InIdeal 0 g := fun _ h => absurd h (Nat.not_lt_zero _)
  exact inIdeal_of_le (by omega) (inIdeal_mul hf h0)

theorem inIdeal_mul_left {q : Nat} {d : Nat} {f g : Series q}
    (hg : InIdeal d g) : InIdeal d (mul f g) := by
  have h0 : InIdeal 0 f := fun _ h => absurd h (Nat.not_lt_zero _)
  exact inIdeal_of_le (by omega) (inIdeal_mul h0 hg)

/-- Key truncation helper: `(1 + x)` multiplied by `d ∈ I^j` equals `d + x*d` mod `I^{j+2}`
    when we only drop terms with `≥ 2` factors in `I^1`. More generally, for `R, B₁ ∈ I^1`,
    `(1 + R) * (1 + R) ≡ 1 + 2R (mod I^2)`. -/
theorem one_add_mul_one_add_eqMod2 {q : Nat} {x y : Series q}
    (hx : InIdeal 1 x) (hy : InIdeal 1 y) :
    EqMod 2 (mul (add one x) (add one y)) (add one (add x y)) := by
  rw [mul_add, add_mul, add_mul, one_mul, one_mul, mul_one]
  intro u hu
  have hxy : mul x y u = 0 := inIdeal_mul hx hy u hu
  simp only [add]
  omega

/-- Pointwise evaluation of a linear combination of products when `D ∈ I^j` (`j ≥ 2`),
    `R ∈ I^1`, `B₁ ∈ I^1`. This is the core cancellation identity of the Universal
    Commutator Lifting Lemma:
      `(P+D) B P P (P+D) - P B (P+D) (P+D) P ≡ D B₁ - B₁ D (mod I^{j+2})`
    where `P = 1 + R` and `B = 1 + B₁`. -/
theorem commutator_lift_algebra {q : Nat} (j : Nat) (hj : 2 ≤ j)
    (R B₁ D : Series q) (hR : InIdeal 1 R) (hB₁ : InIdeal 1 B₁) (hD : InIdeal j D) :
    let P := add one R
    let P' := add P D
    let B := add one B₁
    let Cpos := mul (mul (mul (mul P' B) P) P) P'
    let Cneg := mul (mul (mul (mul P B) P') P') P
    EqMod (j + 2) (sub Cpos Cneg) (comm D B₁) := by
  intro P P' B Cpos Cneg
  -- Step 1: Drop all terms with ≥ 2 factors of D (each lies in I^{2j} ⊆ I^{j+2}).
  have hD2 : ∀ (X Y Z : Series q), InIdeal (j + 2) (mul (mul (mul (mul D X) Y) Z) D) := by
    intro X Y Z
    have h1 : InIdeal j (mul (mul (mul D X) Y) Z) :=
      inIdeal_mul_right (inIdeal_mul_right (inIdeal_mul_right hD))
    exact inIdeal_of_le (by omega) (inIdeal_mul h1 hD)
  have hD2mid : ∀ (X Y Z : Series q), InIdeal (j + 2) (mul (mul (mul (mul X Y) D) D) Z) := by
    intro X Y Z
    have h1 : InIdeal (j + j) (mul D D) := inIdeal_mul hD hD
    have h2 : InIdeal (j + j) (mul (mul (mul X Y) D) D) := by
      rw [mul_assoc (mul X Y) D D]
      exact inIdeal_mul_left h1
    exact inIdeal_of_le (by omega) (inIdeal_mul_right h2)
  have hCpos_lin : EqMod (j + 2) Cpos
      (add (add (mul (mul (mul (mul P B) P) P) P) (mul (mul (mul (mul D B) P) P) P))
           (mul (mul (mul (mul P B) P) P) D)) := by
    have hexp : Cpos =
        add (add (mul (mul (mul (mul P B) P) P) P) (mul (mul (mul (mul D B) P) P) P))
            (add (mul (mul (mul (mul P B) P) P) D) (mul (mul (mul (mul D B) P) P) D)) := by
      dsimp only [Cpos, P']
      simp only [add_mul, mul_add]
    rw [hexp]
    intro u hu
    have h0 := hD2 B P P u hu
    simp only [add]
    omega
  have hCneg_lin : EqMod (j + 2) Cneg
      (add (add (mul (mul (mul (mul P B) P) P) P) (mul (mul (mul (mul P B) D) P) P))
           (mul (mul (mul (mul P B) P) D) P)) := by
    have hexp : Cneg =
        add (add (mul (mul (mul (mul P B) P) P) P) (mul (mul (mul (mul P B) D) P) P))
            (add (mul (mul (mul (mul P B) P) D) P) (mul (mul (mul (mul P B) D) D) P)) := by
      dsimp only [Cneg, P']
      simp only [add_mul, mul_add]
    rw [hexp]
    intro u hu
    have h0 := hD2mid P B P u hu
    simp only [add]
    omega
  -- Step 2: Expand each of the 4 linear-in-D terms modulo I^{j+2} using P = 1 + R, B = 1 + B₁.
  have hP2 : EqMod 2 (mul P P) (add one (add R R)) :=
    one_add_mul_one_add_eqMod2 hR hR
  have hPB : EqMod 2 (mul P B) (add one (add R B₁)) :=
    one_add_mul_one_add_eqMod2 hR hB₁
  have hBP : EqMod 2 (mul B P) (add one (add B₁ R)) :=
    one_add_mul_one_add_eqMod2 hB₁ hR
  have hP3 : EqMod 2 (mul (mul P P) P) (add one (add (add R R) R)) := by
    have h := eqMod_mul hP2 (eqMod_refl 2 P)
    have h' := one_add_mul_one_add_eqMod2 (inIdeal_add hR hR) hR
    exact eqMod_trans h h'
  have hBP3 : EqMod 2 (mul B (mul (mul P P) P)) (add one (add B₁ (add (add R R) R))) := by
    have h := eqMod_mul (eqMod_refl 2 B) hP3
    have h' := one_add_mul_one_add_eqMod2 hB₁ (inIdeal_add (inIdeal_add hR hR) hR)
    exact eqMod_trans h h'
  have hPBPP : EqMod 2 (mul (mul (mul P B) P) P) (add one (add (add R B₁) (add R R))) := by
    have h := eqMod_mul hPB hP2
    have h' := one_add_mul_one_add_eqMod2 (inIdeal_add hR hB₁) (inIdeal_add hR hR)
    have hassoc : mul (mul (mul P B) P) P = mul (mul P B) (mul P P) := by
      rw [mul_assoc]
    rw [hassoc]
    exact eqMod_trans h h'
  have hPBP : EqMod 2 (mul (mul P B) P) (add one (add (add R B₁) R)) := by
    have h := eqMod_mul hPB (eqMod_refl 2 P)
    have h' := one_add_mul_one_add_eqMod2 (inIdeal_add hR hB₁) hR
    exact eqMod_trans h h'
  -- Helper: if A ≡ 1 + X (mod I^2) and B ≡ 1 + Y (mod I^2) with X, Y ∈ I^1,
  -- then A * D * B ≡ D + X*D + D*Y (mod I^{j+2}).
  have hSandwich : ∀ (A B' X Y : Series q),
      EqMod 2 A (add one X) → EqMod 2 B' (add one Y) →
      InIdeal 1 X → InIdeal 1 Y →
      EqMod (j + 2) (mul (mul A D) B') (add D (add (mul X D) (mul D Y))) := by
    intro A B' X Y hA hB' hX hY
    have h1 : EqMod (j + 2) (mul A D) (mul (add one X) D) := by
      rw [eqMod_iff_sub_inIdeal, ← sub_mul]
      exact inIdeal_of_le (by omega) (inIdeal_mul (eqMod_iff_sub_inIdeal.mp hA) hD)
    have hAD_in : InIdeal j (mul (add one X) D) := inIdeal_mul_left hD
    have h2 : EqMod (j + 2) (mul (mul A D) B') (mul (mul (add one X) D) (add one Y)) := by
      have h2a : EqMod (j + 2) (mul (mul A D) B') (mul (mul (add one X) D) B') :=
        eqMod_mul h1 (eqMod_refl (j + 2) B')
      have h2b : EqMod (j + 2) (mul (mul (add one X) D) B') (mul (mul (add one X) D) (add one Y)) := by
        rw [eqMod_iff_sub_inIdeal, ← mul_sub]
        exact inIdeal_of_le (by omega) (inIdeal_mul hAD_in (eqMod_iff_sub_inIdeal.mp hB'))
      exact eqMod_trans h2a h2b
    have h3 : EqMod (j + 2) (mul (mul (add one X) D) (add one Y))
        (add D (add (mul X D) (mul D Y))) := by
      rw [add_mul, one_mul, mul_add, mul_one, add_mul]
      intro u hu
      have hXDY : mul (mul X D) Y u = 0 := by
        have h1' : InIdeal (1 + j) (mul X D) := inIdeal_mul hX hD
        have h2' : InIdeal (1 + j + 1) (mul (mul X D) Y) := inIdeal_mul h1' hY
        exact h2' u (by omega)
      simp only [add]
      omega
    exact eqMod_trans h2 h3
  -- Apply hSandwich to each of the 4 terms:
  have hT1 : EqMod (j + 2) (mul (mul (mul (mul D B) P) P) P)
      (add D (add (mul zero D) (mul D (add B₁ (add (add R R) R))))) := by
    have hassoc : mul (mul (mul (mul D B) P) P) P = mul (mul one D) (mul B (mul (mul P P) P)) := by
      rw [one_mul, mul_assoc D B P, mul_assoc D (mul B P) P, mul_assoc D (mul (mul B P) P) P,
          mul_assoc B P P, mul_assoc B (mul P P) P]
    rw [hassoc]
    exact hSandwich one (mul B (mul (mul P P) P)) zero (add B₁ (add (add R R) R))
      (fun u _ => by simp [add, zero]) hBP3
      (fun _ _ => rfl) (inIdeal_add hB₁ (inIdeal_add (inIdeal_add hR hR) hR))
  have hT2 : EqMod (j + 2) (mul (mul (mul (mul P B) P) P) D)
      (add D (add (mul (add (add R B₁) (add R R)) D) (mul D zero))) := by
    have hassoc : mul (mul (mul (mul P B) P) P) D = mul (mul (mul (mul (mul P B) P) P) D) one := by
      rw [mul_one]
    rw [hassoc]
    exact hSandwich (mul (mul (mul P B) P) P) one (add (add R B₁) (add R R)) zero
      hPBPP (fun u _ => by simp [add, zero])
      (inIdeal_add (inIdeal_add hR hB₁) (inIdeal_add hR hR)) (fun _ _ => rfl)
  have hT3 : EqMod (j + 2) (mul (mul (mul (mul P B) D) P) P)
      (add D (add (mul (add R B₁) D) (mul D (add R R)))) := by
    have hassoc : mul (mul (mul (mul P B) D) P) P = mul (mul (mul P B) D) (mul P P) := by
      rw [mul_assoc]
    rw [hassoc]
    exact hSandwich (mul P B) (mul P P) (add R B₁) (add R R)
      hPB hP2 (inIdeal_add hR hB₁) (inIdeal_add hR hR)
  have hT4 : EqMod (j + 2) (mul (mul (mul (mul P B) P) D) P)
      (add D (add (mul (add (add R B₁) R) D) (mul D R))) := by
    exact hSandwich (mul (mul P B) P) P (add (add R B₁) R) R
      hPBP (eqMod_refl 2 P) (inIdeal_add (inIdeal_add hR hB₁) hR) hR
  -- Combine Cpos - Cneg mod I^{j+2} and cancel pointwise!
  have hDiff := eqMod_sub hCpos_lin hCneg_lin
  intro u hu
  have hd := hDiff u hu
  have ht1 := hT1 u hu
  have ht2 := hT2 u hu
  have ht3 := hT3 u hu
  have ht4 := hT4 u hu
  simp only [zero_mul, mul_zero, add_mul, mul_add] at ht1 ht2 ht3 ht4
  simp only [sub, add, zero, comm] at hd ht1 ht2 ht3 ht4 ⊢
  omega

end Series

/-! ### Base Degree-2 Pair & Universal Commutator Lift -/

def basePos {q : Nat} (a₁ a₂ : Fin q) (x₁ x₂ : Nat) : Word q :=
  List.replicate x₁ a₁ ++ List.replicate x₂ a₂

def baseNeg {q : Nat} (a₁ a₂ : Fin q) (x₁ x₂ : Nat) : Word q :=
  List.replicate x₂ a₂ ++ List.replicate x₁ a₁

theorem basePos_length {q : Nat} (a₁ a₂ : Fin q) (x₁ x₂ : Nat) :
    (basePos a₁ a₂ x₁ x₂).length = x₁ + x₂ := by
  simp [basePos]

theorem baseNeg_length {q : Nat} (a₁ a₂ : Fin q) (x₁ x₂ : Nat) :
    (baseNeg a₁ a₂ x₁ x₂).length = x₁ + x₂ := by
  simp [baseNeg]; omega

theorem magnus_base_sub_eqMod3 {q : Nat} (a₁ a₂ : Fin q) (x₁ x₂ : Nat) :
    Series.EqMod 3
      (Series.sub (magnus (basePos a₁ a₂ x₁ x₂)) (magnus (baseNeg a₁ a₂ x₁ x₂)))
      (Series.smul ((x₁ * x₂ : Nat) : Int) (Series.comm (Series.letter a₁) (Series.letter a₂))) := by
  intro u hu
  cases u with
  | nil =>
    simp [Series.sub, Series.smul, Series.comm, Series.mul, splits, Series.letter,
      magnus, subseqCount_nil_left]
  | cons c₁ u =>
    cases u with
    | nil =>
      simp only [basePos, baseNeg, Series.sub, magnus, subseqCount_append, splits,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        subseqCount_nil_left, Nat.one_mul, Nat.mul_one, Series.smul, Series.comm,
        Series.mul, Series.letter]
      simp [Int.natCast_add]
      omega
    | cons c₂ u =>
      cases u with
      | nil =>
        simp only [basePos, baseNeg, Series.sub, magnus, subseqCount_append, splits,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
          subseqCount_nil_left, Nat.one_mul, Nat.mul_one, subseqCount_singleton_replicate,
          Series.smul, Series.comm, Series.mul, Series.letter]
        by_cases ha : a₁ = a₂ <;> by_cases h11 : c₁ = a₁ <;> by_cases h12 : c₁ = a₂ <;>
          by_cases h21 : c₂ = a₁ <;> by_cases h22 : c₂ = a₂ <;>
          simp [ha, h11, h12, h21, h22, Int.natCast_add, Int.natCast_mul, Int.mul_comm] <;> omega
      | cons _ _ =>
        simp at hu; omega

/-- Universal Commutator Lift: `C₊ = P₊ b^e P₋ P₋ P₊`, `C₋ = P₋ b^e P₊ P₊ P₋`. -/
def liftPos {q : Nat} (pPos pNeg : Word q) (b : Fin q) (e : Nat) : Word q :=
  pPos ++ List.replicate e b ++ pNeg ++ pNeg ++ pPos

def liftNeg {q : Nat} (pPos pNeg : Word q) (b : Fin q) (e : Nat) : Word q :=
  pNeg ++ List.replicate e b ++ pPos ++ pPos ++ pNeg

theorem liftPos_length {q : Nat} (pPos pNeg : Word q) (b : Fin q) (e : Nat)
    (hlen : pPos.length = pNeg.length) :
    (liftPos pPos pNeg b e).length = 4 * pPos.length + e := by
  simp [liftPos, hlen]; omega

theorem liftNeg_length {q : Nat} (pPos pNeg : Word q) (b : Fin q) (e : Nat)
    (hlen : pPos.length = pNeg.length) :
    (liftNeg pPos pNeg b e).length = 4 * pPos.length + e := by
  simp [liftNeg, hlen]; omega

/-- **Universal Commutator Lifting Lemma**:
    For `j ≥ 2`, if `μ(P₊) - μ(P₋) ≡ Δ (mod I^{j+1})` with `Δ ∈ I^j`, then
    `μ(liftPos P₊ P₋ b e) - μ(liftNeg P₊ P₋ b e) ≡ e [Δ, b] (mod I^{j+2})`. -/
theorem magnus_lift_eqMod {q : Nat} (j : Nat) (hj : 2 ≤ j)
    (pPos pNeg : Word q) (b : Fin q) (e : Nat) (Δ : Series q)
    (hΔ : Series.InIdeal j Δ)
    (hP : Series.EqMod (j + 1) (Series.sub (magnus pPos) (magnus pNeg)) Δ) :
    Series.EqMod (j + 2)
      (Series.sub (magnus (liftPos pPos pNeg b e)) (magnus (liftNeg pPos pNeg b e)))
      (Series.smul (e : Int) (Series.comm Δ (Series.letter b))) := by
  let R := Series.sub (magnus pNeg) Series.one
  let B₁ := Series.sub (magnus (List.replicate e b)) Series.one
  let D := Series.sub (magnus pPos) (magnus pNeg)
  have hR : Series.InIdeal 1 R := magnus_sub_one_inIdeal pNeg
  have hB₁ : Series.InIdeal 1 B₁ := magnus_sub_one_inIdeal (List.replicate e b)
  have hD : Series.InIdeal j D :=
    Series.inIdeal_of_eqMod (Series.eqMod_of_le (Nat.le_succ j) hP) hΔ
  have hP_eq : magnus pNeg = Series.add Series.one R :=
    (Series.add_sub_cancel (magnus pNeg) Series.one).symm
  have hPpos_eq : magnus pPos = Series.add (Series.add Series.one R) D := by
    rw [← hP_eq]
    exact (Series.add_sub_cancel (magnus pPos) (magnus pNeg)).symm
  have hB_eq : magnus (List.replicate e b) = Series.add Series.one B₁ :=
    (Series.add_sub_cancel (magnus (List.replicate e b)) Series.one).symm
  have hCpos : magnus (liftPos pPos pNeg b e) =
      Series.mul (Series.mul (Series.mul (Series.mul (Series.add (Series.add Series.one R) D)
        (Series.add Series.one B₁)) (Series.add Series.one R)) (Series.add Series.one R))
        (Series.add (Series.add Series.one R) D) := by
    simp only [liftPos, magnus_append, hP_eq, hPpos_eq, hB_eq]
  have hCneg : magnus (liftNeg pPos pNeg b e) =
      Series.mul (Series.mul (Series.mul (Series.mul (Series.add Series.one R)
        (Series.add Series.one B₁)) (Series.add (Series.add Series.one R) D))
        (Series.add (Series.add Series.one R) D)) (Series.add Series.one R) := by
    simp only [liftNeg, magnus_append, hP_eq, hPpos_eq, hB_eq]
  rw [hCpos, hCneg]
  have halg := Series.commutator_lift_algebra j hj R B₁ D hR hB₁ hD
  have hB₁_eq : Series.EqMod 2 B₁ (Series.smul (e : Int) (Series.letter b)) := by
    have hrep := magnus_replicate_eqMod2 b e
    intro u hu
    have h := hrep u hu
    simp only [B₁, Series.sub, Series.add, Series.one, Series.smul, Series.letter] at h ⊢
    omega
  have hcomm : Series.EqMod (j + 2) (Series.comm D B₁)
      (Series.comm Δ (Series.smul (e : Int) (Series.letter b))) := by
    have h := Series.eqMod_comm_of_inIdeal (d₁ := j) (d₂ := 1)
      hP hB₁_eq hD hΔ hB₁ (Series.inIdeal_smul (e : Int) (Series.letter_inIdeal b))
    exact Series.eqMod_of_le (by omega) h
  rw [Series.comm_smul_right] at hcomm
  exact Series.eqMod_trans halg hcomm

/-! ### Inductive Left-Normed Switch Family -/

/-- Left-normed Lie bracket `[...[[acc, b₁], b₂], ..., b_m]`. -/
def leftNormedAux {q : Nat} (acc : Series q) : List (Fin q) → Series q
  | [] => acc
  | b :: bs => leftNormedAux (Series.comm acc (Series.letter b)) bs

/-- Left-normed Lie bracket `[...[[a₁, a₂], b₁], ..., b_m]` of degree `m + 2`. -/
def leftNormed {q : Nat} (a₁ a₂ : Fin q) (bs : List (Fin q)) : Series q :=
  leftNormedAux (Series.comm (Series.letter a₁) (Series.letter a₂)) bs

theorem leftNormedAux_inIdeal {q : Nat} :
    ∀ (bs : List (Fin q)) (j : Nat) (acc : Series q),
      Series.InIdeal j acc → Series.InIdeal (j + bs.length) (leftNormedAux acc bs)
  | [], j, acc, hacc => hacc
  | b :: bs, j, acc, hacc => by
    simp only [leftNormedAux, List.length_cons]
    have hstep : Series.InIdeal (j + 1) (Series.comm acc (Series.letter b)) :=
      Series.inIdeal_comm hacc (Series.letter_inIdeal b)
    have hrec := leftNormedAux_inIdeal bs (j + 1) (Series.comm acc (Series.letter b)) hstep
    exact Series.inIdeal_of_le (by omega) hrec

theorem leftNormed_inIdeal {q : Nat} (a₁ a₂ : Fin q) (bs : List (Fin q)) :
    Series.InIdeal (bs.length + 2) (leftNormed a₁ a₂ bs) := by
  have hbase : Series.InIdeal 2 (Series.comm (Series.letter a₁) (Series.letter a₂)) :=
    Series.inIdeal_comm (Series.letter_inIdeal a₁) (Series.letter_inIdeal a₂)
  have h := leftNormedAux_inIdeal bs 2 (Series.comm (Series.letter a₁) (Series.letter a₂)) hbase
  exact Series.inIdeal_of_le (by omega) h

/-- Inductive switch-pair constructor via repeated `liftPos`/`liftNeg`. -/
def switchPairAux {q : Nat} (pPos pNeg : Word q) : List (Fin q × Nat) → Word q × Word q
  | [] => (pPos, pNeg)
  | (b, e) :: bs => switchPairAux (liftPos pPos pNeg b e) (liftNeg pPos pNeg b e) bs

def switchPair {q : Nat} (a₁ a₂ : Fin q) (x₁ x₂ : Nat) (bs : List (Fin q × Nat)) :
    Word q × Word q :=
  switchPairAux (basePos a₁ a₂ x₁ x₂) (baseNeg a₁ a₂ x₁ x₂) bs

def switchLenAux (L₀ : Nat) : List (Fin q × Nat) → Nat
  | [] => L₀
  | (_, e) :: bs => switchLenAux (4 * L₀ + e) bs

def prodWeights {q : Nat} : List (Fin q × Nat) → Nat
  | [] => 1
  | (_, e) :: bs => e * prodWeights bs

theorem switchPairAux_lengths {q : Nat} :
    ∀ (bs : List (Fin q × Nat)) (pPos pNeg : Word q),
      pPos.length = pNeg.length →
      (switchPairAux pPos pNeg bs).1.length = switchLenAux pPos.length bs ∧
      (switchPairAux pPos pNeg bs).2.length = switchLenAux pPos.length bs
  | [], pPos, pNeg, hlen => ⟨rfl, hlen.symm⟩
  | (b, e) :: bs, pPos, pNeg, hlen => by
    simp only [switchPairAux, switchLenAux]
    have h1 := liftPos_length pPos pNeg b e hlen
    have h2 := liftNeg_length pPos pNeg b e hlen
    have ih := switchPairAux_lengths bs (liftPos pPos pNeg b e) (liftNeg pPos pNeg b e) (by omega)
    rw [h1] at ih
    exact ih

theorem switchPair_lengths {q : Nat} (a₁ a₂ : Fin q) (x₁ x₂ : Nat) (bs : List (Fin q × Nat)) :
    (switchPair a₁ a₂ x₁ x₂ bs).1.length = switchLenAux (x₁ + x₂) bs ∧
    (switchPair a₁ a₂ x₁ x₂ bs).2.length = switchLenAux (x₁ + x₂) bs := by
  have h := switchPairAux_lengths bs (basePos a₁ a₂ x₁ x₂) (baseNeg a₁ a₂ x₁ x₂)
    (by rw [basePos_length, baseNeg_length])
  rw [basePos_length] at h
  exact h

theorem switchPairAux_magnus_eqMod {q : Nat} :
    ∀ (bs : List (Fin q × Nat)) (j : Nat) (_hj : 2 ≤ j)
      (pPos pNeg : Word q) (c : Int) (Δ : Series q),
      Series.InIdeal j Δ →
      Series.EqMod (j + 1) (Series.sub (magnus pPos) (magnus pNeg)) (Series.smul c Δ) →
      Series.EqMod (j + bs.length + 1)
        (Series.sub (magnus (switchPairAux pPos pNeg bs).1)
                    (magnus (switchPairAux pPos pNeg bs).2))
        (Series.smul (c * (prodWeights bs : Int)) (leftNormedAux Δ (bs.map Prod.fst)))
  | [], j, _, pPos, pNeg, c, Δ, _, hP => by
    simp only [switchPairAux, List.length_nil, Nat.add_zero, prodWeights, List.map_nil,
      leftNormedAux, Int.ofNat_one, Int.mul_one]
    exact hP
  | (b, e) :: bs, j, hj, pPos, pNeg, c, Δ, hΔ, hP => by
    simp only [switchPairAux, List.length_cons, prodWeights, List.map_cons, leftNormedAux]
    have hstep := magnus_lift_eqMod j hj pPos pNeg b e (Series.smul c Δ)
      (Series.inIdeal_smul c hΔ) hP
    rw [Series.comm_smul_left] at hstep
    have hsmul : Series.smul (e : Int) (Series.smul c (Series.comm Δ (Series.letter b))) =
        Series.smul (c * (e : Int)) (Series.comm Δ (Series.letter b)) := by
      funext u; simp only [Series.smul]; rw [← Int.mul_assoc, Int.mul_comm (e : Int) c]
    rw [hsmul] at hstep
    have hrec := switchPairAux_magnus_eqMod bs (j + 1) (by omega)
      (liftPos pPos pNeg b e) (liftNeg pPos pNeg b e)
      (c * (e : Int)) (Series.comm Δ (Series.letter b))
      (Series.inIdeal_comm hΔ (Series.letter_inIdeal b)) hstep
    have hmul_eq : c * (e : Int) * (prodWeights bs : Int) = c * ((e * prodWeights bs : Nat) : Int) := by
      rw [Int.natCast_mul, Int.mul_assoc]
    rw [hmul_eq] at hrec
    exact Series.eqMod_of_le (by omega) hrec

/-- **Universal Left-Normed Switch Theorem**:
    For any `a₁, a₂ : Fin q`, `x₁, x₂ : Nat`, and `bs : List (Fin q × Nat)`, the pair
    `(W₊, W₋) = switchPair a₁ a₂ x₁ x₂ bs` has equal length `switchLenAux (x₁ + x₂) bs`
    and satisfies:
    `μ(W₊) - μ(W₋) ≡ (x₁ * x₂ * ∏ e_r) · [...[[a₁, a₂], b₁], ..., b_m] (mod I^{m + 3})`. -/
theorem switchPair_magnus_eqMod {q : Nat} (a₁ a₂ : Fin q) (x₁ x₂ : Nat)
    (bs : List (Fin q × Nat)) :
    Series.EqMod (bs.length + 3)
      (Series.sub (magnus (switchPair a₁ a₂ x₁ x₂ bs).1)
                  (magnus (switchPair a₁ a₂ x₁ x₂ bs).2))
      (Series.smul (((x₁ * x₂ * prodWeights bs : Nat) : Int))
        (leftNormed a₁ a₂ (bs.map Prod.fst))) := by
  have hbase_in : Series.InIdeal 2 (Series.comm (Series.letter a₁) (Series.letter a₂)) :=
    Series.inIdeal_comm (Series.letter_inIdeal a₁) (Series.letter_inIdeal a₂)
  have h := switchPairAux_magnus_eqMod bs 2 (Nat.le_refl 2)
    (basePos a₁ a₂ x₁ x₂) (baseNeg a₁ a₂ x₁ x₂)
    ((x₁ * x₂ : Nat) : Int) (Series.comm (Series.letter a₁) (Series.letter a₂))
    hbase_in (magnus_base_sub_eqMod3 a₁ a₂ x₁ x₂)
  have hcast : ((x₁ * x₂ : Nat) : Int) * (prodWeights bs : Int) =
      ((x₁ * x₂ * prodWeights bs : Nat) : Int) := by
    simp [Int.natCast_mul]
  rw [hcast] at h
  exact Series.eqMod_of_le (by omega) h

end UniversalKDeck
