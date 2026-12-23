import DicyclicTransfer.Matrix

/-!
# Theorem 1: Exact 4-Strand Transfer Matrix & P-Pseudo-Hermiticity
Proves for all finite dimensions `dA, dB`, all `m = k + 1 ≥ 1`, and all
Hermitian `ρ` on `ℂ^{dA} ⊗ ℂ^{dB}` (modeled over `GInt`):
1. `Z_dic_eq_trace_Pi_pow`: `Z_dic dA dB (k+1) ρ = Tr(Pi_swap * L^(k+1))`
2. `L_comm_Pi`: `L * Pi_swap = Pi_swap * L`
3. `L_pseudo_hermitian`: `L† = P * L * P`
4. `Z_dic_im_eq_zero`: `(Z_dic dA dB (k+1) ρ).im = 0`
-/

namespace DicyclicTransfer

/-- Hermitian predicate on a `d × d` `GInt` matrix. -/
def isHermitian (d : Nat) (ρ : Mat) : Prop :=
  ∀ i j, i < d → j < d → ρ i j = (ρ j i).conj

/-- Slice matrix `ρ^{(b, c)}` acting on subsystem `A` (`dA × dA`). -/
def sliceA (dB : Nat) (ρ : Mat) (b c : Nat) : Mat :=
  fun a0 a1 => ρ (a0 * dB + b) (a1 * dB + c)

/-- Slice matrix `R_{a0, a1}` acting on subsystem `B` (`dB × dB`). -/
def sliceB (dB : Nat) (ρ : Mat) (a0 a1 : Nat) : Mat :=
  fun b c => ρ (a0 * dB + b) (a1 * dB + c)

/-- Pack 4 subsystem-`A` indices `(a0, a2, ap0, ap2) ∈ [dA]^4` into `[dA^4]`. -/
def pack4 (dA a0 a2 ap0 ap2 : Nat) : Nat :=
  ((a0 * dA + a2) * dA + ap0) * dA + ap2

def unpack0 (dA idx : Nat) : Nat := idx / (dA * dA * dA)
def unpack1 (dA idx : Nat) : Nat := (idx / (dA * dA)) % dA
def unpack2 (dA idx : Nat) : Nat := (idx / dA) % dA
def unpack3 (dA idx : Nat) : Nat := idx % dA

def dim4 (dA : Nat) : Nat := dA * dA * dA * dA

/-- Four-strand transfer matrix `L` of size `dA^4 × dA^4`:
    `L_{(a0,a2,ap0,ap2),(a1,a3,ap1,ap3)} = Tr_B(R_{a0,a1} R_{ap1,ap0} R_{a2,a3} R_{ap3,ap2})`. -/
def transferL (dA dB : Nat) (ρ : Mat) : Mat :=
  fun i j =>
    let a0 := unpack0 dA i; let a2 := unpack1 dA i
    let ap0 := unpack2 dA i; let ap2 := unpack3 dA i
    let a1 := unpack0 dA j; let a3 := unpack1 dA j
    let ap1 := unpack2 dA j; let ap3 := unpack3 dA j
    matTrace dB
      (matMul dB (matMul dB (sliceB dB ρ a0 a1) (sliceB dB ρ ap1 ap0))
                 (matMul dB (sliceB dB ρ a2 a3) (sliceB dB ρ ap3 ap2)))

/-- `Π_swap = SWAP_{1,2} ⊗ SWAP_{3,4}` index permutation on `[dA^4]`. -/
def piSwapIdx (dA idx : Nat) : Nat :=
  pack4 dA (unpack1 dA idx) (unpack0 dA idx) (unpack3 dA idx) (unpack2 dA idx)

/-- `P = Id_{1,2} ⊗ SWAP_{3,4}` index permutation on `[dA^4]`. -/
def pSwapIdx (dA idx : Nat) : Nat :=
  pack4 dA (unpack0 dA idx) (unpack1 dA idx) (unpack3 dA idx) (unpack2 dA idx)

def Pi_swap (dA : Nat) : Mat := permMat (piSwapIdx dA)
def P_mat (dA : Nat) : Mat := permMat (pSwapIdx dA)

/-! ### Arithmetic Lemmas for `pack4` / `unpack` -/

theorem unpack_lt {dA idx : Nat} (h : idx < dim4 dA) :
    unpack0 dA idx < dA ∧ unpack1 dA idx < dA ∧ unpack2 dA idx < dA ∧ unpack3 dA idx < dA := by
  have hd : 0 < dA := by
    cases dA with
    | zero => simp [dim4] at h
    | succ k => exact Nat.succ_pos k
  have hd2 : 0 < dA * dA := Nat.mul_pos hd hd
  have hd3 : 0 < dA * dA * dA := Nat.mul_pos hd2 hd
  refine ⟨?_, Nat.mod_lt _ hd, Nat.mod_lt _ hd, Nat.mod_lt _ hd⟩
  unfold unpack0
  rw [Nat.div_lt_iff_lt_mul hd3]
  simpa [dim4, Nat.mul_comm, Nat.mul_assoc] using h

theorem pack4_lt {dA a0 a2 ap0 ap2 : Nat}
    (h0 : a0 < dA) (h1 : a2 < dA) (h2 : ap0 < dA) (h3 : ap2 < dA) :
    pack4 dA a0 a2 ap0 ap2 < dim4 dA := by
  unfold pack4 dim4
  have h12 : a0 * dA + a2 < dA * dA := by
    calc a0 * dA + a2 < a0 * dA + dA := Nat.add_lt_add_left h1 _
      _ = (a0 + 1) * dA := by rw [Nat.succ_mul]
      _ ≤ dA * dA := Nat.mul_le_mul_right dA h0
  have h123 : (a0 * dA + a2) * dA + ap0 < dA * dA * dA := by
    calc (a0 * dA + a2) * dA + ap0 < (a0 * dA + a2) * dA + dA := Nat.add_lt_add_left h2 _
      _ = (a0 * dA + a2 + 1) * dA := by rw [Nat.succ_mul]
      _ ≤ dA * dA * dA := Nat.mul_le_mul_right dA h12
  calc ((a0 * dA + a2) * dA + ap0) * dA + ap2
      < ((a0 * dA + a2) * dA + ap0) * dA + dA := Nat.add_lt_add_left h3 _
    _ = (((a0 * dA + a2) * dA + ap0) + 1) * dA := by rw [Nat.succ_mul]
    _ ≤ dA * dA * dA * dA := Nat.mul_le_mul_right dA h123

theorem unpack_pack4 {dA a0 a2 ap0 ap2 : Nat}
    (h0 : a0 < dA) (h1 : a2 < dA) (h2 : ap0 < dA) (h3 : ap2 < dA) :
    unpack0 dA (pack4 dA a0 a2 ap0 ap2) = a0 ∧
    unpack1 dA (pack4 dA a0 a2 ap0 ap2) = a2 ∧
    unpack2 dA (pack4 dA a0 a2 ap0 ap2) = ap0 ∧
    unpack3 dA (pack4 dA a0 a2 ap0 ap2) = ap2 := by
  have hd : 0 < dA := Nat.lt_of_le_of_lt (Nat.zero_le _) h0
  unfold pack4 unpack0 unpack1 unpack2 unpack3
  have e3 : (((a0 * dA + a2) * dA + ap0) * dA + ap2) % dA = ap2 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h3]
  have d1 : (((a0 * dA + a2) * dA + ap0) * dA + ap2) / dA = (a0 * dA + a2) * dA + ap0 := by
    rw [Nat.mul_comm _ dA, Nat.mul_add_div hd, Nat.div_eq_of_lt h3, Nat.add_zero]
  have e2 : (((a0 * dA + a2) * dA + ap0) * dA + ap2) / dA % dA = ap0 := by
    rw [d1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
  have d2 : (((a0 * dA + a2) * dA + ap0) * dA + ap2) / (dA * dA) = a0 * dA + a2 := by
    rw [← Nat.div_div_eq_div_mul, d1, Nat.mul_comm _ dA, Nat.mul_add_div hd,
        Nat.div_eq_of_lt h2, Nat.add_zero]
  have e1 : (((a0 * dA + a2) * dA + ap0) * dA + ap2) / (dA * dA) % dA = a2 := by
    rw [d2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1]
  have e0 : (((a0 * dA + a2) * dA + ap0) * dA + ap2) / (dA * dA * dA) = a0 := by
    rw [← Nat.div_div_eq_div_mul, d2, Nat.mul_comm _ dA, Nat.mul_add_div hd,
        Nat.div_eq_of_lt h1, Nat.add_zero]
  exact ⟨e0, e1, e2, e3⟩

theorem pack4_unpack {dA idx : Nat} (_h : idx < dim4 dA) :
    pack4 dA (unpack0 dA idx) (unpack1 dA idx) (unpack2 dA idx) (unpack3 dA idx) = idx := by
  unfold pack4 unpack0 unpack1 unpack2 unpack3
  have step1 : idx / (dA * dA * dA) * dA + idx / (dA * dA) % dA = idx / (dA * dA) := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_comm _ dA, Nat.div_add_mod]
  have step2 : idx / (dA * dA) * dA + idx / dA % dA = idx / dA := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_comm _ dA, Nat.div_add_mod]
  have step3 : idx / dA * dA + idx % dA = idx := by
    rw [Nat.mul_comm _ dA, Nat.div_add_mod]
  rw [step1, step2, step3]

theorem piSwapIdx_lt (dA : Nat) : ∀ i, i < dim4 dA → piSwapIdx dA i < dim4 dA := by
  intro i hi
  rcases unpack_lt hi with ⟨h0, h1, h2, h3⟩
  exact pack4_lt h1 h0 h3 h2

theorem piSwapIdx_invol (dA : Nat) : ∀ i, i < dim4 dA → piSwapIdx dA (piSwapIdx dA i) = i := by
  intro i hi
  rcases unpack_lt hi with ⟨h0, h1, h2, h3⟩
  unfold piSwapIdx
  rcases unpack_pack4 h1 h0 h3 h2 with ⟨u0, u1, u2, u3⟩
  rw [u0, u1, u2, u3]
  exact pack4_unpack hi

theorem pSwapIdx_lt (dA : Nat) : ∀ i, i < dim4 dA → pSwapIdx dA i < dim4 dA := by
  intro i hi
  rcases unpack_lt hi with ⟨h0, h1, h2, h3⟩
  exact pack4_lt h0 h1 h3 h2

theorem pSwapIdx_invol (dA : Nat) : ∀ i, i < dim4 dA → pSwapIdx dA (pSwapIdx dA i) = i := by
  intro i hi
  rcases unpack_lt hi with ⟨h0, h1, h2, h3⟩
  unfold pSwapIdx
  rcases unpack_pack4 h0 h1 h3 h2 with ⟨u0, u1, u2, u3⟩
  rw [u0, u1, u2, u3]
  exact pack4_unpack hi

theorem piSwapIdx_comm_pSwapIdx (dA : Nat) :
    ∀ i, i < dim4 dA → piSwapIdx dA (pSwapIdx dA i) = pSwapIdx dA (piSwapIdx dA i) := by
  intro i hi
  rcases unpack_lt hi with ⟨h0, h1, h2, h3⟩
  unfold piSwapIdx pSwapIdx
  rcases unpack_pack4 h0 h1 h3 h2 with ⟨u0, u1, u2, u3⟩
  rcases unpack_pack4 h1 h0 h3 h2 with ⟨v0, v1, v2, v3⟩
  rw [u0, u1, u2, u3, v0, v1, v2, v3]

/-! ### Theorem 1(b): `L * Π_swap = Π_swap * L` -/

theorem transferL_piSwap_invariant (dA dB : Nat) (ρ : Mat) {i j : Nat}
    (hi : i < dim4 dA) (hj : j < dim4 dA) :
    transferL dA dB ρ (piSwapIdx dA i) (piSwapIdx dA j) = transferL dA dB ρ i j := by
  rcases unpack_lt hi with ⟨hi0, hi1, hi2, hi3⟩
  rcases unpack_lt hj with ⟨hj0, hj1, hj2, hj3⟩
  unfold transferL piSwapIdx
  rcases unpack_pack4 hi1 hi0 hi3 hi2 with ⟨ui0, ui1, ui2, ui3⟩
  rcases unpack_pack4 hj1 hj0 hj3 hj2 with ⟨uj0, uj1, uj2, uj3⟩
  simp only [ui0, ui1, ui2, ui3, uj0, uj1, uj2, uj3]
  exact matTrace_mul_comm dB dB _ _

theorem L_comm_Pi (dA dB : Nat) (ρ : Mat) {i j : Nat}
    (hi : i < dim4 dA) (hj : j < dim4 dA) :
    matMul (dim4 dA) (transferL dA dB ρ) (Pi_swap dA) i j =
    matMul (dim4 dA) (Pi_swap dA) (transferL dA dB ρ) i j := by
  unfold Pi_swap
  rw [permMat_mul_right (piSwapIdx_lt dA) (piSwapIdx_invol dA) _ i hj]
  rw [permMat_mul_left (piSwapIdx_lt dA) _ hi j]
  have h1 := transferL_piSwap_invariant dA dB ρ (piSwapIdx_lt dA i hi) hj
  rw [piSwapIdx_invol dA i hi] at h1
  exact h1

/-! ### Theorem 1(c): `L† = P * L * P` (P-Pseudo-Hermiticity) -/

theorem sliceB_adj {dA dB : Nat} {ρ : Mat} (hHerm : isHermitian (dA * dB) ρ)
    {a0 a1 b c : Nat} (ha0 : a0 < dA) (ha1 : a1 < dA) (hb : b < dB) (hc : c < dB) :
    matAdj (sliceB dB ρ a0 a1) b c = sliceB dB ρ a1 a0 b c := by
  unfold matAdj sliceB
  have h1 : a0 * dB + c < dA * dB := by
    calc a0 * dB + c < a0 * dB + dB := Nat.add_lt_add_left hc _
      _ = (a0 + 1) * dB := by rw [Nat.succ_mul]
      _ ≤ dA * dB := Nat.mul_le_mul_right dB ha0
  have h2 : a1 * dB + b < dA * dB := by
    calc a1 * dB + b < a1 * dB + dB := Nat.add_lt_add_left hb _
      _ = (a1 + 1) * dB := by rw [Nat.succ_mul]
      _ ≤ dA * dB := Nat.mul_le_mul_right dB ha1
  exact (hHerm (a1 * dB + b) (a0 * dB + c) h2 h1).symm

theorem matTrace_cyclic4 (dB : Nat) (A B C D : Mat) :
    matTrace dB (matMul dB (matMul dB D C) (matMul dB B A)) =
    matTrace dB (matMul dB (matMul dB A D) (matMul dB C B)) := by
  calc matTrace dB (matMul dB (matMul dB D C) (matMul dB B A))
      = matTrace dB (matMul dB (matMul dB (matMul dB D C) B) A) := by
          unfold matTrace; apply gSum_congr; intro r _
          exact (matMul_assoc dB dB (matMul dB D C) B A r r).symm
    _ = matTrace dB (matMul dB A (matMul dB (matMul dB D C) B)) := matTrace_mul_comm dB dB _ _
    _ = matTrace dB (matMul dB A (matMul dB D (matMul dB C B))) := by
          unfold matTrace; apply gSum_congr; intro r _
          exact matMul_congr_right (fun x y _ => matMul_assoc dB dB D C B x y) r r
    _ = matTrace dB (matMul dB (matMul dB A D) (matMul dB C B)) := by
          unfold matTrace; apply gSum_congr; intro r _
          exact (matMul_assoc dB dB A D (matMul dB C B) r r).symm

theorem transferL_pseudo_hermitian_entry {dA dB : Nat} {ρ : Mat}
    (hHerm : isHermitian (dA * dB) ρ) {i j : Nat}
    (hi : i < dim4 dA) (hj : j < dim4 dA) :
    matAdj (transferL dA dB ρ) i j =
    transferL dA dB ρ (pSwapIdx dA i) (pSwapIdx dA j) := by
  rcases unpack_lt hi with ⟨hi0, hi1, hi2, hi3⟩
  rcases unpack_lt hj with ⟨hj0, hj1, hj2, hj3⟩
  unfold matAdj transferL pSwapIdx
  rcases unpack_pack4 hi0 hi1 hi3 hi2 with ⟨ui0, ui1, ui2, ui3⟩
  rcases unpack_pack4 hj0 hj1 hj3 hj2 with ⟨uj0, uj1, uj2, uj3⟩
  simp only [ui0, ui1, ui2, ui3, uj0, uj1, uj2, uj3]
  rw [matTrace_conj]
  have hadj1 : ∀ r s, r < dB → s < dB →
      matAdj (matMul dB (matMul dB (sliceB dB ρ (unpack0 dA j) (unpack0 dA i))
                                   (sliceB dB ρ (unpack2 dA i) (unpack2 dA j)))
                        (matMul dB (sliceB dB ρ (unpack1 dA j) (unpack1 dA i))
                                   (sliceB dB ρ (unpack3 dA i) (unpack3 dA j)))) r s =
      matMul dB (matMul dB (sliceB dB ρ (unpack3 dA j) (unpack3 dA i))
                           (sliceB dB ρ (unpack1 dA i) (unpack1 dA j)))
                (matMul dB (sliceB dB ρ (unpack2 dA j) (unpack2 dA i))
                           (sliceB dB ρ (unpack0 dA i) (unpack0 dA j))) r s := by
    intro r s hr hs
    rw [matAdj_matMul]
    apply gSum_congr; intro k hk
    rw [matAdj_matMul, matAdj_matMul]
    have hL : matMul dB (matAdj (sliceB dB ρ (unpack3 dA i) (unpack3 dA j)))
                        (matAdj (sliceB dB ρ (unpack1 dA j) (unpack1 dA i))) r k =
              matMul dB (sliceB dB ρ (unpack3 dA j) (unpack3 dA i))
                        (sliceB dB ρ (unpack1 dA i) (unpack1 dA j)) r k := by
      unfold matMul; apply gSum_congr; intro t ht
      rw [sliceB_adj hHerm hi3 hj3 hr ht, sliceB_adj hHerm hj1 hi1 ht hk]
    have hR : matMul dB (matAdj (sliceB dB ρ (unpack2 dA i) (unpack2 dA j)))
                        (matAdj (sliceB dB ρ (unpack0 dA j) (unpack0 dA i))) k s =
              matMul dB (sliceB dB ρ (unpack2 dA j) (unpack2 dA i))
                        (sliceB dB ρ (unpack0 dA i) (unpack0 dA j)) k s := by
      unfold matMul; apply gSum_congr; intro t ht
      rw [sliceB_adj hHerm hi2 hj2 hk ht, sliceB_adj hHerm hj0 hi0 ht hs]
    rw [hL, hR]
  have htr1 : matTrace dB (matAdj (matMul dB (matMul dB (sliceB dB ρ (unpack0 dA j) (unpack0 dA i))
                                                        (sliceB dB ρ (unpack2 dA i) (unpack2 dA j)))
                                             (matMul dB (sliceB dB ρ (unpack1 dA j) (unpack1 dA i))
                                                        (sliceB dB ρ (unpack3 dA i) (unpack3 dA j))))) =
      matTrace dB (matMul dB (matMul dB (sliceB dB ρ (unpack3 dA j) (unpack3 dA i))
                                        (sliceB dB ρ (unpack1 dA i) (unpack1 dA j)))
                             (matMul dB (sliceB dB ρ (unpack2 dA j) (unpack2 dA i))
                                        (sliceB dB ρ (unpack0 dA i) (unpack0 dA j)))) := by
    unfold matTrace; apply gSum_congr; intro r hr; exact hadj1 r r hr hr
  rw [htr1]
  exact matTrace_cyclic4 dB _ _ _ _

theorem L_pseudo_hermitian {dA dB : Nat} {ρ : Mat} (hHerm : isHermitian (dA * dB) ρ)
    {i j : Nat} (hi : i < dim4 dA) (hj : j < dim4 dA) :
    matAdj (transferL dA dB ρ) i j =
    matMul (dim4 dA) (P_mat dA) (matMul (dim4 dA) (transferL dA dB ρ) (P_mat dA)) i j := by
  unfold P_mat
  rw [permMat_mul_left (pSwapIdx_lt dA) _ hi j]
  rw [permMat_mul_right (pSwapIdx_lt dA) (pSwapIdx_invol dA) _ (pSwapIdx dA i) hj]
  exact transferL_pseudo_hermitian_entry hHerm hi hj

/-! ### Theorem 1(a) & 1(d): Direct Dicyclic Replica Partition Function & Reality -/

/-- Sum over all sequences `s : {0..len-1} → {0..d-1}`. -/
def sumSeq (d : Nat) : Nat → ((Nat → Nat) → GInt) → GInt
  | 0, F => F (fun _ => 0)
  | len + 1, F => gSum d (fun x => sumSeq d len (fun s => F (fun t => if t = len then x else s t)))

/-- Product of `len` slice matrices `∏_{t=0}^{len-1} ρ^{(b t, c t)}`. -/
def prodSlice (dA dB : Nat) (ρ : Mat) (b c : Nat → Nat) : Nat → Mat
  | 0 => matId
  | len + 1 => matMul dA (prodSlice dA dB ρ b c len) (sliceA dB ρ (b len) (c len))

/-- Direct `2m`-replica dicyclic partition function `Z_{Dic_m}(ρ; r, s, 1)`
    expressed via the split two-half formulation `(b1, b2, c1, c2) ∈ ([dB]^m)^4`. -/
def Z_dic (dA dB m : Nat) (ρ : Mat) : GInt :=
  sumSeq dB m (fun b1 =>
    sumSeq dB m (fun b2 =>
      sumSeq dB m (fun c1 =>
        sumSeq dB m (fun c2 =>
          matTrace dA (matMul dA (prodSlice dA dB ρ b1 c1 m) (prodSlice dA dB ρ b2 c2 m)) *
          (matTrace dA (matMul dA (prodSlice dA dB ρ b2 c1 m) (prodSlice dA dB ρ b1 c2 m))).conj))))

/-- Open-boundary 4-strand replica sum `chain4 dA dB ρ m i j` for `m` steps. -/
def chain4 (dA dB : Nat) (ρ : Mat) (m : Nat) : Mat :=
  fun i j =>
    let a0 := unpack0 dA i; let a2 := unpack1 dA i
    let ap0 := unpack2 dA i; let ap2 := unpack3 dA i
    let a1 := unpack0 dA j; let a3 := unpack1 dA j
    let ap1 := unpack2 dA j; let ap3 := unpack3 dA j
    sumSeq dB m (fun b1 =>
      sumSeq dB m (fun b2 =>
        sumSeq dB m (fun c1 =>
          sumSeq dB m (fun c2 =>
            prodSlice dA dB ρ b1 c1 m a0 a1 *
            prodSlice dA dB ρ b2 c2 m a2 a3 *
            (prodSlice dA dB ρ b2 c1 m ap0 ap1).conj *
            (prodSlice dA dB ρ b1 c2 m ap2 ap3).conj))))

theorem sumSeq_congr {d len : Nat} {F G : (Nat → Nat) → GInt}
    (h : ∀ s, (∀ t, t < len → s t < d) → F s = G s) :
    sumSeq d len F = sumSeq d len G := by
  induction len generalizing F G with
  | zero => exact h (fun _ => 0) (fun _ ht => by omega)
  | succ k ih =>
    unfold sumSeq
    apply gSum_congr; intro x hx
    apply ih
    intro s hs
    apply h
    intro t ht
    by_cases htk : t = k
    · subst htk; simpa using hx
    · have hlt : t < k := by omega
      simp [htk, hs t hlt]

theorem sumSeq_add (d len : Nat) (F G : (Nat → Nat) → GInt) :
    sumSeq d len (fun s => F s + G s) = sumSeq d len F + sumSeq d len G := by
  induction len generalizing F G with
  | zero => rfl
  | succ k ih =>
    unfold sumSeq
    rw [← gSum_add]
    apply gSum_congr; intro x _
    exact ih _ _

theorem sumSeq_mul_right (d len : Nat) (c : GInt) (F : (Nat → Nat) → GInt) :
    sumSeq d len F * c = sumSeq d len (fun s => F s * c) := by
  induction len generalizing F with
  | zero => rfl
  | succ k ih =>
    unfold sumSeq
    rw [gSum_mul_right]
    apply gSum_congr; intro x _
    exact ih _

theorem sumSeq_swap_gSum (d len n : Nat) (F : Nat → (Nat → Nat) → GInt) :
    sumSeq d len (fun s => gSum n (fun i => F i s)) =
    gSum n (fun i => sumSeq d len (fun s => F i s)) := by
  induction n with
  | zero =>
    have h0 : ∀ (L : Nat) (H : (Nat → Nat) → GInt),
        (∀ s, H s = 0) → sumSeq d L H = 0 := by
      intro L
      induction L with
      | zero => intro H hH; exact hH _
      | succ k ihk =>
        intro H hH; unfold sumSeq
        rw [gSum_congr (g := fun _ => 0)]
        · exact gSum_zero d
        · intro x _; exact ihk _ (fun s => hH _)
    exact h0 len _ (fun _ => rfl)
  | succ n ih =>
    simp only [gSum]
    rw [sumSeq_add, ih]

theorem prodSlice_congr {dA dB : Nat} {ρ : Mat} {b1 b2 c1 c2 : Nat → Nat} {len : Nat}
    (hb : ∀ t, t < len → b1 t = b2 t) (hc : ∀ t, t < len → c1 t = c2 t) :
    ∀ i j, prodSlice dA dB ρ b1 c1 len i j = prodSlice dA dB ρ b2 c2 len i j := by
  induction len with
  | zero => intro i j; rfl
  | succ k ih =>
    intro i j
    unfold prodSlice matMul
    apply gSum_congr; intro r _
    rw [ih (fun t ht => hb t (Nat.lt_succ_of_lt ht)) (fun t ht => hc t (Nat.lt_succ_of_lt ht)) i r]
    rw [hb k (Nat.lt_succ_self k), hc k (Nat.lt_succ_self k)]

theorem matMul_matId_left {dA : Nat} (A : Mat) {i : Nat} (hi : i < dA) (j : Nat) :
    matMul dA matId A i j = A i j := by
  unfold matMul matId
  have h1 : gSum dA (fun k => (if i = k then (1 : GInt) else 0) * A k j) =
      gSum dA (fun k => if k = i then A k j else 0) := by
    apply gSum_congr; intro k _
    by_cases h : k = i
    · subst h; simp [GInt.one_mul]
    · have h' : i ≠ k := fun heq => h heq.symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h), GInt.zero_mul]
  rw [h1]
  exact gSum_ite_eq dA i hi (fun k => A k j)

theorem chain4_one {dA dB : Nat} {ρ : Mat} (hHerm : isHermitian (dA * dB) ρ)
    {i j : Nat} (hi : i < dim4 dA) (hj : j < dim4 dA) :
    chain4 dA dB ρ 1 i j = transferL dA dB ρ i j := by
  rcases unpack_lt hi with ⟨hi0, hi1, hi2, hi3⟩
  rcases unpack_lt hj with ⟨hj0, hj1, hj2, hj3⟩
  unfold chain4 transferL
  simp only [sumSeq, prodSlice, ite_true]
  have hL : gSum dB (fun b1 => gSum dB (fun b2 => gSum dB (fun c1 => gSum dB (fun c2 =>
      matMul dA matId (sliceA dB ρ b1 c1) (unpack0 dA i) (unpack0 dA j) *
      matMul dA matId (sliceA dB ρ b2 c2) (unpack1 dA i) (unpack1 dA j) *
      (matMul dA matId (sliceA dB ρ b2 c1) (unpack2 dA i) (unpack2 dA j)).conj *
      (matMul dA matId (sliceA dB ρ b1 c2) (unpack3 dA i) (unpack3 dA j)).conj)))) =
      gSum dB (fun b1 => gSum dB (fun b2 => gSum dB (fun c1 => gSum dB (fun c2 =>
      sliceB dB ρ (unpack0 dA i) (unpack0 dA j) b1 c1 *
      sliceB dB ρ (unpack2 dA j) (unpack2 dA i) c1 b2 *
      sliceB dB ρ (unpack1 dA i) (unpack1 dA j) b2 c2 *
      sliceB dB ρ (unpack3 dA j) (unpack3 dA i) c2 b1)))) := by
    apply gSum_congr; intro b1 hb1
    apply gSum_congr; intro b2 hb2
    apply gSum_congr; intro c1 hc1
    apply gSum_congr; intro c2 hc2
    rw [matMul_matId_left _ hi0, matMul_matId_left _ hi1,
        matMul_matId_left _ hi2, matMul_matId_left _ hi3]
    have hconj1 : (sliceA dB ρ b2 c1 (unpack2 dA i) (unpack2 dA j)).conj =
        sliceB dB ρ (unpack2 dA j) (unpack2 dA i) c1 b2 :=
      sliceB_adj hHerm hi2 hj2 hc1 hb2
    have hconj2 : (sliceA dB ρ b1 c2 (unpack3 dA i) (unpack3 dA j)).conj =
        sliceB dB ρ (unpack3 dA j) (unpack3 dA i) c2 b1 :=
      sliceB_adj hHerm hi3 hj3 hc2 hb1
    rw [hconj1, hconj2]
    unfold sliceA sliceB
    have swap23 : ∀ x y z w : GInt, x * y * z * w = x * z * y * w := by
      intro x y z w
      rw [GInt.mul_assoc x y z, GInt.mul_comm y z, ← GInt.mul_assoc x z y]
    exact swap23 _ _ _ _
  rw [hL]
  unfold matTrace matMul
  apply gSum_congr; intro b1 _
  apply gSum_congr; intro b2 _
  calc gSum dB (fun c1 => gSum dB (fun c2 =>
        sliceB dB ρ (unpack0 dA i) (unpack0 dA j) b1 c1 *
        sliceB dB ρ (unpack2 dA j) (unpack2 dA i) c1 b2 *
        sliceB dB ρ (unpack1 dA i) (unpack1 dA j) b2 c2 *
        sliceB dB ρ (unpack3 dA j) (unpack3 dA i) c2 b1))
      = gSum dB (fun c1 =>
          (sliceB dB ρ (unpack0 dA i) (unpack0 dA j) b1 c1 *
           sliceB dB ρ (unpack2 dA j) (unpack2 dA i) c1 b2) *
          gSum dB (fun c2 =>
            sliceB dB ρ (unpack1 dA i) (unpack1 dA j) b2 c2 *
            sliceB dB ρ (unpack3 dA j) (unpack3 dA i) c2 b1)) := by
          apply gSum_congr; intro c1 _
          rw [gSum_mul_left]
          apply gSum_congr; intro c2 _
          exact GInt.mul_assoc _ _ _
    _ = gSum dB (fun c1 =>
          sliceB dB ρ (unpack0 dA i) (unpack0 dA j) b1 c1 *
          sliceB dB ρ (unpack2 dA j) (unpack2 dA i) c1 b2) *
        gSum dB (fun c2 =>
          sliceB dB ρ (unpack1 dA i) (unpack1 dA j) b2 c2 *
          sliceB dB ρ (unpack3 dA j) (unpack3 dA i) c2 b1) := (gSum_mul_right dB _ _).symm

theorem gSum_dim4 (dA : Nat) (f : Nat → GInt) :
    gSum (dim4 dA) f =
    gSum dA (fun a0 => gSum dA (fun a2 => gSum dA (fun ap0 => gSum dA (fun ap2 =>
      f (pack4 dA a0 a2 ap0 ap2))))) := by
  unfold dim4 pack4
  rw [gSum_mul_eq_double, gSum_mul_eq_double, gSum_mul_eq_double]

theorem gSum_prod4 (dA : Nat) (f0 f1 f2 f3 : Nat → GInt) :
    gSum dA f0 * gSum dA f1 * gSum dA f2 * gSum dA f3 =
    gSum dA (fun r0 => gSum dA (fun r1 => gSum dA (fun r2 => gSum dA (fun r3 =>
      f0 r0 * f1 r1 * f2 r2 * f3 r3)))) := by
  have h2 : ∀ (g h : Nat → GInt), gSum dA g * gSum dA h = gSum dA (fun x => gSum dA (fun y => g x * h y)) := by
    intro g h; rw [gSum_mul_right]; apply gSum_congr; intro x _; exact gSum_mul_left dA _ _
  rw [h2 f0 f1, gSum_mul_right, gSum_mul_right]
  apply gSum_congr; intro r0 _
  rw [gSum_mul_right, gSum_mul_right]
  apply gSum_congr; intro r1 _
  have h23 : (f0 r0 * f1 r1) * gSum dA f2 = gSum dA (fun r2 => f0 r0 * f1 r1 * f2 r2) := gSum_mul_left dA _ _
  rw [h23, gSum_mul_right]
  apply gSum_congr; intro r2 _
  exact gSum_mul_left dA _ _

theorem chain4_succ {dA dB : Nat} {ρ : Mat} (hHerm : isHermitian (dA * dB) ρ)
    (m : Nat) {i j : Nat} (hi : i < dim4 dA) (hj : j < dim4 dA) :
    chain4 dA dB ρ (m + 1) i j =
    matMul (dim4 dA) (chain4 dA dB ρ m) (transferL dA dB ρ) i j := by
  rcases unpack_lt hi with ⟨hi0, hi1, hi2, hi3⟩
  rcases unpack_lt hj with ⟨hj0, hj1, hj2, hj3⟩
  unfold matMul
  rw [gSum_dim4]
  unfold chain4
  simp only [sumSeq]
  have hmove :
      gSum dB (fun xb1 => sumSeq dB m (fun b1 =>
        gSum dB (fun xb2 => sumSeq dB m (fun b2 =>
          gSum dB (fun xc1 => sumSeq dB m (fun c1 =>
            gSum dB (fun xc2 => sumSeq dB m (fun c2 =>
              prodSlice dA dB ρ (fun t => if t = m then xb1 else b1 t) (fun t => if t = m then xc1 else c1 t) (m + 1) (unpack0 dA i) (unpack0 dA j) *
              prodSlice dA dB ρ (fun t => if t = m then xb2 else b2 t) (fun t => if t = m then xc2 else c2 t) (m + 1) (unpack1 dA i) (unpack1 dA j) *
              (prodSlice dA dB ρ (fun t => if t = m then xb2 else b2 t) (fun t => if t = m then xc1 else c1 t) (m + 1) (unpack2 dA i) (unpack2 dA j)).conj *
              (prodSlice dA dB ρ (fun t => if t = m then xb1 else b1 t) (fun t => if t = m then xc2 else c2 t) (m + 1) (unpack3 dA i) (unpack3 dA j)).conj)))))))) =
      gSum dB (fun xb1 => gSum dB (fun xb2 => gSum dB (fun xc1 => gSum dB (fun xc2 =>
        sumSeq dB m (fun b1 => sumSeq dB m (fun b2 => sumSeq dB m (fun c1 => sumSeq dB m (fun c2 =>
          matMul dA (prodSlice dA dB ρ b1 c1 m) (sliceA dB ρ xb1 xc1) (unpack0 dA i) (unpack0 dA j) *
          matMul dA (prodSlice dA dB ρ b2 c2 m) (sliceA dB ρ xb2 xc2) (unpack1 dA i) (unpack1 dA j) *
          (matMul dA (prodSlice dA dB ρ b2 c1 m) (sliceA dB ρ xb2 xc1) (unpack2 dA i) (unpack2 dA j)).conj *
          (matMul dA (prodSlice dA dB ρ b1 c2 m) (sliceA dB ρ xb1 xc2) (unpack3 dA i) (unpack3 dA j)).conj)))))))) := by
    apply gSum_congr; intro xb1 _
    rw [sumSeq_swap_gSum]
    apply gSum_congr; intro xb2 _
    have s1 : ∀ b1, sumSeq dB m (fun b2 => gSum dB (fun xc1 => sumSeq dB m (fun c1 =>
        gSum dB (fun xc2 => sumSeq dB m (fun c2 =>
          prodSlice dA dB ρ (fun t => if t = m then xb1 else b1 t) (fun t => if t = m then xc1 else c1 t) (m + 1) (unpack0 dA i) (unpack0 dA j) *
          prodSlice dA dB ρ (fun t => if t = m then xb2 else b2 t) (fun t => if t = m then xc2 else c2 t) (m + 1) (unpack1 dA i) (unpack1 dA j) *
          (prodSlice dA dB ρ (fun t => if t = m then xb2 else b2 t) (fun t => if t = m then xc1 else c1 t) (m + 1) (unpack2 dA i) (unpack2 dA j)).conj *
          (prodSlice dA dB ρ (fun t => if t = m then xb1 else b1 t) (fun t => if t = m then xc2 else c2 t) (m + 1) (unpack3 dA i) (unpack3 dA j)).conj))))) =
        gSum dB (fun xc1 => gSum dB (fun xc2 => sumSeq dB m (fun b2 => sumSeq dB m (fun c1 => sumSeq dB m (fun c2 =>
          matMul dA (prodSlice dA dB ρ b1 c1 m) (sliceA dB ρ xb1 xc1) (unpack0 dA i) (unpack0 dA j) *
          matMul dA (prodSlice dA dB ρ b2 c2 m) (sliceA dB ρ xb2 xc2) (unpack1 dA i) (unpack1 dA j) *
          (matMul dA (prodSlice dA dB ρ b2 c1 m) (sliceA dB ρ xb2 xc1) (unpack2 dA i) (unpack2 dA j)).conj *
          (matMul dA (prodSlice dA dB ρ b1 c2 m) (sliceA dB ρ xb1 xc2) (unpack3 dA i) (unpack3 dA j)).conj))))) := by
      intro b1
      rw [sumSeq_swap_gSum]
      apply gSum_congr; intro xc1 _
      have s2 : ∀ b2, sumSeq dB m (fun c1 => gSum dB (fun xc2 => sumSeq dB m (fun c2 =>
          prodSlice dA dB ρ (fun t => if t = m then xb1 else b1 t) (fun t => if t = m then xc1 else c1 t) (m + 1) (unpack0 dA i) (unpack0 dA j) *
          prodSlice dA dB ρ (fun t => if t = m then xb2 else b2 t) (fun t => if t = m then xc2 else c2 t) (m + 1) (unpack1 dA i) (unpack1 dA j) *
          (prodSlice dA dB ρ (fun t => if t = m then xb2 else b2 t) (fun t => if t = m then xc1 else c1 t) (m + 1) (unpack2 dA i) (unpack2 dA j)).conj *
          (prodSlice dA dB ρ (fun t => if t = m then xb1 else b1 t) (fun t => if t = m then xc2 else c2 t) (m + 1) (unpack3 dA i) (unpack3 dA j)).conj))) =
          gSum dB (fun xc2 => sumSeq dB m (fun c1 => sumSeq dB m (fun c2 =>
            matMul dA (prodSlice dA dB ρ b1 c1 m) (sliceA dB ρ xb1 xc1) (unpack0 dA i) (unpack0 dA j) *
            matMul dA (prodSlice dA dB ρ b2 c2 m) (sliceA dB ρ xb2 xc2) (unpack1 dA i) (unpack1 dA j) *
            (matMul dA (prodSlice dA dB ρ b2 c1 m) (sliceA dB ρ xb2 xc1) (unpack2 dA i) (unpack2 dA j)).conj *
            (matMul dA (prodSlice dA dB ρ b1 c2 m) (sliceA dB ρ xb1 xc2) (unpack3 dA i) (unpack3 dA j)).conj))) := by
        intro b2
        rw [sumSeq_swap_gSum]
        apply gSum_congr; intro xc2 _
        apply sumSeq_congr; intro c1 _
        apply sumSeq_congr; intro c2 _
        have hc1 : ∀ x y, prodSlice dA dB ρ (fun t => if t = m then xb1 else b1 t) (fun t => if t = m then xc1 else c1 t) m x y =
            prodSlice dA dB ρ b1 c1 m x y := prodSlice_congr (fun t ht => by simp [Nat.ne_of_lt ht]) (fun t ht => by simp [Nat.ne_of_lt ht])
        have hc2 : ∀ x y, prodSlice dA dB ρ (fun t => if t = m then xb2 else b2 t) (fun t => if t = m then xc2 else c2 t) m x y =
            prodSlice dA dB ρ b2 c2 m x y := prodSlice_congr (fun t ht => by simp [Nat.ne_of_lt ht]) (fun t ht => by simp [Nat.ne_of_lt ht])
        have hc3 : ∀ x y, prodSlice dA dB ρ (fun t => if t = m then xb2 else b2 t) (fun t => if t = m then xc1 else c1 t) m x y =
            prodSlice dA dB ρ b2 c1 m x y := prodSlice_congr (fun t ht => by simp [Nat.ne_of_lt ht]) (fun t ht => by simp [Nat.ne_of_lt ht])
        have hc4 : ∀ x y, prodSlice dA dB ρ (fun t => if t = m then xb1 else b1 t) (fun t => if t = m then xc2 else c2 t) m x y =
            prodSlice dA dB ρ b1 c2 m x y := prodSlice_congr (fun t ht => by simp [Nat.ne_of_lt ht]) (fun t ht => by simp [Nat.ne_of_lt ht])
        change matMul dA (prodSlice dA dB ρ (fun t => if t = m then xb1 else b1 t) (fun t => if t = m then xc1 else c1 t) m) (sliceA dB ρ (if m = m then xb1 else b1 m) (if m = m then xc1 else c1 m)) _ _ *
               matMul dA (prodSlice dA dB ρ (fun t => if t = m then xb2 else b2 t) (fun t => if t = m then xc2 else c2 t) m) (sliceA dB ρ (if m = m then xb2 else b2 m) (if m = m then xc2 else c2 m)) _ _ *
               (matMul dA (prodSlice dA dB ρ (fun t => if t = m then xb2 else b2 t) (fun t => if t = m then xc1 else c1 t) m) (sliceA dB ρ (if m = m then xb2 else b2 m) (if m = m then xc1 else c1 m)) _ _).conj *
               (matMul dA (prodSlice dA dB ρ (fun t => if t = m then xb1 else b1 t) (fun t => if t = m then xc2 else c2 t) m) (sliceA dB ρ (if m = m then xb1 else b1 m) (if m = m then xc2 else c2 m)) _ _).conj = _
        simp only [ite_true]
        rw [matMul_congr_left (fun x y _ => hc1 x y), matMul_congr_left (fun x y _ => hc2 x y),
            matMul_congr_left (fun x y _ => hc3 x y), matMul_congr_left (fun x y _ => hc4 x y)]
      rw [sumSeq_congr (fun b2 _ => s2 b2), sumSeq_swap_gSum]
    rw [sumSeq_congr (fun b1 _ => s1 b1), sumSeq_swap_gSum]
    apply gSum_congr; intro xc1 _
    rw [sumSeq_swap_gSum]
  rw [hmove]
  have hexpand : ∀ (xb1 xb2 xc1 xc2 : Nat) (b1 b2 c1 c2 : Nat → Nat),
      matMul dA (prodSlice dA dB ρ b1 c1 m) (sliceA dB ρ xb1 xc1) (unpack0 dA i) (unpack0 dA j) *
      matMul dA (prodSlice dA dB ρ b2 c2 m) (sliceA dB ρ xb2 xc2) (unpack1 dA i) (unpack1 dA j) *
      (matMul dA (prodSlice dA dB ρ b2 c1 m) (sliceA dB ρ xb2 xc1) (unpack2 dA i) (unpack2 dA j)).conj *
      (matMul dA (prodSlice dA dB ρ b1 c2 m) (sliceA dB ρ xb1 xc2) (unpack3 dA i) (unpack3 dA j)).conj =
      gSum dA (fun r0 => gSum dA (fun r1 => gSum dA (fun r2 => gSum dA (fun r3 =>
        (prodSlice dA dB ρ b1 c1 m (unpack0 dA i) r0 *
         prodSlice dA dB ρ b2 c2 m (unpack1 dA i) r1 *
         (prodSlice dA dB ρ b2 c1 m (unpack2 dA i) r2).conj *
         (prodSlice dA dB ρ b1 c2 m (unpack3 dA i) r3).conj) *
        (sliceA dB ρ xb1 xc1 r0 (unpack0 dA j) *
         sliceA dB ρ xb2 xc2 r1 (unpack1 dA j) *
         (sliceA dB ρ xb2 xc1 r2 (unpack2 dA j)).conj *
         (sliceA dB ρ xb1 xc2 r3 (unpack3 dA j)).conj))))) := by
    intro xb1 xb2 xc1 xc2 b1 b2 c1 c2
    unfold matMul
    rw [gSum_conj, gSum_conj, gSum_prod4]
    apply gSum_congr; intro r0 _
    apply gSum_congr; intro r1 _
    apply gSum_congr; intro r2 _
    apply gSum_congr; intro r3 _
    rw [GInt.conj_mul, GInt.conj_mul]
    have comm4 : ∀ x y z w : GInt, (x * y) * (z * w) = (x * z) * (y * w) := by
      intro x y z w
      calc (x * y) * (z * w) = x * (y * (z * w)) := GInt.mul_assoc _ _ _
        _ = x * ((y * z) * w) := by rw [GInt.mul_assoc]
        _ = x * ((z * y) * w) := by rw [GInt.mul_comm y z]
        _ = x * (z * (y * w)) := by rw [GInt.mul_assoc]
        _ = (x * z) * (y * w) := (GInt.mul_assoc _ _ _).symm
    have h1 := comm4 (prodSlice dA dB ρ b1 c1 m (unpack0 dA i) r0) (sliceA dB ρ xb1 xc1 r0 (unpack0 dA j))
                     (prodSlice dA dB ρ b2 c2 m (unpack1 dA i) r1) (sliceA dB ρ xb2 xc2 r1 (unpack1 dA j))
    have h2 := comm4 (prodSlice dA dB ρ b1 c1 m (unpack0 dA i) r0 * prodSlice dA dB ρ b2 c2 m (unpack1 dA i) r1)
                     (sliceA dB ρ xb1 xc1 r0 (unpack0 dA j) * sliceA dB ρ xb2 xc2 r1 (unpack1 dA j))
                     (prodSlice dA dB ρ b2 c1 m (unpack2 dA i) r2).conj (sliceA dB ρ xb2 xc1 r2 (unpack2 dA j)).conj
    have h3 := comm4 (prodSlice dA dB ρ b1 c1 m (unpack0 dA i) r0 * prodSlice dA dB ρ b2 c2 m (unpack1 dA i) r1 *
                      (prodSlice dA dB ρ b2 c1 m (unpack2 dA i) r2).conj)
                     (sliceA dB ρ xb1 xc1 r0 (unpack0 dA j) * sliceA dB ρ xb2 xc2 r1 (unpack1 dA j) *
                      (sliceA dB ρ xb2 xc1 r2 (unpack2 dA j)).conj)
                     (prodSlice dA dB ρ b1 c2 m (unpack3 dA i) r3).conj (sliceA dB ρ xb1 xc2 r3 (unpack3 dA j)).conj
    rw [h1, h2, h3]
  have hstep1 :
      gSum dB (fun xb1 => gSum dB (fun xb2 => gSum dB (fun xc1 => gSum dB (fun xc2 =>
        sumSeq dB m (fun b1 => sumSeq dB m (fun b2 => sumSeq dB m (fun c1 => sumSeq dB m (fun c2 =>
          matMul dA (prodSlice dA dB ρ b1 c1 m) (sliceA dB ρ xb1 xc1) (unpack0 dA i) (unpack0 dA j) *
          matMul dA (prodSlice dA dB ρ b2 c2 m) (sliceA dB ρ xb2 xc2) (unpack1 dA i) (unpack1 dA j) *
          (matMul dA (prodSlice dA dB ρ b2 c1 m) (sliceA dB ρ xb2 xc1) (unpack2 dA i) (unpack2 dA j)).conj *
          (matMul dA (prodSlice dA dB ρ b1 c2 m) (sliceA dB ρ xb1 xc2) (unpack3 dA i) (unpack3 dA j)).conj)))))))) =
      gSum dA (fun r0 => gSum dA (fun r1 => gSum dA (fun r2 => gSum dA (fun r3 =>
        (sumSeq dB m (fun b1 => sumSeq dB m (fun b2 => sumSeq dB m (fun c1 => sumSeq dB m (fun c2 =>
          prodSlice dA dB ρ b1 c1 m (unpack0 dA i) r0 *
          prodSlice dA dB ρ b2 c2 m (unpack1 dA i) r1 *
          (prodSlice dA dB ρ b2 c1 m (unpack2 dA i) r2).conj *
          (prodSlice dA dB ρ b1 c2 m (unpack3 dA i) r3).conj))))) *
        (gSum dB (fun xb1 => gSum dB (fun xb2 => gSum dB (fun xc1 => gSum dB (fun xc2 =>
          sliceA dB ρ xb1 xc1 r0 (unpack0 dA j) *
          sliceA dB ρ xb2 xc2 r1 (unpack1 dA j) *
          (sliceA dB ρ xb2 xc1 r2 (unpack2 dA j)).conj *
          (sliceA dB ρ xb1 xc2 r3 (unpack3 dA j)).conj))))))))) := by
    have hA : gSum dB (fun xb1 => gSum dB (fun xb2 => gSum dB (fun xc1 => gSum dB (fun xc2 =>
        sumSeq dB m (fun b1 => sumSeq dB m (fun b2 => sumSeq dB m (fun c1 => sumSeq dB m (fun c2 =>
          matMul dA (prodSlice dA dB ρ b1 c1 m) (sliceA dB ρ xb1 xc1) (unpack0 dA i) (unpack0 dA j) *
          matMul dA (prodSlice dA dB ρ b2 c2 m) (sliceA dB ρ xb2 xc2) (unpack1 dA i) (unpack1 dA j) *
          (matMul dA (prodSlice dA dB ρ b2 c1 m) (sliceA dB ρ xb2 xc1) (unpack2 dA i) (unpack2 dA j)).conj *
          (matMul dA (prodSlice dA dB ρ b1 c2 m) (sliceA dB ρ xb1 xc2) (unpack3 dA i) (unpack3 dA j)).conj)))))))) =
        gSum dB (fun xb1 => gSum dB (fun xb2 => gSum dB (fun xc1 => gSum dB (fun xc2 =>
        gSum dA (fun r0 => gSum dA (fun r1 => gSum dA (fun r2 => gSum dA (fun r3 =>
          sumSeq dB m (fun b1 => sumSeq dB m (fun b2 => sumSeq dB m (fun c1 => sumSeq dB m (fun c2 =>
            (prodSlice dA dB ρ b1 c1 m (unpack0 dA i) r0 *
             prodSlice dA dB ρ b2 c2 m (unpack1 dA i) r1 *
             (prodSlice dA dB ρ b2 c1 m (unpack2 dA i) r2).conj *
             (prodSlice dA dB ρ b1 c2 m (unpack3 dA i) r3).conj) *
            (sliceA dB ρ xb1 xc1 r0 (unpack0 dA j) *
             sliceA dB ρ xb2 xc2 r1 (unpack1 dA j) *
             (sliceA dB ρ xb2 xc1 r2 (unpack2 dA j)).conj *
             (sliceA dB ρ xb1 xc2 r3 (unpack3 dA j)).conj))))))))))))) := by
      apply gSum_congr; intro xb1 _; apply gSum_congr; intro xb2 _
      apply gSum_congr; intro xc1 _; apply gSum_congr; intro xc2 _
      have hsub : sumSeq dB m (fun b1 => sumSeq dB m (fun b2 => sumSeq dB m (fun c1 => sumSeq dB m (fun c2 =>
          matMul dA (prodSlice dA dB ρ b1 c1 m) (sliceA dB ρ xb1 xc1) (unpack0 dA i) (unpack0 dA j) *
          matMul dA (prodSlice dA dB ρ b2 c2 m) (sliceA dB ρ xb2 xc2) (unpack1 dA i) (unpack1 dA j) *
          (matMul dA (prodSlice dA dB ρ b2 c1 m) (sliceA dB ρ xb2 xc1) (unpack2 dA i) (unpack2 dA j)).conj *
          (matMul dA (prodSlice dA dB ρ b1 c2 m) (sliceA dB ρ xb1 xc2) (unpack3 dA i) (unpack3 dA j)).conj)))) =
        sumSeq dB m (fun b1 => sumSeq dB m (fun b2 => sumSeq dB m (fun c1 => sumSeq dB m (fun c2 =>
          gSum dA (fun r0 => gSum dA (fun r1 => gSum dA (fun r2 => gSum dA (fun r3 =>
            (prodSlice dA dB ρ b1 c1 m (unpack0 dA i) r0 *
             prodSlice dA dB ρ b2 c2 m (unpack1 dA i) r1 *
             (prodSlice dA dB ρ b2 c1 m (unpack2 dA i) r2).conj *
             (prodSlice dA dB ρ b1 c2 m (unpack3 dA i) r3).conj) *
            (sliceA dB ρ xb1 xc1 r0 (unpack0 dA j) *
             sliceA dB ρ xb2 xc2 r1 (unpack1 dA j) *
             (sliceA dB ρ xb2 xc1 r2 (unpack2 dA j)).conj *
             (sliceA dB ρ xb1 xc2 r3 (unpack3 dA j)).conj))))))))) := by
        apply sumSeq_congr; intro b1 _; apply sumSeq_congr; intro b2 _
        apply sumSeq_congr; intro c1 _; apply sumSeq_congr; intro c2 _
        exact hexpand xb1 xb2 xc1 xc2 b1 b2 c1 c2
      rw [hsub]
      simp only [sumSeq_swap_gSum]
    rw [hA]
    have g4 : ∀ (G : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → GInt),
        gSum dB (fun x0 => gSum dB (fun x1 => gSum dB (fun x2 => gSum dB (fun x3 =>
          gSum dA (fun r0 => gSum dA (fun r1 => gSum dA (fun r2 => gSum dA (fun r3 => G r0 r1 r2 r3 x0 x1 x2 x3)))))))) =
        gSum dA (fun r0 => gSum dA (fun r1 => gSum dA (fun r2 => gSum dA (fun r3 =>
          gSum dB (fun x0 => gSum dB (fun x1 => gSum dB (fun x2 => gSum dB (fun x3 => G r0 r1 r2 r3 x0 x1 x2 x3)))))))) := by
      intro G
      have g1 : ∀ (H : Nat → Nat → Nat → Nat → Nat → GInt),
          gSum dB (fun x0 => gSum dB (fun x1 => gSum dB (fun x2 => gSum dB (fun x3 => gSum dA (fun r => H r x0 x1 x2 x3))))) =
          gSum dA (fun r => gSum dB (fun x0 => gSum dB (fun x1 => gSum dB (fun x2 => gSum dB (fun x3 => H r x0 x1 x2 x3))))) := by
        intro H
        calc gSum dB (fun x0 => gSum dB (fun x1 => gSum dB (fun x2 => gSum dB (fun x3 => gSum dA (fun r => H r x0 x1 x2 x3)))))
            = gSum dB (fun x0 => gSum dB (fun x1 => gSum dB (fun x2 => gSum dA (fun r => gSum dB (fun x3 => H r x0 x1 x2 x3))))) := by
                apply gSum_congr; intro x0 _; apply gSum_congr; intro x1 _; apply gSum_congr; intro x2 _; exact gSum_swap dB dA _
          _ = gSum dB (fun x0 => gSum dB (fun x1 => gSum dA (fun r => gSum dB (fun x2 => gSum dB (fun x3 => H r x0 x1 x2 x3))))) := by
                apply gSum_congr; intro x0 _; apply gSum_congr; intro x1 _; exact gSum_swap dB dA _
          _ = gSum dB (fun x0 => gSum dA (fun r => gSum dB (fun x1 => gSum dB (fun x2 => gSum dB (fun x3 => H r x0 x1 x2 x3))))) := by
                apply gSum_congr; intro x0 _; exact gSum_swap dB dA _
          _ = gSum dA (fun r => gSum dB (fun x0 => gSum dB (fun x1 => gSum dB (fun x2 => gSum dB (fun x3 => H r x0 x1 x2 x3))))) :=
                gSum_swap dB dA _
      rw [g1]; apply gSum_congr; intro r0 _
      rw [g1]; apply gSum_congr; intro r1 _
      rw [g1]; apply gSum_congr; intro r2 _
      rw [g1]
    rw [g4]
    apply gSum_congr; intro r0 _; apply gSum_congr; intro r1 _
    apply gSum_congr; intro r2 _; apply gSum_congr; intro r3 _
    rw [gSum_mul_left]; apply gSum_congr; intro xb1 _
    rw [gSum_mul_left]; apply gSum_congr; intro xb2 _
    rw [gSum_mul_left]; apply gSum_congr; intro xc1 _
    rw [gSum_mul_left]; apply gSum_congr; intro xc2 _
    simp only [← sumSeq_mul_right]
  rw [hstep1]
  apply gSum_congr; intro r0 hr0
  apply gSum_congr; intro r1 hr1
  apply gSum_congr; intro r2 hr2
  apply gSum_congr; intro r3 hr3
  have hrlt : pack4 dA r0 r1 r2 r3 < dim4 dA := pack4_lt hr0 hr1 hr2 hr3
  rcases unpack_pack4 hr0 hr1 hr2 hr3 with ⟨ur0, ur1, ur2, ur3⟩
  have hright : gSum dB (fun xb1 => gSum dB (fun xb2 => gSum dB (fun xc1 => gSum dB (fun xc2 =>
      sliceA dB ρ xb1 xc1 r0 (unpack0 dA j) *
      sliceA dB ρ xb2 xc2 r1 (unpack1 dA j) *
      (sliceA dB ρ xb2 xc1 r2 (unpack2 dA j)).conj *
      (sliceA dB ρ xb1 xc2 r3 (unpack3 dA j)).conj)))) =
      transferL dA dB ρ (pack4 dA r0 r1 r2 r3) j := by
    rw [← chain4_one hHerm hrlt hj]
    unfold chain4
    simp only [sumSeq, prodSlice, ite_true, ur0, ur1, ur2, ur3]
    apply gSum_congr; intro xb1 _; apply gSum_congr; intro xb2 _
    apply gSum_congr; intro xc1 _; apply gSum_congr; intro xc2 _
    rw [matMul_matId_left _ hr0, matMul_matId_left _ hr1,
        matMul_matId_left _ hr2, matMul_matId_left _ hr3]
  rw [← hright]
  simp only [ur0, ur1, ur2, ur3]

theorem chain4_eq_powPos {dA dB : Nat} {ρ : Mat} (hHerm : isHermitian (dA * dB) ρ) :
    ∀ k i j, i < dim4 dA → j < dim4 dA →
      chain4 dA dB ρ (k + 1) i j = matPowPos (dim4 dA) (transferL dA dB ρ) k i j := by
  intro k
  induction k with
  | zero =>
    intro i j hi hj
    exact chain4_one hHerm hi hj
  | succ k ih =>
    intro i j hi hj
    rw [chain4_succ hHerm (k + 1) hi hj]
    unfold matPowPos matMul
    apply gSum_congr; intro r hr
    rw [ih i r hi hr]

/-- **Theorem 1(a)**: Exact 4-strand transfer-matrix identity for all `dA, dB`,
    all `m = k + 1 ≥ 1`, and all Hermitian `ρ`. -/
theorem Z_dic_eq_trace_Pi_pow {dA dB : Nat} {ρ : Mat} (hHerm : isHermitian (dA * dB) ρ) (k : Nat) :
    Z_dic dA dB (k + 1) ρ =
    matTrace (dim4 dA) (matMul (dim4 dA) (Pi_swap dA) (matPowPos (dim4 dA) (transferL dA dB ρ) k)) := by
  unfold matTrace Pi_swap
  have h1 : gSum (dim4 dA) (fun i =>
      matMul (dim4 dA) (permMat (piSwapIdx dA)) (matPowPos (dim4 dA) (transferL dA dB ρ) k) i i) =
      gSum (dim4 dA) (fun i => chain4 dA dB ρ (k + 1) (piSwapIdx dA i) i) := by
    apply gSum_congr; intro i hi
    rw [permMat_mul_left (piSwapIdx_lt dA) _ hi i]
    exact (chain4_eq_powPos hHerm k (piSwapIdx dA i) i (piSwapIdx_lt dA i hi) hi).symm
  rw [h1, gSum_dim4]
  unfold Z_dic
  have hZ : ∀ (b1 b2 c1 c2 : Nat → Nat),
      matTrace dA (matMul dA (prodSlice dA dB ρ b1 c1 (k + 1)) (prodSlice dA dB ρ b2 c2 (k + 1))) *
      (matTrace dA (matMul dA (prodSlice dA dB ρ b2 c1 (k + 1)) (prodSlice dA dB ρ b1 c2 (k + 1)))).conj =
      gSum dA (fun a0 => gSum dA (fun a2 => gSum dA (fun ap0 => gSum dA (fun ap2 =>
        prodSlice dA dB ρ b1 c1 (k + 1) a2 a0 *
        prodSlice dA dB ρ b2 c2 (k + 1) a0 a2 *
        (prodSlice dA dB ρ b2 c1 (k + 1) ap2 ap0).conj *
        (prodSlice dA dB ρ b1 c2 (k + 1) ap0 ap2).conj)))) := by
    intro b1 b2 c1 c2
    unfold matTrace matMul
    rw [gSum_conj]
    have htr1 : gSum dA (fun a2 => gSum dA (fun a0 =>
        prodSlice dA dB ρ b1 c1 (k + 1) a2 a0 * prodSlice dA dB ρ b2 c2 (k + 1) a0 a2)) =
        gSum dA (fun a0 => gSum dA (fun a2 =>
        prodSlice dA dB ρ b1 c1 (k + 1) a2 a0 * prodSlice dA dB ρ b2 c2 (k + 1) a0 a2)) :=
      gSum_swap dA dA _
    have htr2 : gSum dA (fun ap2 => (gSum dA (fun ap0 =>
        prodSlice dA dB ρ b2 c1 (k + 1) ap2 ap0 * prodSlice dA dB ρ b1 c2 (k + 1) ap0 ap2)).conj) =
        gSum dA (fun ap0 => gSum dA (fun ap2 =>
        (prodSlice dA dB ρ b2 c1 (k + 1) ap2 ap0).conj * (prodSlice dA dB ρ b1 c2 (k + 1) ap0 ap2).conj)) := by
      have hsub : ∀ ap2, (gSum dA (fun ap0 =>
          prodSlice dA dB ρ b2 c1 (k + 1) ap2 ap0 * prodSlice dA dB ρ b1 c2 (k + 1) ap0 ap2)).conj =
          gSum dA (fun ap0 => (prodSlice dA dB ρ b2 c1 (k + 1) ap2 ap0).conj *
                              (prodSlice dA dB ρ b1 c2 (k + 1) ap0 ap2).conj) := by
        intro ap2
        rw [gSum_conj]
        apply gSum_congr; intro ap0 _
        exact GInt.conj_mul _ _
      rw [gSum_congr (fun ap2 _ => hsub ap2)]
      exact gSum_swap dA dA _
    rw [htr1, htr2, gSum_mul_right]
    apply gSum_congr; intro a0 _
    rw [gSum_mul_right]
    apply gSum_congr; intro a2 _
    rw [gSum_mul_left]
    apply gSum_congr; intro ap0 _
    rw [gSum_mul_left]
    apply gSum_congr; intro ap2 _
    exact (GInt.mul_assoc _ _ _).symm
  rw [sumSeq_congr (fun b1 _ => sumSeq_congr (fun b2 _ => sumSeq_congr (fun c1 _ => sumSeq_congr (fun c2 _ => hZ b1 b2 c1 c2))))]
  simp only [sumSeq_swap_gSum]
  apply gSum_congr; intro a0 ha0
  apply gSum_congr; intro a2 ha2
  apply gSum_congr; intro ap0 hap0
  apply gSum_congr; intro ap2 hap2
  unfold chain4 piSwapIdx
  rcases unpack_pack4 ha0 ha2 hap0 hap2 with ⟨u0, u1, u2, u3⟩
  rcases unpack_pack4 ha2 ha0 hap2 hap0 with ⟨v0, v1, v2, v3⟩
  simp only [u0, u1, u2, u3, v0, v1, v2, v3]

theorem powPos_piSwap_invariant (dA dB : Nat) (ρ : Mat) :
    ∀ k r s, r < dim4 dA → s < dim4 dA →
      matPowPos (dim4 dA) (transferL dA dB ρ) k (piSwapIdx dA r) (piSwapIdx dA s) =
      matPowPos (dim4 dA) (transferL dA dB ρ) k r s := by
  intro k
  induction k with
  | zero => intro r s hr hs; exact transferL_piSwap_invariant dA dB ρ hr hs
  | succ k ih =>
    intro r s hr hs
    unfold matPowPos matMul
    have h1 : gSum (dim4 dA) (fun t =>
        matPowPos (dim4 dA) (transferL dA dB ρ) k (piSwapIdx dA r) t *
        transferL dA dB ρ t (piSwapIdx dA s)) =
        gSum (dim4 dA) (fun t =>
        matPowPos (dim4 dA) (transferL dA dB ρ) k (piSwapIdx dA r) (piSwapIdx dA t) *
        transferL dA dB ρ (piSwapIdx dA t) (piSwapIdx dA s)) :=
      (gSum_involution (piSwapIdx_lt dA) (piSwapIdx_invol dA) _).symm
    rw [h1]
    apply gSum_congr; intro t ht
    rw [ih r t hr ht, transferL_piSwap_invariant dA dB ρ ht hs]

/-- **Theorem 1(d)**: Universal reality of `Z_{Dic_m}(ρ; r, s, 1)` for all Hermitian `ρ`. -/
theorem Z_dic_im_eq_zero {dA dB : Nat} {ρ : Mat} (hHerm : isHermitian (dA * dB) ρ) (k : Nat) :
    (Z_dic dA dB (k + 1) ρ).im = 0 := by
  apply GInt.conj_eq_self_imp_im_zero
  rw [Z_dic_eq_trace_Pi_pow hHerm k]
  unfold matTrace Pi_swap
  rw [gSum_conj]
  have h1 : gSum (dim4 dA) (fun i =>
      (matMul (dim4 dA) (permMat (piSwapIdx dA)) (matPowPos (dim4 dA) (transferL dA dB ρ) k) i i).conj) =
      gSum (dim4 dA) (fun i =>
      matPowPos (dim4 dA) (transferL dA dB ρ) k (pSwapIdx dA i) (piSwapIdx dA (pSwapIdx dA i))) := by
    apply gSum_congr; intro i hi
    rw [permMat_mul_left (piSwapIdx_lt dA) _ hi i]
    have hpi := piSwapIdx_lt dA i hi
    have hps := matAdj_matPowPos_pseudo (pSwapIdx_lt dA) (pSwapIdx_invol dA)
      (fun r s hr hs => transferL_pseudo_hermitian_entry hHerm hr hs) k i (piSwapIdx dA i) hi hpi
    rw [← piSwapIdx_comm_pSwapIdx dA i hi] at hps
    exact hps
  rw [h1]
  rw [gSum_involution (pSwapIdx_lt dA) (pSwapIdx_invol dA)
      (fun i => matPowPos (dim4 dA) (transferL dA dB ρ) k i (piSwapIdx dA i))]
  apply gSum_congr; intro i hi
  rw [permMat_mul_left (piSwapIdx_lt dA) _ hi i]
  have hfin := powPos_piSwap_invariant dA dB ρ k i (piSwapIdx dA i) hi (piSwapIdx_lt dA i hi)
  rw [piSwapIdx_invol dA i hi] at hfin
  exact hfin.symm

end DicyclicTransfer
