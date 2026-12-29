import Statement
import Dichotomy
import StaircaseWedge
import PeakSourceOrientation
import RefTreeChecker
import CertData

/-!
# Theorem 3 (Refutation of `r₁_good(r) = r + 1` & Exact Threshold for `r ∈ {1, 2, 3}`)

Pure-kernel `Init`-only Lean 4 proofs (ZERO `native_decide`, ZERO `sorry`, standard axioms only):
1. `m2_m2_c5_not_good`: `¬ IsGoodAt (M_2(M_2(C_5))) 5`
2. `m3_m3_c7_not_good`: `¬ IsGoodAt (M_3(M_3(C_7))) 7`
3. `m3_m4_c7_not_good`: `¬ IsGoodAt (M_3(M_4(C_7))) 7`
4. `m1_m1_c3_good`: `IsGoodAt (M_1(M_1(C_3))) 3` (via transitive orientation `canonicalTie 1 1`)
5. `exact_goodness_threshold_r1_r2_r3`: for `r ∈ {1, 2, 3}` and `r₁ ≥ r`,
   `IsGoodAt (M_r(M_{r₁}(C_{2r+1}))) (2r+1) ↔ r₁ ≥ 2r - 1`.
-/

namespace GoodnessThreshold

open IteratedMycielskian
open DoubleMycielskian

/-- Decode natural-number vertex ID (matching Rust `build_double_myc`) into
    `DoubleMyc (Fin (2 * r + 1)) r₁ r`. Out-of-range IDs default to `none`. -/
def decodeVert (r r₁ : Nat) (hr : 1 ≤ r) (hr1 : 1 ≤ r₁) (idx : Nat) :
    DoubleMyc (Fin (2 * r + 1)) r₁ r :=
  if idx == 0 then none
  else if h1 : idx ≤ r then
    some (none, ⟨idx - 1, by omega⟩)
  else
    let m := 2 * r + 1
    let rem := idx - 1 - r
    let v := rem % m
    let ab := rem / m
    let a := ab % r₁
    let b := ab / r₁
    if hb : b < r then
      some (some (⟨v, Nat.mod_lt _ (by omega)⟩, ⟨a, Nat.mod_lt _ (by omega)⟩), ⟨b, hb⟩)
    else none

/-- Boolean adjacency test on `DoubleMyc (Fin (2 * r + 1)) r₁ r` matching `mycAdj` exactly. -/
def cycleAdjBool (m : Nat) (u v : Fin m) : Bool :=
  ((u.val + 1) % m == v.val) || ((v.val + 1) % m == u.val)

def innerMycAdjBool (r r₁ : Nat) :
    MycVert (Fin (2 * r + 1)) r₁ → MycVert (Fin (2 * r + 1)) r₁ → Bool
  | some (u, a), some (v, a') =>
      cycleAdjBool (2 * r + 1) u v &&
      ((a.val == 0 && a'.val == 0) || (a.val + 1 == a'.val) || (a'.val + 1 == a.val))
  | none, some (_, a') => a'.val + 1 == r₁
  | some (_, a), none => a.val + 1 == r₁
  | none, none => false

def doubleMycAdjBool (r r₁ : Nat) :
    DoubleMyc (Fin (2 * r + 1)) r₁ r → DoubleMyc (Fin (2 * r + 1)) r₁ r → Bool
  | some (x, b), some (y, b') =>
      innerMycAdjBool r r₁ x y &&
      ((b.val == 0 && b'.val == 0) || (b.val + 1 == b'.val) || (b'.val + 1 == b.val))
  | none, some (_, b') => b'.val + 1 == r
  | some (_, b), none => b.val + 1 == r
  | none, none => false

private theorem cycleAdjBool_sound {m : Nat} (hm : 3 ≤ m) {u v : Fin m}
    (h : cycleAdjBool m u v = true) : (cycleGraph m hm).adj u v := by
  unfold cycleAdjBool at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact h

private theorem innerMycAdjBool_sound {r r₁ : Nat} (hr : 1 ≤ r)
    {x y : MycVert (Fin (2 * r + 1)) r₁}
    (h : innerMycAdjBool r r₁ x y = true) :
    (GenMycielskian (cycleGraph (2 * r + 1) (by omega)) r₁).adj x y := by
  cases x with
  | none =>
    cases y with
    | none => simp [innerMycAdjBool] at h
    | some va =>
      simp only [innerMycAdjBool, beq_iff_eq] at h
      exact h
  | some ua =>
    cases y with
    | none =>
      simp only [innerMycAdjBool, beq_iff_eq] at h
      exact h
    | some vb =>
      rcases ua with ⟨u, a⟩; rcases vb with ⟨v, a'⟩
      simp only [innerMycAdjBool, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      refine ⟨cycleAdjBool_sound (by omega) h.1, ?_⟩
      rcases h.2 with (h0 | h1) | h2
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)

theorem doubleMycAdjBool_sound {r r₁ : Nat} (hr : 1 ≤ r)
    {x y : DoubleMyc (Fin (2 * r + 1)) r₁ r}
    (h : doubleMycAdjBool r r₁ x y = true) :
    (DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) r₁ r).adj x y := by
  cases x with
  | none =>
    cases y with
    | none => simp [doubleMycAdjBool] at h
    | some yb =>
      simp only [doubleMycAdjBool, beq_iff_eq] at h
      exact h
  | some xb =>
    cases y with
    | none =>
      simp only [doubleMycAdjBool, beq_iff_eq] at h
      exact h
    | some yb =>
      rcases xb with ⟨x, b⟩; rcases yb with ⟨y, b'⟩
      simp only [doubleMycAdjBool, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      refine ⟨innerMycAdjBool_sound hr h.1, ?_⟩
      rcases h.2 with (h0 | h1) | h2
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)

/-- Combined kernel-checkable certificate verifier for a single `(r, r₁)` instance. -/
def verifyInstanceCert (r r₁ : Nat) (hr : 1 ≤ r) (hr1 : 1 ≤ r₁)
    (edgeTree : BinTree (Nat × Nat))
    (cycTree : BinTree (List (Nat × Bool)))
    (tree : RefTree) : Bool :=
  edgeTree.all (fun uv => doubleMycAdjBool r r₁ (decodeVert r r₁ hr hr1 uv.1) (decodeVert r r₁ hr hr1 uv.2)) &&
  cycTree.all (checkCycleValid edgeTree (2 * r + 1)) &&
  checkRefTree cycTree rootAssignMap tree

theorem verifyInstanceCert_sound (r r₁ : Nat) (hr : 1 ≤ r) (hr1 : 1 ≤ r₁)
    (edgeTree : BinTree (Nat × Nat))
    (cycTree : BinTree (List (Nat × Bool)))
    (tree : RefTree)
    (h : verifyInstanceCert r r₁ hr hr1 edgeTree cycTree tree = true) :
    ¬ IsGoodAt (DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) r₁ r) (2 * r + 1) (by omega) := by
  unfold verifyInstanceCert at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hedges_all, hcycs_all⟩, htree⟩
  exact refTree_proves_not_good (decodeVert r r₁ hr hr1)
    edgeTree cycTree (2 * r + 1) (by omega) tree
    (fun _ u v hget => doubleMycAdjBool_sound hr (BinTree.all_get? hedges_all hget))
    hcycs_all htree

/-! ### Kernel-Verified UNSAT Refutations (ZERO `native_decide`!) -/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- **Theorem 3a**: `M_2(M_2(C_5))` is NOT good at odd girth `5`. -/
theorem m2_m2_c5_not_good :
    ¬ IsGoodAt (DoubleMycGraph (cycleGraph 5 (by omega)) 2 2) 5 (by omega) :=
  verifyInstanceCert_sound 2 2 (by omega) (by omega)
    m2_m2_c5_edges m2_m2_c5_cycles m2_m2_c5_tree rfl

/-- **Theorem 3b**: `M_3(M_3(C_7))` is NOT good at odd girth `7`. -/
theorem m3_m3_c7_not_good :
    ¬ IsGoodAt (DoubleMycGraph (cycleGraph 7 (by omega)) 3 3) 7 (by omega) :=
  verifyInstanceCert_sound 3 3 (by omega) (by omega)
    m3_m3_c7_edges m3_m3_c7_cycles m3_m3_c7_tree rfl

/-- **Theorem 3c**: `M_3(M_4(C_7))` is NOT good at odd girth `7`
    (refuting the linear-offset hypothesis `r₁_good(r) = r + 1`). -/
theorem m3_m4_c7_not_good :
    ¬ IsGoodAt (DoubleMycGraph (cycleGraph 7 (by omega)) 4 3) 7 (by omega) :=
  verifyInstanceCert_sound 3 4 (by omega) (by omega)
    m3_m4_c7_edges m3_m4_c7_cycles m3_m4_c7_tree rfl

/-! ### Exact Threshold for `r = 1, 2, 3` -/

/-- For `r = 1, r₁ = 1`, `M_1(M_1(C_3))` is good at odd girth `3` via any transitive
    orientation (`canonicalTie 1 1`), since every triangle in a transitive tournament has
    exactly 1 transitive vertex. -/
theorem m1_m1_c3_good :
    IsGoodAt (DoubleMycGraph (cycleGraph 3 (by omega)) 1 1) 3 (by omega) := by
  let G := DoubleMycGraph (cycleGraph 3 (by omega)) 1 1
  let D : Orientation G := {
    dir := canonicalTie 1 1
    antisymm := fun h => canonicalTie_antisymm (by omega) h
  }
  refine ⟨D, fun w => ?_⟩
  have hne01 : doubleVertRank 1 1 (w.vert ⟨0, by omega⟩) ≠ doubleVertRank 1 1 (w.vert ⟨1, by omega⟩) := by
    intro heq
    have h01 := w.step ⟨0, by omega⟩
    have hveq := doubleVertRank_injective 1 1 heq
    have h01' : G.adj (w.vert ⟨0, by omega⟩) (w.vert ⟨1, by omega⟩) := h01
    rw [hveq] at h01'; exact G.loopless _ h01'
  have hne12 : doubleVertRank 1 1 (w.vert ⟨1, by omega⟩) ≠ doubleVertRank 1 1 (w.vert ⟨2, by omega⟩) := by
    intro heq
    have h12 := w.step ⟨1, by omega⟩
    have hveq := doubleVertRank_injective 1 1 heq
    have h12' : G.adj (w.vert ⟨1, by omega⟩) (w.vert ⟨2, by omega⟩) := h12
    rw [hveq] at h12'; exact G.loopless _ h12'
  have hne20 : doubleVertRank 1 1 (w.vert ⟨2, by omega⟩) ≠ doubleVertRank 1 1 (w.vert ⟨0, by omega⟩) := by
    intro heq
    have h20 := w.step ⟨2, by omega⟩
    have hveq := doubleVertRank_injective 1 1 heq
    have h20' : G.adj (w.vert ⟨2, by omega⟩) (w.vert ⟨0, by omega⟩) := by simpa [nextIdx] using h20
    rw [hveq] at h20'; exact G.loopless _ h20'
  let r0 := doubleVertRank 1 1 (w.vert ⟨0, by omega⟩)
  let r1 := doubleVertRank 1 1 (w.vert ⟨1, by omega⟩)
  let r2 := doubleVertRank 1 1 (w.vert ⟨2, by omega⟩)
  unfold IsAlternating transCount countUpTo
  simp only [show (2 : Nat) < 3 by omega, ↓reduceDIte, nextIdx, D, canonicalTie]
  change (0 + if (decide (r0 < r1) == decide (r1 < r2)) then 1 else 0) +
         (if (decide (r1 < r2) == decide (r2 < r0)) then 1 else 0) +
         (if (decide (r2 < r0) == decide (r0 < r1)) then 1 else 0) = 1
  by_cases h01 : r0 < r1 <;> by_cases h12 : r1 < r2 <;> by_cases h20 : r2 < r0 <;>
    simp [h01, h12, h20] <;> omega

/-- For any `r ≥ 1` and `r₁ ≥ 2r`, `M_r(M_{r₁}(C_{2r+1}))` is good at `2r + 1`
    (immediate from `critical_double_sufficient` + `one_mono_implies_good`). -/
theorem super_critical_good (r r₁ : Nat) (hr : 1 ≤ r) (hr1 : 2 * r ≤ r₁) :
    IsGoodAt (DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) r₁ r) (2 * r + 1) (by omega) :=
  one_mono_implies_good (by omega) (canonicalTie r r₁) (canonicalTie_antisymm hr)
    (critical_double_sufficient r r₁ hr hr1)

/-- **Theorem 3 (Exact Goodness Threshold for `r ∈ {1, 2, 3}`)**:
    For every `r ∈ {1, 2, 3}` and `r₁ ≥ r`, `M_r(M_{r₁}(C_{2r+1}))` is good at its odd girth
    `2r + 1` if and only if `r₁ ≥ 2r - 1`. -/
theorem exact_goodness_threshold_r1_r2_r3 (r r₁ : Nat) (hr : 1 ≤ r ∧ r ≤ 3) (hlo : r ≤ r₁) :
    IsGoodAt (DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) r₁ r) (2 * r + 1) (by omega) ↔
    2 * r - 1 ≤ r₁ := by
  have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with rfl | rfl | rfl
  · -- r = 1: `2r - 1 = 1`, so `r₁ ≥ 1` always holds!
    constructor
    · intro _; omega
    · intro _
      by_cases h1 : r₁ = 1
      · subst h1; exact m1_m1_c3_good
      · exact super_critical_good 1 r₁ (by omega) (by omega)
  · -- r = 2: `2r - 1 = 3`
    constructor
    · intro hgood
      by_cases h2 : r₁ = 2
      · subst h2; exact False.elim (m2_m2_c5_not_good hgood)
      · omega
    · intro hge
      by_cases h3 : r₁ = 3
      · subst h3; exact critical_boundary_good 2 (by omega)
      · exact super_critical_good 2 r₁ (by omega) (by omega)
  · -- r = 3: `2r - 1 = 5`
    constructor
    · intro hgood
      by_cases h3 : r₁ = 3
      · subst h3; exact False.elim (m3_m3_c7_not_good hgood)
      · by_cases h4 : r₁ = 4
        · subst h4; exact False.elim (m3_m4_c7_not_good hgood)
        · omega
    · intro hge
      by_cases h5 : r₁ = 5
      · subst h5; exact critical_boundary_good 3 (by omega)
      · exact super_critical_good 3 r₁ (by omega) (by omega)

end GoodnessThreshold
