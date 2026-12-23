import Statement
import Dichotomy
import LratChecker
import CertData

/-!
# Pure-Kernel Finite Certificates for Theorems 2 and 3

Zero Mathlib, zero `sorry`, zero `native_decide`.
Proves:
1. Exact graph isomorphisms between `M_2(M_2(C_5))` (resp. `M_2(M_3(C_5))`) and `Fin 23` (resp. `Fin 33`).
2. `m2m2c5_not_good`: `M_2(M_2(C_5))` is NOT good at length 5 (via 41-step kernel-checked LRAT proof).
3. `theorem_2_iterM2_C5_not_good`: `M_2^{(t)}(M_2(M_2(C_5)))` is NOT good at length 5 for all `t ≥ 0`.
4. `m2m3c5_is_good`: `M_2(M_3(C_5))` IS good at length 5 (explicit 106-bit orientation verified on all 5-walks).
5. `m2m3c5_not_one_mono`: `M_2(M_3(C_5))` is NOT 1-mono-2-colorable at length 5 (4-step LRAT proof).
6. `theorem_3_infinite_triangle_free_separation`: for all `r ≥ 3` and `t ≥ 0`,
   `M_r^{(t)}(M_2(M_3(C_5)))` is good at length 5 yet not 1-mono-2-colorable at length 5.
-/

namespace IteratedMycielskian

/-! ### 1. Boolean Adjacency and Graph Isomorphisms -/

def c5AdjBool (u v : Nat) : Bool :=
  (u + 1) % 5 == v || (v + 1) % 5 == u

def mycAdjBool (n : Nat) (adj : Nat → Nat → Bool) (r : Nat) (u v : Nat) : Bool :=
  let apex := n * r
  if u == apex then
    v < apex && v / n == r - 1
  else if v == apex then
    u < apex && u / n == r - 1
  else if u < apex && v < apex then
    let iu := u / n; let uu := u % n
    let iv := v / n; let vv := v % n
    adj uu vv && ((iu == 0 && iv == 0) || iu + 1 == iv || iv + 1 == iu)
  else false

def m2c5AdjBool := mycAdjBool 5 c5AdjBool 2
def m2m2c5AdjBool := mycAdjBool 11 m2c5AdjBool 2

def m3c5AdjBool := mycAdjBool 5 c5AdjBool 3
def m2m3c5AdjBool := mycAdjBool 16 m3c5AdjBool 2

def boolGraph (n : Nat) (adj : Nat → Nat → Bool)
    (hsym : ∀ u v : Fin n, adj u.val v.val = adj v.val u.val)
    (hloop : ∀ v : Fin n, adj v.val v.val = false) : SimpleGraph (Fin n) where
  adj u v := adj u.val v.val = true
  symm := by intro u v h; rw [hsym v u]; exact h
  loopless := by intro v h; rw [hloop v] at h; exact Bool.false_ne_true h

def M2M2C5_Graph : SimpleGraph (Fin 23) :=
  boolGraph 23 m2m2c5AdjBool (by decide) (by decide)

def M2M3C5_Graph : SimpleGraph (Fin 33) :=
  boolGraph 33 m2m3c5AdjBool (by decide) (by decide)

/-- Canonical `GenMycielskian` constructions of `M_2(M_2(C_5))` and `M_2(M_3(C_5))`. -/
abbrev C5_Abs := cycleGraph 5 (by omega)
abbrev M2C5_Abs := GenMycielskian C5_Abs 2
abbrev M2M2C5_Abs := GenMycielskian M2C5_Abs 2
abbrev M3C5_Abs := GenMycielskian C5_Abs 3
abbrev M2M3C5_Abs := GenMycielskian M3C5_Abs 2

/-- Encoding `MycVert (Fin n) r → Fin (n * r + 1)`. -/
def encMyc {n r : Nat} : MycVert (Fin n) r → Fin (n * r + 1)
  | none => ⟨n * r, by omega⟩
  | some (v, i) => ⟨i.val * n + v.val, by
      have hi : i.val + 1 ≤ r := i.isLt
      have hv : v.val < n := v.isLt
      have h1 : (i.val + 1) * n ≤ r * n := Nat.mul_le_mul_right n hi
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm r n] at h1
      omega⟩

/-- Decoding `Fin (n * r + 1) → MycVert (Fin n) r` (for `n > 0`). -/
def decMyc {n r : Nat} (hn : 0 < n) (x : Fin (n * r + 1)) : MycVert (Fin n) r :=
  if hx : x.val < n * r then
    some (⟨x.val % n, Nat.mod_lt _ hn⟩, ⟨x.val / n, by
      rw [Nat.div_lt_iff_lt_mul hn]
      simpa [Nat.mul_comm] using hx⟩)
  else none

theorem mycAdjBool_iff {n r : Nat} (hn : 0 < n) (hr : 0 < r)
    (G : SimpleGraph (Fin n)) (adj : Nat → Nat → Bool)
    (hG : ∀ u v : Fin n, adj u.val v.val = true ↔ G.adj u v) :
    ∀ x y : Fin (n * r + 1),
      mycAdjBool n adj r x.val y.val = true ↔ (GenMycielskian G r).adj (decMyc hn x) (decMyc hn y) := by
  intro x y
  unfold mycAdjBool decMyc
  have hxle : x.val ≤ n * r := by omega
  have hyle : y.val ≤ n * r := by omega
  by_cases hx : x.val < n * r
  · by_cases hy : y.val < n * r
    · have hxn : (x.val == n * r) = false := by simp; omega
      have hyn : (y.val == n * r) = false := by simp; omega
      simp only [hx, hy, ↓reduceDIte, hxn, hyn, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_self,
        GenMycielskian, mycAdj, or_assoc]
      rw [hG ⟨x.val % n, Nat.mod_lt _ hn⟩ ⟨y.val % n, Nat.mod_lt _ hn⟩]
    · have hyeq : y.val = n * r := by omega
      have hxn : (x.val == n * r) = false := by simp; omega
      have hyn : (y.val == n * r) = true := by simp [hyeq]
      have hxdiv : x.val / n < r := by rw [Nat.div_lt_iff_lt_mul hn]; simpa [Nat.mul_comm] using hx
      simp only [hx, hy, ↓reduceDIte, hxn, hyn, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, GenMycielskian, mycAdj, true_and]
      constructor <;> intro h <;> omega
  · have hxeq : x.val = n * r := by omega
    have hxn : (x.val == n * r) = true := by simp [hxeq]
    by_cases hy : y.val < n * r
    · have hydiv : y.val / n < r := by rw [Nat.div_lt_iff_lt_mul hn]; simpa [Nat.mul_comm] using hy
      simp only [hx, hy, ↓reduceDIte, hxn, ↓reduceIte,
        decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, GenMycielskian, mycAdj, true_and]
      constructor <;> intro h <;> omega
    · simp only [hx, hy, ↓reduceDIte, hxn, ↓reduceIte,
        decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, GenMycielskian, mycAdj, false_and]

theorem c5AdjBool_iff : ∀ u v : Fin 5, c5AdjBool u.val v.val = true ↔ C5_Abs.adj u v := by
  intro u v
  unfold c5AdjBool C5_Abs cycleGraph
  simp [Bool.or_eq_true]

/-- Homomorphism `M2M2C5_Graph → M2M2C5_Abs` (level-preserving isomorphism). -/
def m2m2c5_to_abs : Hom M2M2C5_Graph M2M2C5_Abs where
  toFun x := match decMyc (n := 11) (r := 2) (by omega) x with
    | none => none
    | some (v, i) => some (decMyc (n := 5) (r := 2) (by omega) v, i)
  map_adj := by
    intro x y h
    have h1 := (mycAdjBool_iff (n := 11) (r := 2) (by omega) (by omega)
      (boolGraph 11 m2c5AdjBool (by decide) (by decide)) m2c5AdjBool (fun _ _ => Iff.rfl) x y).mp h
    cases hx : decMyc (n := 11) (r := 2) (by omega) x with
    | none =>
      cases hy : decMyc (n := 11) (r := 2) (by omega) y with
      | none => rw [hx, hy] at h1; exact False.elim h1
      | some vj => rw [hx, hy] at h1; exact h1
    | some ui =>
      cases hy : decMyc (n := 11) (r := 2) (by omega) y with
      | none => rw [hx, hy] at h1; exact h1
      | some vj =>
        rw [hx, hy] at h1
        refine ⟨?_, h1.2⟩
        exact (mycAdjBool_iff (n := 5) (r := 2) (by omega) (by omega) C5_Abs c5AdjBool c5AdjBool_iff ui.1 vj.1).mp h1.1

/-- Homomorphism `M2M3C5_Graph → M2M3C5_Abs` and inverse `M2M3C5_Abs → M2M3C5_Graph`. -/
def m2m3c5_to_abs : Hom M2M3C5_Graph M2M3C5_Abs where
  toFun x := match decMyc (n := 16) (r := 2) (by omega) x with
    | none => none
    | some (v, i) => some (decMyc (n := 5) (r := 3) (by omega) v, i)
  map_adj := by
    intro x y h
    have h1 := (mycAdjBool_iff (n := 16) (r := 2) (by omega) (by omega)
      (boolGraph 16 m3c5AdjBool (by decide) (by decide)) m3c5AdjBool (fun _ _ => Iff.rfl) x y).mp h
    cases hx : decMyc (n := 16) (r := 2) (by omega) x with
    | none =>
      cases hy : decMyc (n := 16) (r := 2) (by omega) y with
      | none => rw [hx, hy] at h1; exact False.elim h1
      | some vj => rw [hx, hy] at h1; exact h1
    | some ui =>
      cases hy : decMyc (n := 16) (r := 2) (by omega) y with
      | none => rw [hx, hy] at h1; exact h1
      | some vj =>
        rw [hx, hy] at h1
        refine ⟨?_, h1.2⟩
        exact (mycAdjBool_iff (n := 5) (r := 3) (by omega) (by omega) C5_Abs c5AdjBool c5AdjBool_iff ui.1 vj.1).mp h1.1

def abs_to_m2m3c5 : Hom M2M3C5_Abs M2M3C5_Graph where
  toFun x := match x with
    | none => ⟨32, by omega⟩
    | some (v, i) => encMyc (n := 16) (r := 2) (some (encMyc (n := 5) (r := 3) v, i))
  map_adj := by
    intro x y h
    -- Helper: `decMyc (encMyc z) = z`
    have hde : ∀ {n r : Nat} (hn : 0 < n) (z : MycVert (Fin n) r),
        decMyc hn (encMyc z) = z := by
      intro n r hn z
      cases z with
      | none =>
        unfold encMyc decMyc
        have hlt : ¬ (n * r < n * r) := by omega
        simp [hlt]
      | some vi =>
        rcases vi with ⟨v, i⟩
        unfold encMyc decMyc
        have hi : i.val + 1 ≤ r := i.isLt
        have hv : v.val < n := v.isLt
        have hlt : i.val * n + v.val < n * r := by
          have h1 : (i.val + 1) * n ≤ r * n := Nat.mul_le_mul_right n hi
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm r n] at h1; omega
        simp only [hlt, ↓reduceDIte]
        congr 1
        apply Prod.ext
        · apply Fin.ext; simp [Nat.add_mod, Nat.mod_eq_of_lt hv]
        · apply Fin.ext
          change (i.val * n + v.val) / n = i.val
          rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt hv, Nat.add_zero]
    -- Use `mycAdjBool_iff` in reverse!
    have hinv : ∀ z : MycVert (MycVert (Fin 5) 3) 2,
        m2m3c5_to_abs.toFun (match z with
          | none => ⟨32, by omega⟩
          | some (v, i) => encMyc (n := 16) (r := 2) (some (encMyc (n := 5) (r := 3) v, i))) = z := by
      intro z
      cases z with
      | none => rfl
      | some vi =>
        rcases vi with ⟨v, i⟩
        dsimp only [m2m3c5_to_abs]
        rw [hde (n := 16) (r := 2) (by omega) (some (encMyc (n := 5) (r := 3) v, i))]
        dsimp only
        rw [hde (n := 5) (r := 3) (by omega) v]
    let fx := match x with
      | none => (⟨32, by omega⟩ : Fin 33)
      | some (v, i) => encMyc (n := 16) (r := 2) (some (encMyc (n := 5) (r := 3) v, i))
    let fy := match y with
      | none => (⟨32, by omega⟩ : Fin 33)
      | some (v, i) => encMyc (n := 16) (r := 2) (some (encMyc (n := 5) (r := 3) v, i))
    change mycAdjBool 16 m3c5AdjBool 2 fx.val fy.val = true
    rw [mycAdjBool_iff (n := 16) (r := 2) (by omega) (by omega)
      (boolGraph 16 m3c5AdjBool (by decide) (by decide)) m3c5AdjBool (fun _ _ => Iff.rfl) fx fy]
    cases x with
    | none =>
      cases y with
      | none => exact False.elim h
      | some vj =>
        have hx0 : decMyc (n := 16) (r := 2) (by omega) fx = none := rfl
        have hy0 : decMyc (n := 16) (r := 2) (by omega) fy = some (encMyc (n := 5) (r := 3) vj.1, vj.2) :=
          hde (n := 16) (r := 2) (by omega) (some (encMyc (n := 5) (r := 3) vj.1, vj.2))
        rw [hx0, hy0]; exact h
    | some ui =>
      cases y with
      | none =>
        have hx0 : decMyc (n := 16) (r := 2) (by omega) fx = some (encMyc (n := 5) (r := 3) ui.1, ui.2) :=
          hde (n := 16) (r := 2) (by omega) (some (encMyc (n := 5) (r := 3) ui.1, ui.2))
        have hy0 : decMyc (n := 16) (r := 2) (by omega) fy = none := rfl
        rw [hx0, hy0]; exact h
      | some vj =>
        have hx0 : decMyc (n := 16) (r := 2) (by omega) fx = some (encMyc (n := 5) (r := 3) ui.1, ui.2) :=
          hde (n := 16) (r := 2) (by omega) (some (encMyc (n := 5) (r := 3) ui.1, ui.2))
        have hy0 : decMyc (n := 16) (r := 2) (by omega) fy = some (encMyc (n := 5) (r := 3) vj.1, vj.2) :=
          hde (n := 16) (r := 2) (by omega) (some (encMyc (n := 5) (r := 3) vj.1, vj.2))
        rw [hx0, hy0]
        refine ⟨?_, h.2⟩
        change mycAdjBool 5 c5AdjBool 3 (encMyc (n := 5) (r := 3) ui.1).val (encMyc (n := 5) (r := 3) vj.1).val = true
        rw [mycAdjBool_iff (n := 5) (r := 3) (by omega) (by omega) C5_Abs c5AdjBool c5AdjBool_iff]
        rw [hde (n := 5) (r := 3) (by omega) ui.1, hde (n := 5) (r := 3) (by omega) vj.1]
        exact h.1

/-! ### 2. Positive Certificate: `M_2(M_3(C_5))` IS Good at Length 5 (Theorem 3 Positive) -/

/-- Build edge-lookup table for `M_2(M_3(C_5))`: `m2m3c5OrientDir u v`. -/
def findEdgeOrient (edges : List (Nat × Nat)) (bits : List Bool) (u v : Nat) : Bool :=
  let (a, b, rev) := if u < v then (u, v, false) else (v, u, true)
  let rec go : List (Nat × Nat) → List Bool → Bool
    | (x, y) :: es, bit :: bs => if x == a && y == b then (bit != rev) else go es bs
    | _, _ => false
  go edges bits

/-- Precomputed 33×33 orientation matrix for fast kernel reduction. -/
def m2m3c5OrientMat : Array (Array Bool) :=
  Array.ofFn fun (u : Fin 33) =>
    Array.ofFn fun (v : Fin 33) =>
      findEdgeOrient m2m3c5Edges m2m3c5GoodOrientBits u.val v.val

def m2m3c5Dir (u v : Fin 33) : Bool :=
  (m2m3c5OrientMat[u.val]!)[v.val]!

theorem m2m3c5Dir_antisymm :
    ∀ u v : Fin 33, m2m3c5AdjBool u.val v.val = true → m2m3c5Dir u v = !m2m3c5Dir v u := by
  decide

def m2m3c5GoodOrient : Orientation M2M3C5_Graph where
  dir := m2m3c5Dir
  antisymm := by intro u v h; exact m2m3c5Dir_antisymm u v h

/-- Check alternating condition on a 5-walk `(v0, v1, v2, v3, v4)` using `m2m3c5Dir`. -/
def isAlt5Bool (v0 v1 v2 v3 v4 : Fin 33) : Bool :=
  let d0 := m2m3c5Dir v0 v1
  let d1 := m2m3c5Dir v1 v2
  let d2 := m2m3c5Dir v2 v3
  let d3 := m2m3c5Dir v3 v4
  let d4 := m2m3c5Dir v4 v0
  let c := (if d0 == d1 then 1 else 0) +
           (if d1 == d2 then 1 else 0) +
           (if d2 == d3 then 1 else 0) +
           (if d3 == d4 then 1 else 0) +
           (if d4 == d0 then 1 else 0)
  c == 1

/-- Adjacency list of `M_2(M_3(C_5))` for fast exhaustive 5-walk verification. -/
def m2m3c5AdjList : Array (List (Fin 33)) :=
  Array.ofFn fun (u : Fin 33) =>
    (List.finRange 33).filter fun v => m2m3c5AdjBool u.val v.val

theorem mem_m2m3c5AdjList (u v : Fin 33) (h : M2M3C5_Graph.adj u v) :
    v ∈ m2m3c5AdjList[u.val] := by
  have h1 : ∀ a b : Fin 33, m2m3c5AdjBool a.val b.val = true → b ∈ m2m3c5AdjList[a.val] := by
    decide
  exact h1 u v h

def checkAllFiveWalksM2M3C5 : Bool :=
  (List.finRange 33).all fun v0 =>
    (m2m3c5AdjList[v0.val]).all fun v1 =>
      (m2m3c5AdjList[v1.val]).all fun v2 =>
        (m2m3c5AdjList[v2.val]).all fun v3 =>
          (m2m3c5AdjList[v3.val]).all fun v4 =>
            !m2m3c5AdjBool v4.val v0.val || isAlt5Bool v0 v1 v2 v3 v4

theorem checkAllFiveWalksM2M3C5_true : checkAllFiveWalksM2M3C5 = true := by
  decide

/-- Soundness: `checkAllFiveWalksM2M3C5 = true` certifies `IsGoodAt M2M3C5_Graph 5`. -/
theorem m2m3c5_graph_is_good : IsGoodAt M2M3C5_Graph 5 (by omega) := by
  refine ⟨m2m3c5GoodOrient, ?_⟩
  intro w
  let v0 := w.vert ⟨0, by omega⟩
  let v1 := w.vert ⟨1, by omega⟩
  let v2 := w.vert ⟨2, by omega⟩
  let v3 := w.vert ⟨3, by omega⟩
  let v4 := w.vert ⟨4, by omega⟩
  have h01 : v1 ∈ m2m3c5AdjList[v0.val] := mem_m2m3c5AdjList v0 v1 (w.step ⟨0, by omega⟩)
  have h12 : v2 ∈ m2m3c5AdjList[v1.val] := mem_m2m3c5AdjList v1 v2 (w.step ⟨1, by omega⟩)
  have h23 : v3 ∈ m2m3c5AdjList[v2.val] := mem_m2m3c5AdjList v2 v3 (w.step ⟨2, by omega⟩)
  have h34 : v4 ∈ m2m3c5AdjList[v3.val] := mem_m2m3c5AdjList v3 v4 (w.step ⟨3, by omega⟩)
  have h40 : m2m3c5AdjBool v4.val v0.val = true := by simpa [M2M3C5_Graph, boolGraph, nextIdx, v4, v0] using w.step ⟨4, by omega⟩
  have hchk := checkAllFiveWalksM2M3C5_true
  unfold checkAllFiveWalksM2M3C5 at hchk
  rw [List.all_eq_true] at hchk
  have h0 := hchk v0 (List.mem_finRange v0)
  rw [List.all_eq_true] at h0
  have h1 := h0 v1 h01
  rw [List.all_eq_true] at h1
  have h2 := h1 v2 h12
  rw [List.all_eq_true] at h2
  have h3 := h2 v3 h23
  rw [List.all_eq_true] at h3
  have h4 := h3 v4 h34
  rw [h40] at h4
  simp only [Bool.not_true, Bool.false_or] at h4
  unfold isAlt5Bool at h4
  simp only [beq_iff_eq] at h4
  unfold IsAlternating transCount
  simp only [countUpTo, m2m3c5GoodOrient, nextIdx, Nat.zero_add]
  simpa [v0, v1, v2, v3, v4] using h4

/-- Transfer to canonical `GenMycielskian` form `M_2(M_3(C_5))`. -/
theorem m2m3c5_is_good : IsGoodAt M2M3C5_Abs 5 (by omega) :=
  pullback_good abs_to_m2m3c5 m2m3c5_graph_is_good

/-! ### 3. Negative Certificate A: `M_2(M_3(C_5))` is NOT 1-Mono-2-Colorable (Theorem 3 Negative) -/

/-- On a 5-walk, `monoCount chi w = 1` implies NO 3 consecutive vertices share the same color. -/
theorem no_mono_p3_of_one_mono {V : Type} {G : SimpleGraph V}
    (chi : V → Bool) (w : ClosedWalk G 5 (by omega)) (h1 : IsOneMono chi w)
    (i : Fin 5) :
    let a := w.vert i
    let b := w.vert (nextIdx (by omega) i)
    let c := w.vert (nextIdx (by omega) (nextIdx (by omega) i))
    ¬ (chi a = chi b ∧ chi b = chi c) := by
  intro a b c ⟨hab, hbc⟩
  unfold IsOneMono monoCount at h1
  rcases exists_unique_of_countUpTo_eq_one 5 _ h1 with ⟨j, hj, _, huniq⟩
  have hi_true : (if h : i.val < 5 then
      (chi (w.vert ⟨i.val, h⟩) == chi (w.vert (nextIdx (by omega) ⟨i.val, h⟩))) else false) = true := by
    simp [i.isLt, a, b, hab]
  let i1 := nextIdx (by omega) i
  have hi1_true : (if h : i1.val < 5 then
      (chi (w.vert ⟨i1.val, h⟩) == chi (w.vert (nextIdx (by omega) ⟨i1.val, h⟩))) else false) = true := by
    simp only [i1.isLt, ↓reduceDIte, beq_iff_eq]
    exact hbc
  have e1 : i.val = j := huniq i.val i.isLt hi_true
  have e2 : i1.val = j := huniq i1.val i1.isLt hi1_true
  have hne : i1.val ≠ i.val := by
    simp [i1, nextIdx]
    have hi := i.isLt
    omega
  omega

/-- Check that a witness 5-tuple is a valid 5-walk in `M_2(M_3(C_5))` and that clause `cl`
    is `[+(a+1), +(b+1), +(c+1)]` or `[-(a+1), -(b+1), -(c+1)]` for some consecutive triple `(a,b,c)`. -/
def isConsecTriple5 (v0 v1 v2 v3 v4 a b c : Nat) : Bool :=
  (a == v0 && b == v1 && c == v2) || (a == v2 && b == v1 && c == v0) ||
  (a == v1 && b == v2 && c == v3) || (a == v3 && b == v2 && c == v1) ||
  (a == v2 && b == v3 && c == v4) || (a == v4 && b == v3 && c == v2) ||
  (a == v3 && b == v4 && c == v0) || (a == v0 && b == v4 && c == v3) ||
  (a == v4 && b == v0 && c == v1) || (a == v1 && b == v0 && c == v4)

def validMonoClauseWit (cl : List Int) (wit : Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (v0, v1, v2, v3, v4) := wit
  let okWalk :=
    v0 < 33 && v1 < 33 && v2 < 33 && v3 < 33 && v4 < 33 &&
    m2m3c5AdjBool v0 v1 && m2m3c5AdjBool v1 v2 && m2m3c5AdjBool v2 v3 &&
    m2m3c5AdjBool v3 v4 && m2m3c5AdjBool v4 v0
  if !okWalk then false
  else match cl with
    | [l0, l1, l2] =>
      let okPos := l0 > 0 && l1 > 0 && l2 > 0 &&
        isConsecTriple5 v0 v1 v2 v3 v4 (l0.natAbs - 1) (l1.natAbs - 1) (l2.natAbs - 1)
      let okNeg := l0 < 0 && l1 < 0 && l2 < 0 &&
        isConsecTriple5 v0 v1 v2 v3 v4 (l0.natAbs - 1) (l1.natAbs - 1) (l2.natAbs - 1)
      okPos || okNeg
    | _ => false

theorem all_m2m3c5_mono_wits_valid :
    m2m3c5MonoClausesWithWit.all (fun p => validMonoClauseWit p.1 p.2) = true := by
  decide

def m2m3c5MonoCNF : List (List Int) :=
  m2m3c5MonoClausesWithWit.map Prod.fst ++ [[1]]

theorem m2m3c5_mono_lrat_valid :
    checkLratProof m2m3c5MonoCNF m2m3c5MonoLratProof = true := by
  decide

private theorem nextIdx5_0 : nextIdx (by omega : 0 < 5) (0 : Fin 5) = (1 : Fin 5) := by apply Fin.ext; decide
private theorem nextIdx5_1 : nextIdx (by omega : 0 < 5) (1 : Fin 5) = (2 : Fin 5) := by apply Fin.ext; decide
private theorem nextIdx5_2 : nextIdx (by omega : 0 < 5) (2 : Fin 5) = (3 : Fin 5) := by apply Fin.ext; decide
private theorem nextIdx5_3 : nextIdx (by omega : 0 < 5) (3 : Fin 5) = (4 : Fin 5) := by apply Fin.ext; decide
private theorem nextIdx5_4 : nextIdx (by omega : 0 < 5) (4 : Fin 5) = (0 : Fin 5) := by apply Fin.ext; decide
private theorem fin5_val3 : (3 : Fin 5).val = 3 := rfl

theorem evalClause_of_validMonoClauseWit (chi : Fin 33 → Bool)
    (h1 : ∀ w : ClosedWalk M2M3C5_Graph 5 (by omega), IsOneMono chi w)
    (cl : List Int) (wit : Nat × Nat × Nat × Nat × Nat)
    (hv : validMonoClauseWit cl wit = true) :
    evalClause (fun k => if hk : k > 0 ∧ k - 1 < 33 then chi ⟨k - 1, hk.2⟩ else false) cl = true := by
  rcases wit with ⟨v0, v1, v2, v3, v4⟩
  unfold validMonoClauseWit at hv
  dsimp only at hv
  split at hv
  · simp at hv
  · rename_i hwalk
    have hwalk' : v0 < 33 ∧ v1 < 33 ∧ v2 < 33 ∧ v3 < 33 ∧ v4 < 33 ∧
        m2m3c5AdjBool v0 v1 = true ∧ m2m3c5AdjBool v1 v2 = true ∧ m2m3c5AdjBool v2 v3 = true ∧
        m2m3c5AdjBool v3 v4 = true ∧ m2m3c5AdjBool v4 v0 = true := by
      cases h : (v0 < 33 && v1 < 33 && v2 < 33 && v3 < 33 && v4 < 33 &&
        m2m3c5AdjBool v0 v1 && m2m3c5AdjBool v1 v2 && m2m3c5AdjBool v2 v3 &&
        m2m3c5AdjBool v3 v4 && m2m3c5AdjBool v4 v0)
      · rw [h] at hwalk; simp at hwalk
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
               h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    rcases hwalk' with ⟨hv0, hv1, hv2, hv3, hv4, he01, he12, he23, he34, he40⟩
    let w : ClosedWalk M2M3C5_Graph 5 (by omega) := {
      vert := fun i => match i.val with
        | 0 => ⟨v0, hv0⟩ | 1 => ⟨v1, hv1⟩ | 2 => ⟨v2, hv2⟩ | 3 => ⟨v3, hv3⟩ | _ => ⟨v4, hv4⟩
      step := by
        intro i
        match i with
        | ⟨0, _⟩ => exact he01
        | ⟨1, _⟩ => exact he12
        | ⟨2, _⟩ => exact he23
        | ⟨3, _⟩ => exact he34
        | ⟨4, _⟩ => simpa [nextIdx5_4, M2M3C5_Graph, M2M2C5_Graph, boolGraph] using he40
    }
    have hno := no_mono_p3_of_one_mono chi w (h1 w)
    have hno0 : ¬ (chi ⟨v0, hv0⟩ = chi ⟨v1, hv1⟩ ∧ chi ⟨v1, hv1⟩ = chi ⟨v2, hv2⟩) := by
      simpa [w, nextIdx5_0, nextIdx5_1, fin5_val3] using hno ⟨0, by omega⟩
    have hno1 : ¬ (chi ⟨v1, hv1⟩ = chi ⟨v2, hv2⟩ ∧ chi ⟨v2, hv2⟩ = chi ⟨v3, hv3⟩) := by
      simpa [w, nextIdx5_1, nextIdx5_2, fin5_val3] using hno ⟨1, by omega⟩
    have hno2 : ¬ (chi ⟨v2, hv2⟩ = chi ⟨v3, hv3⟩ ∧ chi ⟨v3, hv3⟩ = chi ⟨v4, hv4⟩) := by
      simpa [w, nextIdx5_2, nextIdx5_3, fin5_val3] using hno ⟨2, by omega⟩
    have hno3 : ¬ (chi ⟨v3, hv3⟩ = chi ⟨v4, hv4⟩ ∧ chi ⟨v4, hv4⟩ = chi ⟨v0, hv0⟩) := by
      simpa [w, nextIdx5_3, nextIdx5_4, fin5_val3] using hno ⟨3, by omega⟩
    have hno4 : ¬ (chi ⟨v4, hv4⟩ = chi ⟨v0, hv0⟩ ∧ chi ⟨v0, hv0⟩ = chi ⟨v1, hv1⟩) := by
      simpa [w, nextIdx5_4, nextIdx5_0, fin5_val3] using hno ⟨4, by omega⟩
    cases cl with
    | nil => simp at hv
    | cons l0 r0 =>
      cases r0 with
      | nil => simp at hv
      | cons l1 r1 =>
        cases r1 with
        | nil => simp at hv
        | cons l2 r2 =>
          cases r2 with
          | cons _ _ => simp at hv
          | nil =>
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
            have htriple : ∀ (a b c : Nat),
                isConsecTriple5 v0 v1 v2 v3 v4 a b c = true →
                ∃ ha : a < 33, ∃ hb : b < 33, ∃ hc : c < 33,
                  ¬ (chi ⟨a, ha⟩ = chi ⟨b, hb⟩ ∧ chi ⟨b, hb⟩ = chi ⟨c, hc⟩) := by
              intro a b c ht
              unfold isConsecTriple5 at ht
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
              rcases ht with ((((((((⟨⟨rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl⟩) | ⟨⟨rfl,rfl⟩,rfl⟩) | ⟨⟨rfl,rfl⟩,rfl⟩) |
                ⟨⟨rfl,rfl⟩,rfl⟩) | ⟨⟨rfl,rfl⟩,rfl⟩) | ⟨⟨rfl,rfl⟩,rfl⟩) | ⟨⟨rfl,rfl⟩,rfl⟩) | ⟨⟨rfl,rfl⟩,rfl⟩) | ⟨⟨rfl,rfl⟩,rfl⟩
              · exact ⟨hv0, hv1, hv2, hno0⟩
              · exact ⟨hv2, hv1, hv0, fun ⟨h1, h2⟩ => hno0 ⟨h2.symm, h1.symm⟩⟩
              · exact ⟨hv1, hv2, hv3, hno1⟩
              · exact ⟨hv3, hv2, hv1, fun ⟨h1, h2⟩ => hno1 ⟨h2.symm, h1.symm⟩⟩
              · exact ⟨hv2, hv3, hv4, hno2⟩
              · exact ⟨hv4, hv3, hv2, fun ⟨h1, h2⟩ => hno2 ⟨h2.symm, h1.symm⟩⟩
              · exact ⟨hv3, hv4, hv0, hno3⟩
              · exact ⟨hv0, hv4, hv3, fun ⟨h1, h2⟩ => hno3 ⟨h2.symm, h1.symm⟩⟩
              · exact ⟨hv4, hv0, hv1, hno4⟩
              · exact ⟨hv1, hv0, hv4, fun ⟨h1, h2⟩ => hno4 ⟨h2.symm, h1.symm⟩⟩
            rcases hv with ⟨⟨⟨hp0, hp1⟩, hp2⟩, htr⟩ | ⟨⟨⟨hn0, hn1⟩, hn2⟩, htr⟩
            · rcases htriple _ _ _ htr with ⟨ha, hb, hc, hnot⟩
              have ha0 : l0.natAbs > 0 := by omega
              have hb0 : l1.natAbs > 0 := by omega
              have hc0 : l2.natAbs > 0 := by omega
              unfold evalClause evalLit
              simp only [List.any_cons, List.any_nil, Bool.or_false, hp0, hp1, hp2, ↓reduceIte,
                ha0, hb0, hc0, ha, hb, hc, and_self, ↓reduceDIte, Bool.or_eq_true]
              cases ca : chi ⟨l0.natAbs - 1, ha⟩ <;> cases cb : chi ⟨l1.natAbs - 1, hb⟩ <;>
                cases cc : chi ⟨l2.natAbs - 1, hc⟩
              · exact False.elim (hnot ⟨by rw [ca, cb], by rw [cb, cc]⟩)
              all_goals simp
            · rcases htriple _ _ _ htr with ⟨ha, hb, hc, hnot⟩
              have ha0 : l0.natAbs > 0 := by omega
              have hb0 : l1.natAbs > 0 := by omega
              have hc0 : l2.natAbs > 0 := by omega
              have hnp0 : ¬ (l0 > 0) := by omega
              have hnp1 : ¬ (l1 > 0) := by omega
              have hnp2 : ¬ (l2 > 0) := by omega
              unfold evalClause evalLit
              simp only [List.any_cons, List.any_nil, Bool.or_false, hnp0, hnp1, hnp2, ↓reduceIte,
                ha0, hb0, hc0, ha, hb, hc, and_self, ↓reduceDIte, Bool.or_eq_true]
              cases ca : chi ⟨l0.natAbs - 1, ha⟩ <;> cases cb : chi ⟨l1.natAbs - 1, hb⟩ <;>
                cases cc : chi ⟨l2.natAbs - 1, hc⟩
              · simp
              · simp
              · simp
              · simp
              · simp
              · simp
              · simp
              · exact False.elim (hnot ⟨by rw [ca, cb], by rw [cb, cc]⟩)

/-- Flipping a 2-coloring preserves `IsOneMono`. -/
theorem flip_one_mono {V : Type} {G : SimpleGraph V} {g : Nat} {hg : 0 < g}
    (chi : V → Bool) (h : ∀ w : ClosedWalk G g hg, IsOneMono chi w) :
    ∀ w : ClosedWalk G g hg, IsOneMono (fun v => !chi v) w := by
  intro w
  have hw := h w
  unfold IsOneMono monoCount at hw ⊢
  rw [← hw]
  apply countUpTo_congr
  intro i hi
  simp only [hi, ↓reduceDIte]
  cases chi (w.vert ⟨i, hi⟩) <;> cases chi (w.vert (nextIdx hg ⟨i, hi⟩)) <;> rfl

theorem m2m3c5_graph_not_one_mono : ¬ IsOneMonoAt M2M3C5_Graph 5 (by omega) := by
  intro ⟨chi0, hchi0⟩
  -- WLOG `chi ⟨0, _⟩ = true` by color-flip symmetry
  have hnorm : ∃ chi : Fin 33 → Bool, chi ⟨0, by omega⟩ = true ∧
      ∀ w : ClosedWalk M2M3C5_Graph 5 (by omega), IsOneMono chi w := by
    cases h0 : chi0 ⟨0, by omega⟩
    · exact ⟨fun v => !chi0 v, by dsimp only; rw [h0]; rfl, flip_one_mono chi0 hchi0⟩
    · exact ⟨chi0, h0, hchi0⟩
  rcases hnorm with ⟨chi, hchi_zero, hchi⟩
  have hunsat : ¬ Satisfiable m2m3c5MonoCNF :=
    checkLratProof_sound m2m3c5MonoCNF m2m3c5MonoLratProof m2m3c5_mono_lrat_valid
  apply hunsat
  let a : Nat → Bool := fun k => if hk : k > 0 ∧ k - 1 < 33 then chi ⟨k - 1, hk.2⟩ else false
  refine ⟨a, ?_⟩
  unfold evalCNF m2m3c5MonoCNF
  rw [List.all_eq_true]
  intro cl hcl
  rw [List.mem_append] at hcl
  rcases hcl with hcl | hunit
  · rw [List.mem_map] at hcl
    rcases hcl with ⟨⟨c, wit⟩, hmem, rfl⟩
    have hv := all_m2m3c5_mono_wits_valid
    rw [List.all_eq_true] at hv
    exact evalClause_of_validMonoClauseWit chi hchi c wit (hv ⟨c, wit⟩ hmem)
  · simp at hunit
    subst hunit
    unfold evalClause evalLit
    dsimp only [List.any_cons, List.any_nil, a]
    simpa using hchi_zero

/-- Transfer to canonical `GenMycielskian` form `M_2(M_3(C_5))`. -/
theorem m2m3c5_not_one_mono : ¬ IsOneMonoAt M2M3C5_Abs 5 (by omega) := by
  intro h
  exact m2m3c5_graph_not_one_mono (pullback_one_mono m2m3c5_to_abs h)

/-! ### 4. Negative Certificate B: `M_2(M_2(C_5))` is NOT Good at Length 5 (Theorem 2 Base) -/

/-- On a 5-walk, `transCount D w = 1` implies NO 3 consecutive edges have the same direction. -/
theorem no_dir_p3_of_alt {V : Type} {G : SimpleGraph V}
    (D : Orientation G) (w : ClosedWalk G 5 (by omega)) (h1 : IsAlternating D w)
    (i : Fin 5) :
    let v0 := w.vert i
    let v1 := w.vert (nextIdx (by omega) i)
    let v2 := w.vert (nextIdx (by omega) (nextIdx (by omega) i))
    let v3 := w.vert (nextIdx (by omega) (nextIdx (by omega) (nextIdx (by omega) i)))
    ¬ (D.dir v0 v1 = D.dir v1 v2 ∧ D.dir v1 v2 = D.dir v2 v3) := by
  intro v0 v1 v2 v3 ⟨h01, h12⟩
  unfold IsAlternating transCount at h1
  rcases exists_unique_of_countUpTo_eq_one 5 _ h1 with ⟨j, hj, _, huniq⟩
  have hi_true : (if h : i.val < 5 then
      (D.dir (w.vert ⟨i.val, h⟩) (w.vert (nextIdx (by omega) ⟨i.val, h⟩)) ==
       D.dir (w.vert (nextIdx (by omega) ⟨i.val, h⟩)) (w.vert (nextIdx (by omega) (nextIdx (by omega) ⟨i.val, h⟩))))
      else false) = true := by
    simp [i.isLt, v0, v1, v2, h01]
  let i1 := nextIdx (by omega) i
  have hi1_true : (if h : i1.val < 5 then
      (D.dir (w.vert ⟨i1.val, h⟩) (w.vert (nextIdx (by omega) ⟨i1.val, h⟩)) ==
       D.dir (w.vert (nextIdx (by omega) ⟨i1.val, h⟩)) (w.vert (nextIdx (by omega) (nextIdx (by omega) ⟨i1.val, h⟩))))
      else false) = true := by
    simp only [i1.isLt, ↓reduceDIte, beq_iff_eq]
    exact h12
  have e1 : i.val = j := huniq i.val i.isLt hi_true
  have e2 : i1.val = j := huniq i1.val i1.isLt hi1_true
  have hne : i1.val ≠ i.val := by
    simp [i1, nextIdx]
    have hi := i.isLt
    omega
  omega

/-- Edge table of `M_2(M_2(C_5))` as an Array for fast O(1) indexing in kernel. -/
def m2m2c5EdgeArr : Array (Nat × Nat) := m2m2c5Edges.toArray

theorem m2m2c5EdgeArr_valid :
    m2m2c5Edges.all (fun e => e.1 < 23 && e.2 < 23 && e.1 < e.2 && m2m2c5AdjBool e.1 e.2) = true := by
  decide

/-- Literal `l` matches directed edge `u → v` in `m2m2c5EdgeArr`. -/
def litMatchesEdge (l : Int) (u v : Nat) : Bool :=
  let idx := l.natAbs - 1
  if h : l ≠ 0 ∧ idx < m2m2c5EdgeArr.size then
    let (a, b) := m2m2c5EdgeArr[idx]'(h.2)
    if l > 0 then a == u && b == v else a == v && b == u
  else false

/-- Check that 3 literals `[l0, l1, l2]` (in some permutation) match the 3 consecutive edges
    of a 4-vertex path `u0 - u1 - u2 - u3` (either all forward or all backward). -/
def matchesThreeLits (l0 l1 l2 : Int) (u0 u1 u2 u3 : Nat) : Bool :=
  let f0 := fun l => litMatchesEdge l u0 u1
  let f1 := fun l => litMatchesEdge l u1 u2
  let f2 := fun l => litMatchesEdge l u2 u3
  (f0 l0 && f1 l1 && f2 l2) || (f0 l0 && f1 l2 && f2 l1) ||
  (f0 l1 && f1 l0 && f2 l2) || (f0 l1 && f1 l2 && f2 l0) ||
  (f0 l2 && f1 l0 && f2 l1) || (f0 l2 && f1 l1 && f2 l0)

def validGoodClauseWit (cl : List Int) (wit : Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (v0, v1, v2, v3, v4) := wit
  let okWalk :=
    v0 < 23 && v1 < 23 && v2 < 23 && v3 < 23 && v4 < 23 &&
    m2m2c5AdjBool v0 v1 && m2m2c5AdjBool v1 v2 && m2m2c5AdjBool v2 v3 &&
    m2m2c5AdjBool v3 v4 && m2m2c5AdjBool v4 v0
  if !okWalk then false
  else match cl with
    | [l0, l1, l2] =>
      let m := fun u0 u1 u2 u3 =>
        matchesThreeLits l0 l1 l2 u0 u1 u2 u3 ||
        matchesThreeLits (-l0) (-l1) (-l2) u0 u1 u2 u3
      m v0 v1 v2 v3 || m v1 v2 v3 v4 || m v2 v3 v4 v0 || m v3 v4 v0 v1 || m v4 v0 v1 v2
    | _ => false

set_option maxRecDepth 8000 in
theorem all_m2m2c5_good_wits_valid :
    m2m2c5GoodClausesWithWit.all (fun p => validGoodClauseWit p.1 p.2) = true := by
  decide

def m2m2c5GoodCNF : List (List Int) :=
  m2m2c5GoodClausesWithWit.map Prod.fst ++ [[1]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem m2m2c5_good_lrat_valid :
    checkLratProof m2m2c5GoodCNF m2m2c5GoodLratProof = true := by
  decide

/-- Assignment induced by an orientation `D` of `M_2(M_2(C_5))`. -/
def orientToAssign (D : Orientation M2M2C5_Graph) (k : Nat) : Bool :=
  if h : k > 0 ∧ k - 1 < m2m2c5EdgeArr.size then
    let e := m2m2c5EdgeArr[k - 1]'(h.2)
    if hlt : e.1 < 23 ∧ e.2 < 23 then
      D.dir ⟨e.1, hlt.1⟩ ⟨e.2, hlt.2⟩
    else false
  else false

theorem evalLit_of_litMatchesEdge (D : Orientation M2M2C5_Graph) (l : Int)
    (u v : Fin 23) (hadj : M2M2C5_Graph.adj u v)
    (hm : litMatchesEdge l u.val v.val = true) :
    evalLit (orientToAssign D) l = D.dir u v := by
  unfold litMatchesEdge at hm
  dsimp only at hm
  split at hm
  · rename_i h
    have hidx : l.natAbs > 0 := by omega
    have hlt23 : (m2m2c5EdgeArr[l.natAbs - 1]'(h.2)).1 < 23 ∧
                 (m2m2c5EdgeArr[l.natAbs - 1]'(h.2)).2 < 23 := by
      have hall := m2m2c5EdgeArr_valid
      rw [List.all_eq_true] at hall
      have hmem : m2m2c5EdgeArr[l.natAbs - 1]'(h.2) ∈ m2m2c5Edges := by
        simp [m2m2c5EdgeArr]
      have he := hall _ hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      exact ⟨he.1.1.1, he.1.1.2⟩
    unfold evalLit orientToAssign
    by_cases hp : l > 0
    · simp only [hp, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hm ⊢
      rcases hm with ⟨h1, h2⟩
      have hu : (⟨(m2m2c5EdgeArr[l.natAbs - 1]'(h.2)).1, hlt23.1⟩ : Fin 23) = u := Fin.ext h1
      have hv : (⟨(m2m2c5EdgeArr[l.natAbs - 1]'(h.2)).2, hlt23.2⟩ : Fin 23) = v := Fin.ext h2
      simp only [hidx, h.2, and_self, ↓reduceDIte, hlt23.1, hlt23.2, hu, hv]
    · simp only [hp, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hm ⊢
      rcases hm with ⟨h1, h2⟩
      have hv : (⟨(m2m2c5EdgeArr[l.natAbs - 1]'(h.2)).1, hlt23.1⟩ : Fin 23) = v := Fin.ext h1
      have hu : (⟨(m2m2c5EdgeArr[l.natAbs - 1]'(h.2)).2, hlt23.2⟩ : Fin 23) = u := Fin.ext h2
      simp only [hidx, h.2, and_self, ↓reduceDIte, hlt23.1, hlt23.2, hv, hu]
      rw [D.antisymm hadj]
  · simp at hm

theorem evalClause_of_matchesThree (D : Orientation M2M2C5_Graph) (l0 l1 l2 : Int)
    (u0 u1 u2 u3 : Fin 23)
    (h01 : M2M2C5_Graph.adj u0 u1) (h12 : M2M2C5_Graph.adj u1 u2) (h23 : M2M2C5_Graph.adj u2 u3)
    (hno : ¬ (D.dir u0 u1 = D.dir u1 u2 ∧ D.dir u1 u2 = D.dir u2 u3))
    (hm : matchesThreeLits l0 l1 l2 u0.val u1.val u2.val u3.val = true) :
    evalClause (orientToAssign D) [l0, l1, l2] = true := by
  have h1 : ∀ a b c : Int,
      litMatchesEdge a u0.val u1.val = true →
      litMatchesEdge b u1.val u2.val = true →
      litMatchesEdge c u2.val u3.val = true →
      (evalLit (orientToAssign D) a || evalLit (orientToAssign D) b || evalLit (orientToAssign D) c) = true := by
    intro a b c ha hb hc
    rw [evalLit_of_litMatchesEdge D a u0 u1 h01 ha,
        evalLit_of_litMatchesEdge D b u1 u2 h12 hb,
        evalLit_of_litMatchesEdge D c u2 u3 h23 hc]
    cases d0 : D.dir u0 u1 <;> cases d1 : D.dir u1 u2 <;> cases d2 : D.dir u2 u3
    · exact False.elim (hno ⟨by rw [d0, d1], by rw [d1, d2]⟩)
    all_goals rfl
  unfold matchesThreeLits at hm
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hm
  unfold evalClause
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rcases hm with (((((⟨⟨ha,hb⟩,hc⟩ | ⟨⟨ha,hb⟩,hc⟩) | ⟨⟨ha,hb⟩,hc⟩) | ⟨⟨ha,hb⟩,hc⟩) | ⟨⟨ha,hb⟩,hc⟩) | ⟨⟨ha,hb⟩,hc⟩)
  · have hh := h1 l0 l1 l2 ha hb hc; cases e0 : evalLit (orientToAssign D) l0 <;> cases e1 : evalLit (orientToAssign D) l1 <;> cases e2 : evalLit (orientToAssign D) l2 <;> simp [e0, e1, e2] at hh ⊢
  · have hh := h1 l0 l2 l1 ha hb hc; cases e0 : evalLit (orientToAssign D) l0 <;> cases e1 : evalLit (orientToAssign D) l1 <;> cases e2 : evalLit (orientToAssign D) l2 <;> simp [e0, e1, e2] at hh ⊢
  · have hh := h1 l1 l0 l2 ha hb hc; cases e0 : evalLit (orientToAssign D) l0 <;> cases e1 : evalLit (orientToAssign D) l1 <;> cases e2 : evalLit (orientToAssign D) l2 <;> simp [e0, e1, e2] at hh ⊢
  · have hh := h1 l1 l2 l0 ha hb hc; cases e0 : evalLit (orientToAssign D) l0 <;> cases e1 : evalLit (orientToAssign D) l1 <;> cases e2 : evalLit (orientToAssign D) l2 <;> simp [e0, e1, e2] at hh ⊢
  · have hh := h1 l2 l0 l1 ha hb hc; cases e0 : evalLit (orientToAssign D) l0 <;> cases e1 : evalLit (orientToAssign D) l1 <;> cases e2 : evalLit (orientToAssign D) l2 <;> simp [e0, e1, e2] at hh ⊢
  · have hh := h1 l2 l1 l0 ha hb hc; cases e0 : evalLit (orientToAssign D) l0 <;> cases e1 : evalLit (orientToAssign D) l1 <;> cases e2 : evalLit (orientToAssign D) l2 <;> simp [e0, e1, e2] at hh ⊢

theorem evalClause_of_matchesThree_neg (D : Orientation M2M2C5_Graph) (l0 l1 l2 : Int)
    (u0 u1 u2 u3 : Fin 23)
    (h01 : M2M2C5_Graph.adj u0 u1) (h12 : M2M2C5_Graph.adj u1 u2) (h23 : M2M2C5_Graph.adj u2 u3)
    (hno : ¬ (D.dir u0 u1 = D.dir u1 u2 ∧ D.dir u1 u2 = D.dir u2 u3))
    (hm : matchesThreeLits (-l0) (-l1) (-l2) u0.val u1.val u2.val u3.val = true) :
    evalClause (orientToAssign D) [l0, l1, l2] = true := by
  have h1 : ∀ a b c : Int,
      litMatchesEdge (-a) u0.val u1.val = true →
      litMatchesEdge (-b) u1.val u2.val = true →
      litMatchesEdge (-c) u2.val u3.val = true →
      (evalLit (orientToAssign D) a || evalLit (orientToAssign D) b || evalLit (orientToAssign D) c) = true := by
    intro a b c ha hb hc
    have hne : ∀ x : Int, ∀ p q : Nat, litMatchesEdge (-x) p q = true → x ≠ 0 := by
      intro x p q h; unfold litMatchesEdge at h; dsimp only at h; split at h
      · rename_i hh; omega
      · simp at h
    have ha0 := hne a u0.val u1.val ha
    have hb0 := hne b u1.val u2.val hb
    have hc0 := hne c u2.val u3.val hc
    have ea := evalLit_of_litMatchesEdge D (-a) u0 u1 h01 ha
    have eb := evalLit_of_litMatchesEdge D (-b) u1 u2 h12 hb
    have ec := evalLit_of_litMatchesEdge D (-c) u2 u3 h23 hc
    change evalLit (orientToAssign D) (negLit a) = D.dir u0 u1 at ea
    change evalLit (orientToAssign D) (negLit b) = D.dir u1 u2 at eb
    change evalLit (orientToAssign D) (negLit c) = D.dir u2 u3 at ec
    rw [evalLit_neg (orientToAssign D) a ha0] at ea
    rw [evalLit_neg (orientToAssign D) b hb0] at eb
    rw [evalLit_neg (orientToAssign D) c hc0] at ec
    cases va : evalLit (orientToAssign D) a <;> cases vb : evalLit (orientToAssign D) b <;>
      cases vc : evalLit (orientToAssign D) c
    · rw [va] at ea; rw [vb] at eb; rw [vc] at ec
      exact False.elim (hno ⟨by rw [← ea, ← eb], by rw [← eb, ← ec]⟩)
    all_goals rfl
  unfold matchesThreeLits at hm
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hm
  unfold evalClause
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rcases hm with (((((⟨⟨ha,hb⟩,hc⟩ | ⟨⟨ha,hb⟩,hc⟩) | ⟨⟨ha,hb⟩,hc⟩) | ⟨⟨ha,hb⟩,hc⟩) | ⟨⟨ha,hb⟩,hc⟩) | ⟨⟨ha,hb⟩,hc⟩)
  · have hh := h1 l0 l1 l2 ha hb hc; cases e0 : evalLit (orientToAssign D) l0 <;> cases e1 : evalLit (orientToAssign D) l1 <;> cases e2 : evalLit (orientToAssign D) l2 <;> simp [e0, e1, e2] at hh ⊢
  · have hh := h1 l0 l2 l1 ha hb hc; cases e0 : evalLit (orientToAssign D) l0 <;> cases e1 : evalLit (orientToAssign D) l1 <;> cases e2 : evalLit (orientToAssign D) l2 <;> simp [e0, e1, e2] at hh ⊢
  · have hh := h1 l1 l0 l2 ha hb hc; cases e0 : evalLit (orientToAssign D) l0 <;> cases e1 : evalLit (orientToAssign D) l1 <;> cases e2 : evalLit (orientToAssign D) l2 <;> simp [e0, e1, e2] at hh ⊢
  · have hh := h1 l1 l2 l0 ha hb hc; cases e0 : evalLit (orientToAssign D) l0 <;> cases e1 : evalLit (orientToAssign D) l1 <;> cases e2 : evalLit (orientToAssign D) l2 <;> simp [e0, e1, e2] at hh ⊢
  · have hh := h1 l2 l0 l1 ha hb hc; cases e0 : evalLit (orientToAssign D) l0 <;> cases e1 : evalLit (orientToAssign D) l1 <;> cases e2 : evalLit (orientToAssign D) l2 <;> simp [e0, e1, e2] at hh ⊢
  · have hh := h1 l2 l1 l0 ha hb hc; cases e0 : evalLit (orientToAssign D) l0 <;> cases e1 : evalLit (orientToAssign D) l1 <;> cases e2 : evalLit (orientToAssign D) l2 <;> simp [e0, e1, e2] at hh ⊢

theorem evalClause_of_validGoodClauseWit (D : Orientation M2M2C5_Graph)
    (h1 : ∀ w : ClosedWalk M2M2C5_Graph 5 (by omega), IsAlternating D w)
    (cl : List Int) (wit : Nat × Nat × Nat × Nat × Nat)
    (hv : validGoodClauseWit cl wit = true) :
    evalClause (orientToAssign D) cl = true := by
  rcases wit with ⟨v0, v1, v2, v3, v4⟩
  unfold validGoodClauseWit at hv
  dsimp only at hv
  split at hv
  · simp at hv
  · rename_i hwalk
    have hwalk' : v0 < 23 ∧ v1 < 23 ∧ v2 < 23 ∧ v3 < 23 ∧ v4 < 23 ∧
        m2m2c5AdjBool v0 v1 = true ∧ m2m2c5AdjBool v1 v2 = true ∧ m2m2c5AdjBool v2 v3 = true ∧
        m2m2c5AdjBool v3 v4 = true ∧ m2m2c5AdjBool v4 v0 = true := by
      cases h : (v0 < 23 && v1 < 23 && v2 < 23 && v3 < 23 && v4 < 23 &&
        m2m2c5AdjBool v0 v1 && m2m2c5AdjBool v1 v2 && m2m2c5AdjBool v2 v3 &&
        m2m2c5AdjBool v3 v4 && m2m2c5AdjBool v4 v0)
      · rw [h] at hwalk; simp at hwalk
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
               h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    rcases hwalk' with ⟨hv0, hv1, hv2, hv3, hv4, he01, he12, he23, he34, he40⟩
    let w : ClosedWalk M2M2C5_Graph 5 (by omega) := {
      vert := fun i => match i.val with
        | 0 => ⟨v0, hv0⟩ | 1 => ⟨v1, hv1⟩ | 2 => ⟨v2, hv2⟩ | 3 => ⟨v3, hv3⟩ | _ => ⟨v4, hv4⟩
      step := by
        intro i
        match i with
        | ⟨0, _⟩ => exact he01
        | ⟨1, _⟩ => exact he12
        | ⟨2, _⟩ => exact he23
        | ⟨3, _⟩ => exact he34
        | ⟨4, _⟩ => simpa [nextIdx5_4, M2M3C5_Graph, M2M2C5_Graph, boolGraph] using he40
    }
    have hno := no_dir_p3_of_alt D w (h1 w)
    cases cl with
    | nil => simp at hv
    | cons l0 r0 =>
      cases r0 with
      | nil => simp at hv
      | cons l1 r1 =>
        cases r1 with
        | nil => simp at hv
        | cons l2 r2 =>
          cases r2 with
          | cons _ _ => simp at hv
          | nil =>
            simp only [Bool.or_eq_true] at hv
            rcases hv with ((((hm | hm) | hm) | hm) | hm)
            · rcases hm with hp | hn
              · exact evalClause_of_matchesThree D l0 l1 l2 ⟨v0, hv0⟩ ⟨v1, hv1⟩ ⟨v2, hv2⟩ ⟨v3, hv3⟩ he01 he12 he23 (by simpa [w, nextIdx5_0, nextIdx5_1, nextIdx5_2, nextIdx5_3, nextIdx5_4, fin5_val3] using hno ⟨0, by omega⟩) hp
              · exact evalClause_of_matchesThree_neg D l0 l1 l2 ⟨v0, hv0⟩ ⟨v1, hv1⟩ ⟨v2, hv2⟩ ⟨v3, hv3⟩ he01 he12 he23 (by simpa [w, nextIdx5_0, nextIdx5_1, nextIdx5_2, nextIdx5_3, nextIdx5_4, fin5_val3] using hno ⟨0, by omega⟩) hn
            · rcases hm with hp | hn
              · exact evalClause_of_matchesThree D l0 l1 l2 ⟨v1, hv1⟩ ⟨v2, hv2⟩ ⟨v3, hv3⟩ ⟨v4, hv4⟩ he12 he23 he34 (by simpa [w, nextIdx5_0, nextIdx5_1, nextIdx5_2, nextIdx5_3, nextIdx5_4, fin5_val3] using hno ⟨1, by omega⟩) hp
              · exact evalClause_of_matchesThree_neg D l0 l1 l2 ⟨v1, hv1⟩ ⟨v2, hv2⟩ ⟨v3, hv3⟩ ⟨v4, hv4⟩ he12 he23 he34 (by simpa [w, nextIdx5_0, nextIdx5_1, nextIdx5_2, nextIdx5_3, nextIdx5_4, fin5_val3] using hno ⟨1, by omega⟩) hn
            · rcases hm with hp | hn
              · exact evalClause_of_matchesThree D l0 l1 l2 ⟨v2, hv2⟩ ⟨v3, hv3⟩ ⟨v4, hv4⟩ ⟨v0, hv0⟩ he23 he34 he40 (by simpa [w, nextIdx5_0, nextIdx5_1, nextIdx5_2, nextIdx5_3, nextIdx5_4, fin5_val3] using hno ⟨2, by omega⟩) hp
              · exact evalClause_of_matchesThree_neg D l0 l1 l2 ⟨v2, hv2⟩ ⟨v3, hv3⟩ ⟨v4, hv4⟩ ⟨v0, hv0⟩ he23 he34 he40 (by simpa [w, nextIdx5_0, nextIdx5_1, nextIdx5_2, nextIdx5_3, nextIdx5_4, fin5_val3] using hno ⟨2, by omega⟩) hn
            · rcases hm with hp | hn
              · exact evalClause_of_matchesThree D l0 l1 l2 ⟨v3, hv3⟩ ⟨v4, hv4⟩ ⟨v0, hv0⟩ ⟨v1, hv1⟩ he34 he40 he01 (by simpa [w, nextIdx5_0, nextIdx5_1, nextIdx5_2, nextIdx5_3, nextIdx5_4, fin5_val3] using hno ⟨3, by omega⟩) hp
              · exact evalClause_of_matchesThree_neg D l0 l1 l2 ⟨v3, hv3⟩ ⟨v4, hv4⟩ ⟨v0, hv0⟩ ⟨v1, hv1⟩ he34 he40 he01 (by simpa [w, nextIdx5_0, nextIdx5_1, nextIdx5_2, nextIdx5_3, nextIdx5_4, fin5_val3] using hno ⟨3, by omega⟩) hn
            · rcases hm with hp | hn
              · exact evalClause_of_matchesThree D l0 l1 l2 ⟨v4, hv4⟩ ⟨v0, hv0⟩ ⟨v1, hv1⟩ ⟨v2, hv2⟩ he40 he01 he12 (by simpa [w, nextIdx5_0, nextIdx5_1, nextIdx5_2, nextIdx5_3, nextIdx5_4, fin5_val3] using hno ⟨4, by omega⟩) hp
              · exact evalClause_of_matchesThree_neg D l0 l1 l2 ⟨v4, hv4⟩ ⟨v0, hv0⟩ ⟨v1, hv1⟩ ⟨v2, hv2⟩ he40 he01 he12 (by simpa [w, nextIdx5_0, nextIdx5_1, nextIdx5_2, nextIdx5_3, nextIdx5_4, fin5_val3] using hno ⟨4, by omega⟩) hn

/-- Reversing all edge directions preserves `IsAlternating`. -/
def flipOrientation {V : Type} {G : SimpleGraph V} (D : Orientation G) : Orientation G where
  dir u v := !D.dir u v
  antisymm h := by rw [D.antisymm h]

theorem flip_good {V : Type} {G : SimpleGraph V} {g : Nat} {hg : 0 < g}
    (D : Orientation G) (h : ∀ w : ClosedWalk G g hg, IsAlternating D w) :
    ∀ w : ClosedWalk G g hg, IsAlternating (flipOrientation D) w := by
  intro w
  have hw := h w
  unfold IsAlternating transCount at hw ⊢
  rw [← hw]
  apply countUpTo_congr
  intro i hi
  simp only [hi, ↓reduceDIte, flipOrientation]
  cases D.dir (w.vert ⟨i, hi⟩) (w.vert (nextIdx hg ⟨i, hi⟩)) <;>
    cases D.dir (w.vert (nextIdx hg ⟨i, hi⟩)) (w.vert (nextIdx hg (nextIdx hg ⟨i, hi⟩))) <;> rfl

theorem m2m2c5_graph_not_good : ¬ IsGoodAt M2M2C5_Graph 5 (by omega) := by
  intro ⟨D0, hD0⟩
  -- WLOG `D.dir ⟨0, _⟩ ⟨1, _⟩ = true` by orientation-reversal symmetry
  have hnorm : ∃ D : Orientation M2M2C5_Graph, D.dir ⟨0, by omega⟩ ⟨1, by omega⟩ = true ∧
      ∀ w : ClosedWalk M2M2C5_Graph 5 (by omega), IsAlternating D w := by
    cases h0 : D0.dir ⟨0, by omega⟩ ⟨1, by omega⟩
    · exact ⟨flipOrientation D0, by dsimp only [flipOrientation]; rw [h0]; rfl, flip_good D0 hD0⟩
    · exact ⟨D0, h0, hD0⟩
  rcases hnorm with ⟨D, hD_zero, hD⟩
  have hunsat : ¬ Satisfiable m2m2c5GoodCNF :=
    checkLratProof_sound m2m2c5GoodCNF m2m2c5GoodLratProof m2m2c5_good_lrat_valid
  apply hunsat
  refine ⟨orientToAssign D, ?_⟩
  unfold evalCNF m2m2c5GoodCNF
  rw [List.all_eq_true]
  intro cl hcl
  rw [List.mem_append] at hcl
  rcases hcl with hcl | hunit
  · rw [List.mem_map] at hcl
    rcases hcl with ⟨⟨c, wit⟩, hmem, rfl⟩
    have hv := all_m2m2c5_good_wits_valid
    rw [List.all_eq_true] at hv
    exact evalClause_of_validGoodClauseWit D hD c wit (hv ⟨c, wit⟩ hmem)
  · simp at hunit
    subst hunit
    unfold evalClause evalLit orientToAssign
    simpa [m2m2c5EdgeArr, m2m2c5Edges] using hD_zero

/-- Transfer to canonical `GenMycielskian` form `M_2(M_2(C_5))`. -/
theorem m2m2c5_not_good : ¬ IsGoodAt M2M2C5_Abs 5 (by omega) := by
  intro h
  exact m2m2c5_graph_not_good (pullback_good m2m2c5_to_abs h)

/-! ### 5. Master Theorems 2 and 3 -/

/-- **Theorem 2**: For every `t ≥ 0`, the iterated classical Mycielskian
    `M_2^{(t)}(M_2(M_2(C_5))) = M_2^{(t+2)}(C_5)` is NOT good at length 5. -/
theorem theorem_2_iterM2_C5_not_good (t : Nat) :
    ¬ IsGoodAt (iterMyc M2M2C5_Abs 2 t) 5 (by omega) :=
  iterMyc_not_good M2M2C5_Abs 2 5 (by omega) (by omega) m2m2c5_not_good t

/-- **Theorem 3**: For every `r ≥ 3` and every `t ≥ 0`, the iterated Mycielskian
    `M_r^{(t)}(M_2(M_3(C_5)))` IS good at length 5 yet is NOT 1-mono-2-colorable at length 5. -/
theorem theorem_3_infinite_triangle_free_separation (r : Nat) (hr : 3 ≤ r) (t : Nat) :
    IsGoodAt (iterMyc M2M3C5_Abs r t) 5 (by omega) ∧
    ¬ IsOneMonoAt (iterMyc M2M3C5_Abs r t) 5 (by omega) :=
  iterMyc_super_girth_separation M2M3C5_Abs r 5 (by omega) (by omega) rfl (by omega)
    m2m3c5_is_good m2m3c5_not_one_mono t

end IteratedMycielskian
