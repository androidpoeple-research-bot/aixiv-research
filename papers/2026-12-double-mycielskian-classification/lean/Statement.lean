/-!
# Core Definitions for Iterated Generalized Mycielskians and Alternating Odd Cycles

Pure `Init`-only Lean 4 definitions (no Mathlib):
- Finite simple graphs, homomorphisms, closed walks of length `L`,
- Orientations, alternating odd walks/cycles (`IsAlternating`),
- 1-monochromatic 2-colorings (`IsOneMono`),
- Generalized Mycielskian `GenMycielskian G r` (`M_r(G)`),
- Odd cycles `C_{2k+1}` and iterated constructions `M_2(M_2(C_5))`, `M_2(M_3(C_5))`.
-/

namespace IteratedMycielskian

/-- A simple undirected graph on vertex type `V`. -/
structure SimpleGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v

/-- A graph homomorphism preserves adjacency. -/
structure Hom {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) where
  toFun : V → W
  map_adj : ∀ {u v}, G.adj u v → H.adj (toFun u) (toFun v)

/-- Cyclic successor on `Fin L` (for `L > 0`). -/
def nextIdx {L : Nat} (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩

/-- A closed walk of length `L` (`L > 0`) in `G`. -/
structure ClosedWalk {V : Type} (G : SimpleGraph V) (L : Nat) (hL : 0 < L) where
  vert : Fin L → V
  step : ∀ i : Fin L, G.adj (vert i) (vert (nextIdx hL i))

/-- An orientation of `G`: a Boolean direction on every pair that is antisymmetric on edges. -/
structure Orientation {V : Type} (G : SimpleGraph V) where
  dir : V → V → Bool
  antisymm : ∀ {u v}, G.adj u v → dir u v = !dir v u

/-- Count of indices `i < n` satisfying predicate `p`. -/
def countUpTo (n : Nat) (p : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => countUpTo k p + if p k then 1 else 0

/-- Number of transitive vertices on a closed walk `w` of length `L` under orientation `D`. -/
def transCount {V : Type} {G : SimpleGraph V} {L : Nat} {hL : 0 < L}
    (D : Orientation G) (w : ClosedWalk G L hL) : Nat :=
  countUpTo L fun i =>
    if h : i < L then
      let i0 : Fin L := ⟨i, h⟩
      let i1 := nextIdx hL i0
      let i2 := nextIdx hL i1
      D.dir (w.vert i0) (w.vert i1) == D.dir (w.vert i1) (w.vert i2)
    else false

/-- A closed walk of length `L` is alternating under `D` iff it has exactly 1 transitive vertex. -/
def IsAlternating {V : Type} {G : SimpleGraph V} {L : Nat} {hL : 0 < L}
    (D : Orientation G) (w : ClosedWalk G L hL) : Prop :=
  transCount D w = 1

/-- Number of monochromatic edges on a closed walk `w` under 2-coloring `chi`. -/
def monoCount {V : Type} {G : SimpleGraph V} {L : Nat} {hL : 0 < L}
    (chi : V → Bool) (w : ClosedWalk G L hL) : Nat :=
  countUpTo L fun i =>
    if h : i < L then
      let i0 : Fin L := ⟨i, h⟩
      let i1 := nextIdx hL i0
      chi (w.vert i0) == chi (w.vert i1)
    else false

/-- A closed walk has exactly 1 monochromatic edge under 2-coloring `chi`. -/
def IsOneMono {V : Type} {G : SimpleGraph V} {L : Nat} {hL : 0 < L}
    (chi : V → Bool) (w : ClosedWalk G L hL) : Prop :=
  monoCount chi w = 1

/-- `G` is good at length `g` iff some orientation makes every closed `g`-walk alternating. -/
def IsGoodAt {V : Type} (G : SimpleGraph V) (g : Nat) (hg : 0 < g) : Prop :=
  ∃ D : Orientation G, ∀ w : ClosedWalk G g hg, IsAlternating D w

/-- `G` is 1-mono-2-colorable at length `g` iff some 2-coloring gives every closed `g`-walk
    exactly one monochromatic edge. -/
def IsOneMonoAt {V : Type} (G : SimpleGraph V) (g : Nat) (hg : 0 < g) : Prop :=
  ∃ chi : V → Bool, ∀ w : ClosedWalk G g hg, IsOneMono chi w

/-- `G` has no odd closed walk of length strictly less than `g`. -/
def NoOddWalkBelow {V : Type} (G : SimpleGraph V) (g : Nat) : Prop :=
  ∀ (L : Nat) (hL : 0 < L), L % 2 = 1 → L < g → ClosedWalk G L hL → False

/-- Vertex set of the `r`-level generalized Mycielskian `M_r(G)`:
    `none` is the apex `ω`, and `some (v, i)` is `(v, i)` for `0 ≤ i < r`. -/
abbrev MycVert (V : Type) (r : Nat) := Option (V × Fin r)

/-- Adjacency relation of the `r`-level generalized Mycielskian `M_r(G)` (for `r ≥ 1`). -/
def mycAdj {V : Type} (G : SimpleGraph V) (r : Nat) : MycVert V r → MycVert V r → Prop
  | some (u, i), some (v, j) =>
      G.adj u v ∧ ((i.val = 0 ∧ j.val = 0) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val)
  | none, some (_, j) => j.val + 1 = r
  | some (_, i), none => i.val + 1 = r
  | none, none => False

/-- The `r`-level generalized Mycielskian `M_r(G)`. -/
def GenMycielskian {V : Type} (G : SimpleGraph V) (r : Nat) : SimpleGraph (MycVert V r) where
  adj := mycAdj G r
  symm := by
    intro u v h
    cases u with
    | none =>
      cases v with
      | none => exact h
      | some vj => exact h
    | some ui =>
      cases v with
      | none => exact h
      | some vj =>
        rcases h with ⟨hadj, hlev⟩
        refine ⟨G.symm hadj, ?_⟩
        rcases hlev with ⟨h1, h2⟩ | h1 | h1
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h1)
  loopless := by
    intro u h
    cases u with
    | none => exact h
    | some ui => exact G.loopless ui.1 h.1

/-- Canonical level-0 embedding `G ↪ M_r(G)` (for `r ≥ 1`). -/
def levelZeroHom {V : Type} (G : SimpleGraph V) (r : Nat) (hr : 0 < r) :
    Hom G (GenMycielskian G r) where
  toFun v := some (v, ⟨0, hr⟩)
  map_adj h := ⟨h, Or.inl ⟨rfl, rfl⟩⟩

/-- Iterated `r`-level generalized Mycielskian `M_r^{(t)}(G)`. -/
def iterMycVert (V : Type) (r : Nat) : Nat → Type
  | 0 => V
  | t + 1 => MycVert (iterMycVert V r t) r

def iterMyc {V : Type} (G : SimpleGraph V) (r : Nat) :
    (t : Nat) → SimpleGraph (iterMycVert V r t)
  | 0 => G
  | t + 1 => GenMycielskian (iterMyc G r t) r

/-- The odd cycle `C_m` on `Fin m` (for `m ≥ 3`). -/
def cycleGraph (m : Nat) (hm : 3 ≤ m) : SimpleGraph (Fin m) where
  adj u v := (u.val + 1) % m = v.val ∨ (v.val + 1) % m = u.val
  symm := by
    intro u v h
    exact h.symm
  loopless := by
    intro v h
    have hv : v.val < m := v.isLt
    have hneq : (v.val + 1) % m ≠ v.val := by
      by_cases h1 : v.val + 1 < m
      · rw [Nat.mod_eq_of_lt h1]; omega
      · have heq : v.val + 1 = m := by omega
        rw [heq, Nat.mod_self]; omega
    rcases h with h | h <;> exact hneq h

end IteratedMycielskian

namespace DoubleMycielskian

open IteratedMycielskian

/-- Vertex set of the doubly iterated generalized Mycielskian `M_{r₂}(M_{r₁}(G))`. -/
abbrev DoubleMyc (V : Type) (r₁ r₂ : Nat) := MycVert (MycVert V r₁) r₂

/-- The doubly iterated generalized Mycielskian `M_{r₂}(M_{r₁}(G))`. -/
def DoubleMycGraph {V : Type} (G : SimpleGraph V) (r₁ r₂ : Nat) :
    SimpleGraph (DoubleMyc V r₁ r₂) :=
  GenMycielskian (GenMycielskian G r₁) r₂

/-- The odd girth `min(2k+1, 2r₁+1, 2r₂+1)` of `M_{r₂}(M_{r₁}(C_{2k+1}))`. -/
def oddGirthTriple (r₁ r₂ k : Nat) : Nat :=
  Nat.min (2 * k + 1) (Nat.min (2 * r₁ + 1) (2 * r₂ + 1))

/-- Height-parity 2-coloring `max(a, b) mod 2` for `M_r(M_r(H))` (Theorem 1). -/
def maxParityChi {V : Type} (r : Nat) : DoubleMyc V r r → Bool
  | none => (r % 2 == 1)
  | some (none, _) => (r % 2 == 1)
  | some (some (_, a), b) => (Nat.max a.val b.val % 2 == 1)

/-- 2D Staircase-Wedge support indicator `f(b, a, v)` for `M_r(M_{r₁}(C_{2r+1}))` (Theorem 2a). -/
def staircaseF (r r₁ : Nat) : DoubleMyc (Fin (2 * r + 1)) r₁ r → Bool
  | none => false
  | some (none, _) => false
  | some (some (v, a), b) =>
      decide (a.val + b.val + 1 ≤ r₁ ∧ b.val ≤ v.val ∧ v.val + b.val + 2 ≤ 2 * r ∧ (v.val - b.val) % 2 = 0)

/-- 2D Staircase-Wedge 2-coloring `χ_{r, r₁}` for `M_r(M_{r₁}(C_{2r+1}))` (Theorem 2a). -/
def staircaseWedgeColor (r r₁ : Nat) : DoubleMyc (Fin (2 * r + 1)) r₁ r → Bool
  | none => false
  | some (x, b) =>
      let parity := ((r - b.val) % 2 == 1)
      let f := staircaseF r r₁ (some (x, b))
      xor f parity

end DoubleMycielskian
