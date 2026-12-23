/-
  Statement.lean — Pure-kernel (Init-only) definitions and formal specification for:
  Complete Affirmative Settlement of Almási–Simonyi Question 4 on Generalized Mycielskians M_r(C_{2k+1}).

  Zero external dependencies (Init only), zero sorry, zero native_decide.
-/

namespace MycielskianAlternating

/-- Vertices of the r-level generalized Mycielskian M_r(C_{2k+1}):
    either a layered vertex (v, i) with v < 2k+1 and i < r, or the apex z. -/
inductive Vertex (r k : Nat) : Type where
  | layer (v : Nat) (i : Nat) (hv : v < 2 * k + 1) (hi : i < r) : Vertex r k
  | apex : Vertex r k
  deriving DecidableEq

/-- Adjacency on the odd cycle C_{2k+1} with vertices 0, ..., 2k. -/
def cycleAdj (k u v : Nat) : Prop :=
  (u + 1) % (2 * k + 1) = v ∨ (v + 1) % (2 * k + 1) = u

/-- Edge relation of the r-level generalized Mycielskian M_r(C_{2k+1})
    (Almási–Simonyi, arXiv:2508.18487v1, Definition 6). -/
def Adj (r k : Nat) : Vertex r k → Vertex r k → Prop
  | .layer u i _ _, .layer v j _ _ =>
      cycleAdj k u v ∧ ((i = 0 ∧ j = 0) ∨ i + 1 = j ∨ j + 1 = i)
  | .layer _ i _ _, .apex => i + 1 = r
  | .apex, .layer _ i _ _ => i + 1 = r
  | .apex, .apex => False

/-- A valid orientation of a symmetric irreflexive graph `adj`. -/
structure IsOrientation {V : Type} (adj : V → V → Prop) (dir : V → V → Prop) : Prop where
  complete : ∀ u v, adj u v → dir u v ∨ dir v u
  sound : ∀ u v, dir u v → adj u v
  antisymm : ∀ u v, dir u v → ¬ dir v u

/-- Cyclic successor on Fin L (for L ≥ 1). -/
def finNext {L : Nat} (hL : 0 < L) (t : Fin L) : Fin L :=
  ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩

/-- Cyclic predecessor on Fin L (for L ≥ 1). -/
def finPrev {L : Nat} (hL : 0 < L) (t : Fin L) : Fin L :=
  ⟨(t.val + L - 1) % L, Nat.mod_lt _ hL⟩

/-- A closed walk of length L in a graph `adj`. -/
structure ClosedWalk {V : Type} (adj : V → V → Prop) (L : Nat) where
  pos : 0 < L
  vert : Fin L → V
  step : ∀ t : Fin L, adj (vert t) (vert (finNext pos t))

/-- A simple odd cycle of length L = 2s + 1 ≥ 3. -/
structure OddCycle {V : Type} (adj : V → V → Prop) (L : Nat) extends ClosedWalk adj L where
  odd : L % 2 = 1
  ge3 : 3 ≤ L
  injective : ∀ t₁ t₂ : Fin L, vert t₁ = vert t₂ → t₁ = t₂

/-- Along a cycle `c` and orientation `dir`, vertex `t` is a transition vertex
    (in-degree 1 and out-degree 1 on the cycle) if one incident edge enters and one leaves. -/
def isTransition {V : Type} {adj : V → V → Prop} {L : Nat}
    (dir : V → V → Prop) (c : OddCycle adj L) (t : Fin L) : Prop :=
  (dir (c.vert (finPrev c.pos t)) (c.vert t) ∧ dir (c.vert t) (c.vert (finNext c.pos t))) ∨
  (dir (c.vert (finNext c.pos t)) (c.vert t) ∧ dir (c.vert t) (c.vert (finPrev c.pos t)))

/-- An oriented odd cycle is alternating (Almási–Simonyi, Sec. 1) if there is
    a unique transition vertex (every other vertex is a source or a sink on the cycle). -/
def IsAlternatingCycle {V : Type} {adj : V → V → Prop} {L : Nat}
    (dir : V → V → Prop) (c : OddCycle adj L) : Prop :=
  ∃ t₀ : Fin L, isTransition dir c t₀ ∧ ∀ t : Fin L, isTransition dir c t → t = t₀

/-- Number of monochromatic edges along a closed walk `c` under 2-coloring `χ`. -/
def monoCountAux {V : Type} {adj : V → V → Prop} {L : Nat}
    (χ : V → Bool) (c : ClosedWalk adj L) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      monoCountAux χ c n +
      if h : n < L then
        if χ (c.vert ⟨n, h⟩) = χ (c.vert (finNext c.pos ⟨n, h⟩)) then 1 else 0
      else 0

def monoCount {V : Type} {adj : V → V → Prop} {L : Nat}
    (χ : V → Bool) (c : ClosedWalk adj L) : Nat :=
  monoCountAux χ c L

/-- The universal wedge 2-coloring χ_{r,k} : V(M_r(C_{2k+1})) → Bool. -/
def wedgeColor (r k : Nat) : Vertex r k → Bool
  | .layer v i _ _ =>
      if i ≤ v ∧ v ≤ 2 * k - i then (v % 2 == 1) else (i % 2 == 1)
  | .apex => (r % 2 == 1)

/-- Canonical integer encoding of vertices used only as a deterministic tie-breaker
    for orienting monochromatic edges. -/
def vertexRank (r k : Nat) : Vertex r k → Nat
  | .layer v i _ _ => i * (2 * k + 1) + v
  | .apex => r * (2 * k + 1)

/-- Orientation induced by a 2-coloring `χ` and an injective rank tie-breaker:
    bichromatic edges go from `false` (color 0) to `true` (color 1);
    monochromatic edges go from smaller rank to larger rank. -/
def inducedOrient {V : Type} (adj : V → V → Prop) (χ : V → Bool) (rank : V → Nat)
    (u v : V) : Prop :=
  adj u v ∧
  ((χ u = false ∧ χ v = true) ∨ (χ u = χ v ∧ rank u < rank v))

/-- The explicit universal orientation of M_r(C_{2k+1}). -/
def wedgeOrient (r k : Nat) : Vertex r k → Vertex r k → Prop :=
  inducedOrient (Adj r k) (wedgeColor r k) (vertexRank r k)

/-- Odd girth formula min(2k+1, 2r+1). -/
def oddGirthFormula (r k : Nat) : Nat :=
  Nat.min (2 * k + 1) (2 * r + 1)

end MycielskianAlternating
