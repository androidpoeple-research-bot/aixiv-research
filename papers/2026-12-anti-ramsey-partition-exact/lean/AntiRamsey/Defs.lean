/-!
# Core Definitions for Rainbow-Partition-Free Colorings of `P([r])`

Pure-kernel `Init`-only Lean 4 formalization of rainbow-partition-free (RPF) colorings
on proper non-empty subsets of `[r]`, represented via canonical complement-invariant
bitmasks and abstract subset structures.
-/

namespace AntiRamsey

/-- Abstract subset algebra on `[r]` for universal structural theorems (`∀ r ≥ 3`). -/
structure SubsetSystem (r : Nat) where
  Subset : Type
  card : Subset → Nat
  disjoint : Subset → Subset → Prop
  union_disj : Subset → Subset → Subset
  compl : Subset → Subset
  card_compl : ∀ A, card (compl A) = r - card A
  card_union_disj : ∀ A B, disjoint A B → card (union_disj A B) = card A + card B
  compl_invol : ∀ A, compl (compl A) = A

/-- A subset is proper non-empty if `0 < |A| < r`. -/
def IsProper {r : Nat} (S : SubsetSystem r) (A : S.Subset) : Prop :=
  0 < S.card A ∧ S.card A < r

/-- A coloring `f : S.Subset → Nat` is rainbow-partition-free (RPF) if:
    1. Complementary proper subsets share the same color (`f(A) = f([r] \ A)`), and
    2. No 3-partition `A ⊔ B ⊔ C = [r]` of proper subsets receives 3 distinct colors. -/
structure IsRPF {r : Nat} (S : SubsetSystem r) (f : S.Subset → Nat) : Prop where
  compl_eq : ∀ A, IsProper S A → f (S.compl A) = f A
  no_rainbow_3 : ∀ A B,
    IsProper S A → IsProper S B → S.disjoint A B →
    S.card A + S.card B < r →
    f A = f B ∨ f A = f (S.compl (S.union_disj A B)) ∨ f B = f (S.compl (S.union_disj A B))

/-- Minimum-size representative `R` of its color class `f R` among proper subsets. -/
def IsMinRep {r : Nat} (S : SubsetSystem r) (f : S.Subset → Nat) (R : S.Subset) : Prop :=
  IsProper S R ∧ ∀ X, IsProper S X → f X = f R → S.card R ≤ S.card X

/-- Concrete bitmask popcount on natural numbers (for `r ≤ 7` witnesses). -/
def popcount (n : Nat) : Nat :=
  (n % 2) + ((n / 2) % 2) + ((n / 4) % 2) + ((n / 8) % 2) +
  ((n / 16) % 2) + ((n / 32) % 2) + ((n / 64) % 2)

/-- Concrete RPF predicate on canonical bitmasks `1 .. 2^(r-1) - 1` (representing complementary pairs
    of `P([r]) \ {∅, [r]}` not containing element `r-1`). Every 3-partition of `[r]` corresponds
    bijectively to disjoint non-empty `a, b < 2^(r-1)` with third rep `a ||| b`. -/
def isRpfBool (r : Nat) (col : Nat → Nat) : Bool :=
  let n := (1 <<< (r - 1)) - 1
  (List.range n).all fun a0 =>
    let a := a0 + 1
    (List.range n).all fun b0 =>
      let b := b0 + 1
      if a < b && (a &&& b) == 0 then
        let c := a ||| b
        col a == col b || col a == col c || col b == col c
      else true

/-- Count distinct colors used by `col` on `1 .. 2^(r-1) - 1`. -/
def countDistinctColors (r : Nat) (col : Nat → Nat) : Nat :=
  let n := (1 <<< (r - 1)) - 1
  let xs := (List.range n).map (fun i => col (i + 1))
  (xs.foldl (fun acc c => if acc.contains c then acc else c :: acc) []).length

end AntiRamsey
