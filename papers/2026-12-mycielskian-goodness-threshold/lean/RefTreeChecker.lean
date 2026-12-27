import Statement
import Dichotomy

/-!
# Pure-`Init` Kernel-Checked DPLL Refutation-Tree Checker (`RefTreeChecker`)

Zero-overhead kernel-reducible checker for `¬ IsGoodAt G g hg`:
- `BinTree α` (`O(log N)` lookup, zero `Array`/`GetElem!`),
- `AssignMap` radix trie (`O(log m)` get/set using only kernel-accelerated `div 2` / `mod 2`),
- Direct `List (Nat × Bool)` pattern matching for cycle validation and conflict scanning,
- Raw `Nat.ble` / `Nat.beq` in the hot loop (zero `Decidable` typeclass overhead),
- Orientation-reversal symmetry breaking on edge `0` (`revOrientation`),
- ZERO `native_decide`, ZERO `sorry`, ZERO Mathlib (`Init`-only).
-/

namespace GoodnessThreshold

open IteratedMycielskian

/-- Balanced binary tree indexed by LSB-first binary decomposition of `Nat`. -/
inductive BinTree (α : Type) where
  | empty
  | leaf (v : α)
  | node (l r : BinTree α)

/-- Lookup by LSB-first binary path. -/
def BinTree.get? {α : Type} : BinTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, 0 => some v
  | .leaf _, _ => none
  | .node l r, i => if Nat.beq (i % 2) 0 then l.get? (i / 2) else r.get? (i / 2)

/-- Universal Boolean predicate over all leaves of a `BinTree`. -/
def BinTree.all {α : Type} (p : α → Bool) : BinTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.all p && r.all p

theorem BinTree.all_get? {α : Type} {p : α → Bool} {t : BinTree α}
    (hall : t.all p = true) {i : Nat} {v : α} (hget : t.get? i = some v) :
    p v = true := by
  induction t generalizing i with
  | empty => simp [BinTree.get?] at hget
  | leaf w =>
    cases i with
    | zero =>
      simp [BinTree.get?] at hget
      subst hget
      exact hall
    | succ _ => simp [BinTree.get?] at hget
  | node l r ihl ihr =>
    simp only [BinTree.all, Bool.and_eq_true] at hall
    simp only [BinTree.get?] at hget
    by_cases hmod : Nat.beq (i % 2) 0 = true
    · simp only [hmod, ↓reduceIte] at hget
      exact ihl hall.1 hget
    · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at hget
      exact ihr hall.2 hget

/-- Kernel-fast radix trie for partial Boolean edge assignments (`e ≤ 511`). -/
inductive AssignMap where
  | empty
  | node (v : Option Bool) (l r : AssignMap)

def AssignMap.get? : AssignMap → Nat → Option Bool
  | .empty, _ => none
  | .node v l r, i =>
    if Nat.beq i 0 then v
    else if Nat.beq (i % 2) 0 then l.get? (i / 2)
    else r.get? (i / 2)

def AssignMap.set : Nat → AssignMap → Nat → Bool → AssignMap
  | 0, .empty, _, val => .node (some val) .empty .empty
  | 0, .node _ l r, _, val => .node (some val) l r
  | d + 1, .empty, i, val =>
    if Nat.beq i 0 then .node (some val) .empty .empty
    else if Nat.beq (i % 2) 0 then .node none (AssignMap.set d .empty (i / 2) val) .empty
    else .node none .empty (AssignMap.set d .empty (i / 2) val)
  | d + 1, .node v l r, i, val =>
    if Nat.beq i 0 then .node (some val) l r
    else if Nat.beq (i % 2) 0 then .node v (AssignMap.set d l (i / 2) val) r
    else .node v l (AssignMap.set d r (i / 2) val)

private theorem natBeq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact False.elim (h (Nat.beq_eq.mp hb))

private theorem natBeq_false_iff_ne {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro hf heq; subst heq; simp at hf
  · exact natBeq_false_of_ne

theorem AssignMap.get?_set (d : Nat) (m : AssignMap) (e k : Nat) (val : Bool)
    (he : e < 2 ^ d) :
    (AssignMap.set d m e val).get? k = if k = e then some val else m.get? k := by
  induction d generalizing m e k with
  | zero =>
    have he0 : e = 0 := by simp at he; omega
    subst he0
    cases m <;> simp only [AssignMap.set, AssignMap.get?]
    · by_cases hk : k = 0
      · subst hk; simp
      · have hk0 : Nat.beq k 0 = false := natBeq_false_of_ne hk
        simp [hk, hk0]
    · by_cases hk : k = 0
      · subst hk; simp
      · have hk0 : Nat.beq k 0 = false := natBeq_false_of_ne hk
        simp [hk, hk0]
  | succ d ih =>
    have he_half : e / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
      omega
    cases m with
    | empty =>
      simp only [AssignMap.set]
      by_cases he0 : e = 0
      · subst he0
        simp only [Nat.beq_refl, ↓reduceIte, AssignMap.get?]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hk0f : Nat.beq k 0 = false := natBeq_false_of_ne hk0
          simp [hk0, hk0f]
      · have he0f : Nat.beq e 0 = false := natBeq_false_of_ne he0
        simp only [he0f, Bool.false_eq_true, ↓reduceIte]
        by_cases hep : e % 2 = 0
        · have hepf : Nat.beq (e % 2) 0 = true := Nat.beq_eq.mpr hep
          simp only [hepf, ↓reduceIte, AssignMap.get?]
          by_cases hk0 : k = 0
          · subst hk0; simp [Ne.symm he0]
          · have hk0f : Nat.beq k 0 = false := natBeq_false_of_ne hk0
            simp only [hk0f, Bool.false_eq_true, ↓reduceIte]
            by_cases hkp : k % 2 = 0
            · have hkpf : Nat.beq (k % 2) 0 = true := Nat.beq_eq.mpr hkp
              simp only [hkpf, ↓reduceIte]
              rw [ih .empty (e / 2) (k / 2) he_half]
              have hiff : (k / 2 = e / 2) ↔ (k = e) := by omega
              by_cases hke : k = e
              · simp [hke]
              · have hne : k / 2 ≠ e / 2 := fun h => hke (hiff.mp h)
                simp [hke, hne, AssignMap.get?]
            · have hkpf : Nat.beq (k % 2) 0 = false := natBeq_false_of_ne hkp
              have hke : k ≠ e := by omega
              simp [hkpf, hke]
        · have hepf : Nat.beq (e % 2) 0 = false := natBeq_false_of_ne hep
          simp only [hepf, Bool.false_eq_true, ↓reduceIte, AssignMap.get?]
          by_cases hk0 : k = 0
          · subst hk0; simp [Ne.symm he0]
          · have hk0f : Nat.beq k 0 = false := natBeq_false_of_ne hk0
            simp only [hk0f, Bool.false_eq_true, ↓reduceIte]
            by_cases hkp : k % 2 = 0
            · have hkpf : Nat.beq (k % 2) 0 = true := Nat.beq_eq.mpr hkp
              have hke : k ≠ e := by omega
              simp [hkpf, hke]
            · have hkpf : Nat.beq (k % 2) 0 = false := natBeq_false_of_ne hkp
              simp only [hkpf, Bool.false_eq_true, ↓reduceIte]
              rw [ih .empty (e / 2) (k / 2) he_half]
              have hiff : (k / 2 = e / 2) ↔ (k = e) := by omega
              by_cases hke : k = e
              · simp [hke]
              · have hne : k / 2 ≠ e / 2 := fun h => hke (hiff.mp h)
                simp [hke, hne, AssignMap.get?]
    | node v l r =>
      simp only [AssignMap.set]
      by_cases he0 : e = 0
      · subst he0
        simp only [Nat.beq_refl, ↓reduceIte, AssignMap.get?]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hk0f : Nat.beq k 0 = false := natBeq_false_of_ne hk0
          simp [hk0, hk0f]
      · have he0f : Nat.beq e 0 = false := natBeq_false_of_ne he0
        simp only [he0f, Bool.false_eq_true, ↓reduceIte]
        by_cases hep : e % 2 = 0
        · have hepf : Nat.beq (e % 2) 0 = true := Nat.beq_eq.mpr hep
          simp only [hepf, ↓reduceIte, AssignMap.get?]
          by_cases hk0 : k = 0
          · subst hk0; simp [Ne.symm he0]
          · have hk0f : Nat.beq k 0 = false := natBeq_false_of_ne hk0
            simp only [hk0f, Bool.false_eq_true, ↓reduceIte]
            by_cases hkp : k % 2 = 0
            · have hkpf : Nat.beq (k % 2) 0 = true := Nat.beq_eq.mpr hkp
              simp only [hkpf, ↓reduceIte]
              rw [ih l (e / 2) (k / 2) he_half]
              have hiff : (k / 2 = e / 2) ↔ (k = e) := by omega
              by_cases hke : k = e
              · simp [hke]
              · have hne : k / 2 ≠ e / 2 := fun h => hke (hiff.mp h)
                simp [hke, hne]
            · have hkpf : Nat.beq (k % 2) 0 = false := natBeq_false_of_ne hkp
              have hke : k ≠ e := by omega
              simp [hkpf, hke]
        · have hepf : Nat.beq (e % 2) 0 = false := natBeq_false_of_ne hep
          simp only [hepf, Bool.false_eq_true, ↓reduceIte, AssignMap.get?]
          by_cases hk0 : k = 0
          · subst hk0; simp [Ne.symm he0]
          · have hk0f : Nat.beq k 0 = false := natBeq_false_of_ne hk0
            simp only [hk0f, Bool.false_eq_true, ↓reduceIte]
            by_cases hkp : k % 2 = 0
            · have hkpf : Nat.beq (k % 2) 0 = true := Nat.beq_eq.mpr hkp
              have hke : k ≠ e := by omega
              simp [hkpf, hke]
            · have hkpf : Nat.beq (k % 2) 0 = false := natBeq_false_of_ne hkp
              simp only [hkpf, Bool.false_eq_true, ↓reduceIte]
              rw [ih r (e / 2) (k / 2) he_half]
              have hiff : (k / 2 = e / 2) ↔ (k = e) := by omega
              by_cases hke : k = e
              · simp [hke]
              · have hne : k / 2 ≠ e / 2 := fun h => hke (hiff.mp h)
                simp [hke, hne]

/-- Refutation tree AST (matching Rust `RefTree`). -/
inductive RefTree where
  | conflict (ci : Nat)
  | prop (edge : Nat) (val : Bool) (ci : Nat) (next : RefTree)
  | branch (edge : Nat) (left : RefTree) (right : RefTree)

@[inline] def stepDir (am : AssignMap) (ed : Nat × Bool) : Option Bool :=
  match am.get? ed.1 with
  | none => none
  | some b => some (if ed.2 then b else !b)

@[inline] def optBoolEq : Option Bool → Option Bool → Bool
  | some b1, some b2 => b1 == b2
  | _, _ => false

/-- Direct single-pass list scanner for `cyc : List (Nat × Bool)` (zero indexing!). -/
def scanChain (am : AssignMap) (firstDir prevDir : Option Bool) (same : Nat) (allSet : Bool) :
    List (Nat × Bool) → Nat × Bool
  | [] =>
    let same' := if optBoolEq prevDir firstDir then same + 1 else same
    (same', allSet)
  | ed :: rest =>
    let cur := stepDir am ed
    let allSet' := allSet && cur.isSome
    let same' := if optBoolEq prevDir cur then same + 1 else same
    scanChain am firstDir cur same' allSet' rest

def scanCycle (am : AssignMap) : List (Nat × Bool) → Nat × Bool
  | [] => (0, false)
  | ed :: rest =>
    let d0 := stepDir am ed
    scanChain am d0 d0 0 d0.isSome rest

def checkConflictCyc (am : AssignMap) (cyc : List (Nat × Bool)) : Bool :=
  let (same, allSet) := scanCycle am cyc
  Nat.ble 2 same || (allSet && !(Nat.beq same 1))

def checkRefTree (cycles : BinTree (List (Nat × Bool))) (am : AssignMap) : RefTree → Bool
  | .conflict ci =>
    match cycles.get? ci with
    | none => false
    | some cyc => checkConflictCyc am cyc
  | .prop e val ci next =>
    if Nat.ble e 511 then
      match cycles.get? ci with
      | none => false
      | some cyc =>
        if checkConflictCyc (AssignMap.set 9 am e (!val)) cyc then
          checkRefTree cycles (AssignMap.set 9 am e val) next
        else false
    else false
  | .branch e left right =>
    if Nat.ble e 511 then
      checkRefTree cycles (AssignMap.set 9 am e true) left &&
      checkRefTree cycles (AssignMap.set 9 am e false) right
    else false

def edgeEndpoints (edges : BinTree (Nat × Nat)) (ed : Nat × Bool) : Option (Nat × Nat) :=
  match edges.get? ed.1 with
  | none => none
  | some (u, v) => some (if ed.2 then (u, v) else (v, u))

def checkChainValid (edges : BinTree (Nat × Nat)) (firstStart prevEnd : Nat) :
    List (Nat × Bool) → Nat → Bool
  | [], 0 => Nat.beq prevEnd firstStart
  | [], _ + 1 => false
  | _ :: _, 0 => false
  | ed :: rest, rem + 1 =>
    match edgeEndpoints edges ed with
    | some (a, b) => if Nat.beq prevEnd a then checkChainValid edges firstStart b rest rem else false
    | none => false

def checkCycleValid (edges : BinTree (Nat × Nat)) (g : Nat) (cyc : List (Nat × Bool)) : Bool :=
  match g, cyc with
  | g' + 1, ed :: rest =>
    match edgeEndpoints edges ed with
    | some (a, b) => checkChainValid edges a b rest g'
    | none => false
  | _, _ => false

/-! ### Soundness Proofs -/

def revOrientation {V : Type} {G : SimpleGraph V} (D : Orientation G) : Orientation G where
  dir u v := !D.dir u v
  antisymm hadj := by rw [D.antisymm hadj]

theorem transCount_rev {V : Type} {G : SimpleGraph V} {L : Nat} {hL : 0 < L}
    (D : Orientation G) (w : ClosedWalk G L hL) :
    transCount (revOrientation D) w = transCount D w := by
  unfold transCount
  apply countUpTo_congr
  intro i hi
  simp only [hi, dite_true, revOrientation]
  cases D.dir (w.vert ⟨i, hi⟩) (w.vert (nextIdx hL ⟨i, hi⟩)) <;>
  cases D.dir (w.vert (nextIdx hL ⟨i, hi⟩)) (w.vert (nextIdx hL (nextIdx hL ⟨i, hi⟩))) <;>
  rfl

def MapConsistent {V : Type} {G : SimpleGraph V} (decode : Nat → V)
    (edges : BinTree (Nat × Nat)) (D : Orientation G) (am : AssignMap) : Prop :=
  ∀ (e u v : Nat) (b : Bool),
    edges.get? e = some (u, v) → am.get? e = some b → D.dir (decode u) (decode v) = b

theorem mapConsistent_set {V : Type} {G : SimpleGraph V} {decode : Nat → V}
    {edges : BinTree (Nat × Nat)} {D : Orientation G} {am : AssignMap}
    (hcons : MapConsistent decode edges D am)
    (e : Nat) (he511 : e ≤ 511) (val : Bool)
    (he : ∀ u v, edges.get? e = some (u, v) → D.dir (decode u) (decode v) = val) :
    MapConsistent decode edges D (AssignMap.set 9 am e val) := by
  intro k u v b hget hmap
  rw [AssignMap.get?_set 9 am e k val (by omega)] at hmap
  by_cases hke : k = e
  · subst hke
    simp only [↓reduceIte, Option.some.injEq] at hmap
    rw [← hmap]; exact he u v hget
  · simp only [hke, ↓reduceIte] at hmap
    exact hcons k u v b hget hmap

/-- Extract list of consecutive `(start, end)` vertex pairs from `checkChainValid`. -/
private theorem checkChainValid_spec (edges : BinTree (Nat × Nat)) :
    ∀ (rest : List (Nat × Bool)) (rem firstStart prevEnd : Nat),
      checkChainValid edges firstStart prevEnd rest rem = true →
      rest.length = rem ∧
      (∀ i (hi : i < rest.length),
        ∃ a b, edgeEndpoints edges rest[i] = some (a, b) ∧
          (i = 0 → a = prevEnd) ∧
          (∀ (hi1 : i + 1 < rest.length),
            ∃ a' b', edgeEndpoints edges rest[i + 1] = some (a', b') ∧ b = a') ∧
          (i + 1 = rest.length → b = firstStart)) ∧
      (rest = [] → prevEnd = firstStart) := by
  intro rest
  induction rest with
  | nil =>
    intro rem firstStart prevEnd h
    cases rem with
    | zero =>
      simp only [checkChainValid] at h; have h := Nat.beq_eq.mp h
      exact ⟨rfl, fun i hi => by simp at hi, fun _ => h⟩
    | succ _ => simp [checkChainValid] at h
  | cons ed tl ih =>
    intro rem firstStart prevEnd h
    cases rem with
    | zero => simp [checkChainValid] at h
    | succ r =>
      unfold checkChainValid at h
      cases hed : edgeEndpoints edges ed with
      | none => simp [hed] at h
      | some ab =>
        rcases ab with ⟨a, b⟩
        simp only [hed] at h
        by_cases heq : Nat.beq prevEnd a = true
        · simp only [heq, ↓reduceIte] at h
          have hpa : prevEnd = a := Nat.beq_eq.mp heq
          obtain ⟨hlen, hspec, hnil⟩ := ih r firstStart b h
          refine ⟨by simp [hlen], ?_, fun h0 => by cases h0⟩
          intro i hi
          cases i with
          | zero =>
            refine ⟨a, b, hed, fun _ => hpa.symm, ?_, ?_⟩
            · intro hi1
              have h0lt : 0 < tl.length := by simp at hi1; omega
              obtain ⟨a', b', htl0, ha'b, _, _⟩ := hspec 0 h0lt
              exact ⟨a', b', htl0, (ha'b rfl).symm⟩
            · intro hlast
              have htl_nil : tl = [] := by
                cases tl with
                | nil => rfl
                | cons _ _ => simp at hlast
              exact hnil htl_nil
          | succ j =>
            have hjlt : j < tl.length := by simp at hi; omega
            obtain ⟨aj, bj, htlj, _, hnext, hend⟩ := hspec j hjlt
            refine ⟨aj, bj, htlj, fun h0 => by omega, ?_, ?_⟩
            · intro hi1
              have hj1 : j + 1 < tl.length := by simp at hi1; omega
              exact hnext hj1
            · intro hlast
              have : j + 1 = tl.length := by simp at hlast; omega
              exact hend this
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h

theorem buildWalkOfValidCycle {V : Type} {G : SimpleGraph V} (decode : Nat → V)
    (edges : BinTree (Nat × Nat))
    (hedges : ∀ e u v, edges.get? e = some (u, v) → G.adj (decode u) (decode v))
    (g : Nat) (hg : 0 < g) (cyc : List (Nat × Bool))
    (hvalid : checkCycleValid edges g cyc = true) :
    cyc.length = g ∧
    ∃ w : ClosedWalk G g hg,
      ∀ (i : Fin g) (hi : i.val < cyc.length),
        ∃ u v, edges.get? cyc[i.val].1 = some (u, v) ∧
          (cyc[i.val].2 = true → w.vert i = decode u ∧ w.vert (nextIdx hg i) = decode v) ∧
          (cyc[i.val].2 = false → w.vert i = decode v ∧ w.vert (nextIdx hg i) = decode u) := by
  cases g with
  | zero => omega
  | succ g' =>
    cases cyc with
    | nil => simp [checkCycleValid] at hvalid
    | cons ed0 rest =>
      unfold checkCycleValid at hvalid
      cases hed0 : edgeEndpoints edges ed0 with
      | none => simp [hed0] at hvalid
      | some ab0 =>
        rcases ab0 with ⟨a0, b0⟩
        simp only [hed0] at hvalid
        obtain ⟨hlen, hspec, hnil⟩ := checkChainValid_spec edges rest g' a0 b0 hvalid
        have hcycled : (ed0 :: rest).length = g' + 1 := by simp [hlen]
        refine ⟨hcycled, ?_⟩
        let getCyc : Fin (g' + 1) → Nat × Bool := fun i =>
          (ed0 :: rest)[i.val]'(by have := i.isLt; omega)
        -- Every position `i : Fin (g' + 1)` has endpoints `(a_i, b_i)` with `b_i = a_{next i}`
        have hends : ∀ i : Fin (g' + 1),
            ∃ a b, edgeEndpoints edges (getCyc i) = some (a, b) := by
          intro ⟨iv, hiv⟩
          cases iv with
          | zero => exact ⟨a0, b0, by simpa [getCyc] using hed0⟩
          | succ j =>
            have hj : j < rest.length := by omega
            obtain ⟨aj, bj, htlj, _, _, _⟩ := hspec j hj
            exact ⟨aj, bj, by simpa [getCyc] using htlj⟩
        let vNat : Fin (g' + 1) → Nat := fun i => (hends i).choose
        have hvSpec : ∀ i : Fin (g' + 1),
            ∃ b, edgeEndpoints edges (getCyc i) = some (vNat i, b) :=
          fun i => (hends i).choose_spec
        have hconn : ∀ i : Fin (g' + 1),
            edgeEndpoints edges (getCyc i) =
            some (vNat i, vNat (nextIdx hg i)) := by
          intro i
          rcases hvSpec i with ⟨bi, hbi⟩
          rcases hvSpec (nextIdx hg i) with ⟨bn, hbn⟩
          rcases i with ⟨iv, hiv⟩
          cases iv with
          | zero =>
            simp only [getCyc, List.getElem_cons_zero] at hbi
            rw [hed0] at hbi; injection hbi with hp; injection hp with ha0 hb0
            by_cases hgt : 1 < g' + 1
            · have hnx : (nextIdx hg ⟨0, hiv⟩).val = 1 := by
                simp only [nextIdx]; rw [Nat.mod_eq_of_lt hgt]
              have h0lt : 0 < rest.length := by omega
              obtain ⟨a1, b1, htl0, ha1b, _, _⟩ := hspec 0 h0lt
              have hbn' : edgeEndpoints edges rest[0] = some (vNat (nextIdx hg ⟨0, hiv⟩), bn) := by
                simp only [getCyc] at hbn
                have hidx : (ed0 :: rest)[(nextIdx hg ⟨0, hiv⟩).val]'(by have := (nextIdx hg ⟨0, hiv⟩).isLt; omega) = rest[0] := by
                  have hnx' : (nextIdx hg (0 : Fin (g' + 1))).val = 1 := hnx
                  simp [hnx']
                rwa [hidx] at hbn
              rw [htl0] at hbn'; injection hbn' with hp1; injection hp1 with ha1 _
              simp only [getCyc, List.getElem_cons_zero, hed0, ha0]
              rw [← ha1b rfl, ha1]
            · have hg0 : g' = 0 := by omega
              have hnx : nextIdx hg ⟨0, hiv⟩ = ⟨0, hiv⟩ := by
                apply Fin.ext; simp [nextIdx, hg0]
              have hrest_nil : rest = [] := by
                cases rest with
                | nil => rfl
                | cons _ _ => simp [hg0] at hlen
              have hba0 : b0 = a0 := hnil hrest_nil
              rw [hnx]
              simp only [getCyc, List.getElem_cons_zero, hed0, ha0, hba0]
          | succ j =>
            have hj : j < rest.length := by omega
            obtain ⟨aj, bj, htlj, _, hnext, hend⟩ := hspec j hj
            have hbi' : edgeEndpoints edges rest[j] = some (vNat ⟨j + 1, hiv⟩, bi) := by
              simpa [getCyc] using hbi
            rw [htlj] at hbi'; injection hbi' with hp; injection hp with haj hbj
            by_cases hlast : j + 1 < rest.length
            · have hnx : (nextIdx hg ⟨j + 1, hiv⟩).val = j + 2 := by
                simp only [nextIdx]
                exact Nat.mod_eq_of_lt (by omega)
              obtain ⟨aj1, bj1, htlj1, hbjeq⟩ := hnext hlast
              have hbn' : edgeEndpoints edges rest[j + 1] = some (vNat (nextIdx hg ⟨j + 1, hiv⟩), bn) := by
                simpa [getCyc, hnx] using hbn
              rw [htlj1] at hbn'; injection hbn' with hp1; injection hp1 with haj1 _
              have heq_cur : edgeEndpoints edges (getCyc ⟨j + 1, hiv⟩) = some (aj, bj) := by
                simpa [getCyc] using htlj
              rw [heq_cur, haj, hbjeq, haj1]
            · have hjeq : j + 1 = rest.length := by omega
              have hnx : nextIdx hg ⟨j + 1, hiv⟩ = ⟨0, hg⟩ := by
                apply Fin.ext; simp only [nextIdx]
                have : j + 1 + 1 = g' + 1 := by omega
                rw [this, Nat.mod_self]
              have hbn0 : edgeEndpoints edges ed0 = some (vNat (nextIdx hg ⟨j + 1, hiv⟩), bn) := by
                simpa [getCyc, hnx] using hbn
              rw [hed0] at hbn0; injection hbn0 with hp0; injection hp0 with ha0' _
              have hbj_a0 : bj = a0 := hend hjeq
              have heq_cur : edgeEndpoints edges (getCyc ⟨j + 1, hiv⟩) = some (aj, bj) := by
                simpa [getCyc] using htlj
              rw [heq_cur, haj, hbj_a0, ha0']
        let w : ClosedWalk G (g' + 1) hg := {
          vert := fun i => decode (vNat i)
          step := fun i => by
            have hc := hconn i
            unfold edgeEndpoints at hc
            cases hge : edges.get? (getCyc i).1 with
            | none => simp [hge] at hc
            | some uv =>
              rcases uv with ⟨u, v⟩
              simp only [hge] at hc
              injection hc with hp
              have hadj := hedges _ u v hge
              cases hd : (getCyc i).2
              · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hp
                injection hp with h1 h2
                rw [← h1, ← h2]; exact G.symm hadj
              · simp only [hd, ↓reduceIte] at hp
                injection hp with h1 h2
                rw [← h1, ← h2]; exact hadj
        }
        refine ⟨w, fun i hi => ?_⟩
        have hc := hconn i
        unfold edgeEndpoints at hc
        cases hge : edges.get? (getCyc i).1 with
        | none => simp [hge] at hc
        | some uv =>
          rcases uv with ⟨u, v⟩
          simp only [hge] at hc
          injection hc with hp
          refine ⟨u, v, rfl, ?_, ?_⟩
          · intro hd
            have hd' : (getCyc i).2 = true := hd
            simp only [hd', ↓reduceIte] at hp
            injection hp with h1 h2
            exact ⟨congrArg decode h1.symm, congrArg decode h2.symm⟩
          · intro hd
            have hd' : (getCyc i).2 = false := hd
            simp only [hd', Bool.false_eq_true, ↓reduceIte] at hp
            injection hp with h1 h2
            exact ⟨congrArg decode h1.symm, congrArg decode h2.symm⟩

private theorem stepDir_eq_dir {V : Type} {G : SimpleGraph V} {decode : Nat → V}
    {edges : BinTree (Nat × Nat)} {D : Orientation G} {am : AssignMap}
    (hedges : ∀ e u v, edges.get? e = some (u, v) → G.adj (decode u) (decode v))
    (hcons : MapConsistent decode edges D am)
    {g : Nat} {hg : 0 < g} (w : ClosedWalk G g hg)
    (cyc : List (Nat × Bool)) (i : Fin g) (hi : i.val < cyc.length)
    (hw_i : ∃ u v, edges.get? cyc[i.val].1 = some (u, v) ∧
      (cyc[i.val].2 = true → w.vert i = decode u ∧ w.vert (nextIdx hg i) = decode v) ∧
      (cyc[i.val].2 = false → w.vert i = decode v ∧ w.vert (nextIdx hg i) = decode u))
    {b : Bool} (hs : stepDir am cyc[i.val] = some b) :
    D.dir (w.vert i) (w.vert (nextIdx hg i)) = b := by
  rcases hw_i with ⟨u, v, hget, htr, hfl⟩
  have hadj := hedges _ u v hget
  unfold stepDir at hs
  cases hgm : am.get? cyc[i.val].1 with
  | none => simp [hgm] at hs
  | some val =>
    simp only [hgm, Option.some.injEq] at hs
    have hdir := hcons _ u v val hget hgm
    cases hd : cyc[i.val].2
    · rcases hfl hd with ⟨hw1, hw2⟩
      rw [hw1, hw2, D.antisymm (G.symm hadj), hdir]
      cases val <;> cases b <;> simp_all
    · rcases htr hd with ⟨hw1, hw2⟩
      rw [hw1, hw2, hdir]
      cases val <;> cases b <;> simp_all

private theorem countUpTo_ge_of_imp (n : Nat) (p q : Nat → Bool)
    (himp : ∀ i, i < n → p i = true → q i = true) :
    countUpTo n p ≤ countUpTo n q := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [countUpTo]
    have h1 := ih (fun i hi => himp i (by omega))
    by_cases hp : p k = true
    · have hq := himp k (by omega) hp
      simp only [hp, hq, ↓reduceIte]; omega
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]; split <;> omega

private def listPairSame (am : AssignMap) (cyc : List (Nat × Bool)) (i : Nat) : Bool :=
  if h : i < cyc.length then
    let nxt := if i + 1 < cyc.length then i + 1 else 0
    have hnxt : nxt < cyc.length := by
      dsimp only [nxt]; split <;> omega
    optBoolEq (stepDir am cyc[i]) (stepDir am cyc[nxt])
  else false

private theorem scanChain_spec (am : AssignMap) (cyc : List (Nat × Bool)) (hpos : 0 < cyc.length) :
    ∀ (rest : List (Nat × Bool)) (k : Nat) (hk : k < cyc.length) (same : Nat) (allSet : Bool),
      cyc.drop (k + 1) = rest →
      let res := scanChain am (stepDir am cyc[0]) (stepDir am cyc[k]) same allSet rest
      res.1 + countUpTo k (listPairSame am cyc) = same + countUpTo cyc.length (listPairSame am cyc) ∧
      (res.2 = true → allSet = true ∧ ∀ j (hj : j < cyc.length), k < j → (stepDir am cyc[j]).isSome = true) := by
  intro rest
  induction rest with
  | nil =>
    intro k hk same allSet hdrop
    have hklast : k + 1 = cyc.length := by
      have hlen := congrArg List.length hdrop
      simp at hlen; omega
    dsimp only; unfold scanChain
    have hlps : listPairSame am cyc k = optBoolEq (stepDir am cyc[k]) (stepDir am cyc[0]) := by
      unfold listPairSame
      simp only [hk, ↓reduceDIte, show ¬ (k + 1 < cyc.length) by omega, ↓reduceIte]
    have hcnt : countUpTo cyc.length (listPairSame am cyc) =
        countUpTo k (listPairSame am cyc) + if listPairSame am cyc k then 1 else 0 := by
      rw [← hklast]; rfl
    rw [hcnt, hlps]
    refine ⟨by cases optBoolEq (stepDir am cyc[k]) (stepDir am cyc[0]) <;> simp <;> omega, fun h => ⟨h, fun j hj hkj => by omega⟩⟩
  | cons ed tl ih =>
    intro k hk same allSet hdrop
    have hk1 : k + 1 < cyc.length := by
      have hlen := congrArg List.length hdrop
      simp at hlen; omega
    have hed : ed = cyc[k + 1] := by
      have h0 : (cyc.drop (k + 1))[0]'(by rw [hdrop]; simp) = ed := by simp [hdrop]
      simpa using h0.symm
    have hdrop2 : cyc.drop (k + 2) = tl := by
      have := congrArg List.tail hdrop
      simpa [List.tail_drop] using this
    dsimp only; unfold scanChain
    rw [hed]
    let cur := stepDir am cyc[k + 1]
    let allSet' := allSet && cur.isSome
    let same' := if optBoolEq (stepDir am cyc[k]) cur then same + 1 else same
    have hrec := ih (k + 1) hk1 same' allSet' hdrop2
    have hlps : listPairSame am cyc k = optBoolEq (stepDir am cyc[k]) cur := by
      unfold listPairSame
      simp only [hk, hk1, ↓reduceDIte, ↓reduceIte]; rfl
    have hcnt : countUpTo (k + 1) (listPairSame am cyc) =
        countUpTo k (listPairSame am cyc) + if listPairSame am cyc k then 1 else 0 := rfl
    have hinc : same' = same + if listPairSame am cyc k then 1 else 0 := by
      rw [hlps]; dsimp only [same']; split <;> omega
    have hrec1 : (scanChain am (stepDir am cyc[0]) cur same' allSet' tl).1 +
        countUpTo (k + 1) (listPairSame am cyc) =
        same' + countUpTo cyc.length (listPairSame am cyc) := hrec.1
    refine ⟨by change (scanChain am (stepDir am cyc[0]) cur same' allSet' tl).1 +
               countUpTo k (listPairSame am cyc) =
               same + countUpTo cyc.length (listPairSame am cyc); omega, ?_⟩
    intro htrue
    have ⟨ha', hall⟩ := hrec.2 htrue
    simp only [allSet', Bool.and_eq_true] at ha'
    refine ⟨ha'.1, fun j hj hkj => ?_⟩
    by_cases hjeq : j = k + 1
    · subst hjeq; exact ha'.2
    · exact hall j hj (by omega)

theorem checkConflictCyc_sound {V : Type} {G : SimpleGraph V} {decode : Nat → V}
    {edges : BinTree (Nat × Nat)}
    (hedges : ∀ e u v, edges.get? e = some (u, v) → G.adj (decode u) (decode v))
    {g : Nat} (hg : 0 < g)
    {D : Orientation G} (hgood : ∀ w : ClosedWalk G g hg, IsAlternating D w)
    {am : AssignMap} (hcons : MapConsistent decode edges D am)
    {cyc : List (Nat × Bool)} (hvalid : checkCycleValid edges g cyc = true)
    (hconf : checkConflictCyc am cyc = true) : False := by
  obtain ⟨hsz, w, hw⟩ := buildWalkOfValidCycle decode edges hedges g hg cyc hvalid
  have halt : transCount D w = 1 := hgood w
  cases cyc with
  | nil => simp at hsz; omega
  | cons ed0 rest =>
    have hpos : 0 < (ed0 :: rest).length := by simp
    have hscan := scanChain_spec am (ed0 :: rest) hpos rest 0 hpos 0 (stepDir am ed0).isSome rfl
    have hsame_eq : (scanCycle am (ed0 :: rest)).1 = countUpTo g (listPairSame am (ed0 :: rest)) := by
      have h1 : (scanCycle am (ed0 :: rest)).1 + 0 = 0 + countUpTo (ed0 :: rest).length (listPairSame am (ed0 :: rest)) := hscan.1
      rw [hsz] at h1; omega
    have hnxt : ∀ (i : Nat) (hi : i < g), (if i + 1 < g then i + 1 else 0) = (nextIdx hg ⟨i, hi⟩).val := by
      intro i hi; simp only [nextIdx]
      by_cases hlt : i + 1 < g
      · simp [hlt, Nat.mod_eq_of_lt hlt]
      · have : i + 1 = g := by omega
        simp [this]
    have himp : ∀ i, i < g → listPairSame am (ed0 :: rest) i = true →
        (if h : i < g then
          D.dir (w.vert ⟨i, h⟩) (w.vert (nextIdx hg ⟨i, h⟩)) ==
          D.dir (w.vert (nextIdx hg ⟨i, h⟩)) (w.vert (nextIdx hg (nextIdx hg ⟨i, h⟩)))
         else false) = true := by
      intro i hi hlps
      simp only [hi, ↓reduceDIte]
      unfold listPairSame at hlps
      have hilt : i < (ed0 :: rest).length := by omega
      simp only [hilt, ↓reduceDIte] at hlps
      have hnx_val : (if i + 1 < (ed0 :: rest).length then i + 1 else 0) = (nextIdx hg ⟨i, hi⟩).val := by
        rw [hsz]; exact hnxt i hi
      have hnx_lt : (nextIdx hg ⟨i, hi⟩).val < (ed0 :: rest).length := by
        rw [hsz]; exact (nextIdx hg ⟨i, hi⟩).isLt
      simp only [hnx_val] at hlps
      cases hs1 : stepDir am (ed0 :: rest)[i] with
      | none => simp [hs1, optBoolEq] at hlps
      | some b1 =>
        cases hs2 : stepDir am (ed0 :: rest)[(nextIdx hg ⟨i, hi⟩).val] with
        | none => simp [hs1, hs2, optBoolEq] at hlps
        | some b2 =>
          simp only [hs1, hs2, optBoolEq] at hlps
          have hd1 := stepDir_eq_dir hedges hcons w (ed0 :: rest) ⟨i, hi⟩ hilt (hw ⟨i, hi⟩ hilt) hs1
          have hd2 := stepDir_eq_dir hedges hcons w (ed0 :: rest) (nextIdx hg ⟨i, hi⟩) hnx_lt (hw (nextIdx hg ⟨i, hi⟩) hnx_lt) hs2
          rw [hd1, hd2]; exact hlps
    have hle : (scanCycle am (ed0 :: rest)).1 ≤ transCount D w := by
      rw [hsame_eq]; exact countUpTo_ge_of_imp g _ _ himp
    unfold checkConflictCyc at hconf
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, natBeq_false_iff_ne] at hconf
    rcases hconf with hge2 | ⟨hall, hne1⟩
    · omega
    · have ⟨h0some, hrestsome⟩ := hscan.2 hall
      have heq_cnt : (scanCycle am (ed0 :: rest)).1 = transCount D w := by
        rw [hsame_eq]
        unfold transCount
        apply countUpTo_congr
        intro i hi
        simp only [hi, ↓reduceDIte]
        have hilt : i < (ed0 :: rest).length := by omega
        have hnx_lt : (nextIdx hg ⟨i, hi⟩).val < (ed0 :: rest).length := by
          rw [hsz]; exact (nextIdx hg ⟨i, hi⟩).isLt
        have hall_any : ∀ j (hj : j < (ed0 :: rest).length), (stepDir am (ed0 :: rest)[j]).isSome = true := by
          intro j hj
          cases j with
          | zero => exact h0some
          | succ m => exact hrestsome (m + 1) hj (by omega)
        have hs1_some := hall_any i hilt
        have hs2_some := hall_any (nextIdx hg ⟨i, hi⟩).val hnx_lt
        cases hs1 : stepDir am (ed0 :: rest)[i] with
        | none => simp [hs1] at hs1_some
        | some b1 =>
          cases hs2 : stepDir am (ed0 :: rest)[(nextIdx hg ⟨i, hi⟩).val] with
          | none => simp [hs2] at hs2_some
          | some b2 =>
            have hd1 := stepDir_eq_dir hedges hcons w (ed0 :: rest) ⟨i, hi⟩ hilt (hw ⟨i, hi⟩ hilt) hs1
            have hd2 := stepDir_eq_dir hedges hcons w (ed0 :: rest) (nextIdx hg ⟨i, hi⟩) hnx_lt (hw (nextIdx hg ⟨i, hi⟩) hnx_lt) hs2
            unfold listPairSame
            simp only [hilt, ↓reduceDIte]
            have hnx_val : (if i + 1 < (ed0 :: rest).length then i + 1 else 0) = (nextIdx hg ⟨i, hi⟩).val := by
              rw [hsz]; exact hnxt i hi
            simp only [hnx_val, hs1, hs2, hd1, hd2]; rfl
      omega

theorem checkRefTree_sound {V : Type} {G : SimpleGraph V} {decode : Nat → V}
    {edges : BinTree (Nat × Nat)} {cycles : BinTree (List (Nat × Bool))}
    (hedges : ∀ e u v, edges.get? e = some (u, v) → G.adj (decode u) (decode v))
    {g : Nat} (hg : 0 < g)
    (hcycles : ∀ ci cyc, cycles.get? ci = some cyc → checkCycleValid edges g cyc = true)
    {D : Orientation G} (hgood : ∀ w : ClosedWalk G g hg, IsAlternating D w)
    (tree : RefTree) :
    ∀ (am : AssignMap),
      MapConsistent decode edges D am →
      checkRefTree cycles am tree = true →
      False := by
  induction tree with
  | conflict ci =>
    intro am hcons hchk
    unfold checkRefTree at hchk
    cases hgc : cycles.get? ci with
    | none => simp [hgc] at hchk
    | some cyc =>
      simp only [hgc] at hchk
      exact checkConflictCyc_sound hedges hg hgood hcons (hcycles ci cyc hgc) hchk
  | prop e val ci next ih =>
    intro am hcons hchk
    unfold checkRefTree at hchk
    by_cases he511 : Nat.ble e 511 = true
    · have he_le : e ≤ 511 := Nat.ble_eq.mp he511
      simp only [he511, ↓reduceIte] at hchk
      cases hgc : cycles.get? ci with
      | none => simp [hgc] at hchk
      | some cyc =>
        simp only [hgc] at hchk
        by_cases hopp : checkConflictCyc (AssignMap.set 9 am e (!val)) cyc = true
        · simp only [hopp, ↓reduceIte] at hchk
          cases hge : edges.get? e with
          | none =>
            have hcons' := mapConsistent_set hcons e he_le val (fun u v h => by rw [hge] at h; cases h)
            exact ih _ hcons' hchk
          | some uv =>
            rcases uv with ⟨u, v⟩
            by_cases hd : D.dir (decode u) (decode v) = val
            · have hcons' := mapConsistent_set hcons e he_le val (fun u' v' h => by
                rw [hge] at h; injection h with hp; injection hp with hu hv; subst hu; subst hv; exact hd)
              exact ih _ hcons' hchk
            · have hd_opp : D.dir (decode u) (decode v) = !val := by
                cases h1 : D.dir (decode u) (decode v) <;> cases val <;> simp_all
              have hcons_opp := mapConsistent_set hcons e he_le (!val) (fun u' v' h => by
                rw [hge] at h; injection h with hp; injection hp with hu hv; subst hu; subst hv; exact hd_opp)
              exact checkConflictCyc_sound hedges hg hgood hcons_opp (hcycles ci cyc hgc) hopp
        · simp only [hopp, Bool.false_eq_true, ↓reduceIte] at hchk
    · simp only [he511, Bool.false_eq_true, ↓reduceIte] at hchk
  | branch e left right ihl ihr =>
    intro am hcons hchk
    unfold checkRefTree at hchk
    by_cases he511 : Nat.ble e 511 = true
    · have he_le : e ≤ 511 := Nat.ble_eq.mp he511
      simp only [he511, ↓reduceIte, Bool.and_eq_true] at hchk
      cases hge : edges.get? e with
      | none =>
        have hconsL := mapConsistent_set hcons e he_le true (fun u v h => by rw [hge] at h; cases h)
        exact ihl _ hconsL hchk.1
      | some uv =>
        rcases uv with ⟨u, v⟩
        cases hd : D.dir (decode u) (decode v)
        · have hconsR := mapConsistent_set hcons e he_le false (fun u' v' h => by
            rw [hge] at h; injection h with hp; injection hp with hu hv; subst hu; subst hv; exact hd)
          exact ihr _ hconsR hchk.2
        · have hconsL := mapConsistent_set hcons e he_le true (fun u' v' h => by
            rw [hge] at h; injection h with hp; injection hp with hu hv; subst hu; subst hv; exact hd)
          exact ihl _ hconsL hchk.1
    · simp only [he511, Bool.false_eq_true, ↓reduceIte] at hchk

def rootAssignMap : AssignMap := .node (some true) .empty .empty

theorem refTree_proves_not_good {V : Type} {G : SimpleGraph V} (decode : Nat → V)
    (edges : BinTree (Nat × Nat)) (cycles : BinTree (List (Nat × Bool)))
    (g : Nat) (hg : 0 < g) (tree : RefTree)
    (hedges : ∀ e u v, edges.get? e = some (u, v) → G.adj (decode u) (decode v))
    (hcycles : cycles.all (checkCycleValid edges g) = true)
    (htree : checkRefTree cycles rootAssignMap tree = true) :
    ¬ IsGoodAt G g hg := by
  intro ⟨D, hgood⟩
  have hcyc_spec : ∀ ci cyc, cycles.get? ci = some cyc → checkCycleValid edges g cyc = true :=
    fun _ _ hget => BinTree.all_get? hcycles hget
  have hcons_base : ∀ (D' : Orientation G),
      (∀ u v, edges.get? 0 = some (u, v) → D'.dir (decode u) (decode v) = true) →
      MapConsistent decode edges D' rootAssignMap := by
    intro D' h0 k u v b hget hmap
    cases k with
    | zero =>
      simp only [rootAssignMap, AssignMap.get?, Nat.beq_refl, ↓reduceIte, Option.some.injEq] at hmap
      rw [← hmap]; exact h0 u v hget
    | succ m =>
      simp only [rootAssignMap, AssignMap.get?] at hmap
      have hnz : Nat.beq (m + 1) 0 = false := rfl
      simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hmap
      split at hmap <;> simp at hmap
  cases h0 : edges.get? 0 with
  | none =>
    exact checkRefTree_sound hedges hg hcyc_spec hgood tree rootAssignMap
      (hcons_base D (fun u v h => by rw [h0] at h; cases h)) htree
  | some uv =>
    rcases uv with ⟨u, v⟩
    cases hd : D.dir (decode u) (decode v)
    · have hgood_rev : ∀ w : ClosedWalk G g hg, IsAlternating (revOrientation D) w := by
        intro w; unfold IsAlternating; rw [transCount_rev]; exact hgood w
      have h0_rev : ∀ u' v', edges.get? 0 = some (u', v') →
          (revOrientation D).dir (decode u') (decode v') = true := by
        intro u' v' h
        rw [h0] at h; injection h with hp; injection hp with hu hv; subst hu; subst hv
        simp [revOrientation, hd]
      exact checkRefTree_sound hedges hg hcyc_spec hgood_rev tree rootAssignMap
        (hcons_base (revOrientation D) h0_rev) htree
    · have h0_ok : ∀ u' v', edges.get? 0 = some (u', v') → D.dir (decode u') (decode v') = true := by
        intro u' v' h
        rw [h0] at h; injection h with hp; injection hp with hu hv; subst hu; subst hv
        exact hd
      exact checkRefTree_sound hedges hg hcyc_spec hgood tree rootAssignMap
        (hcons_base D h0_ok) htree

end GoodnessThreshold
