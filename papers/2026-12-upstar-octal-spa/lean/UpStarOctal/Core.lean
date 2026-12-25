namespace UpStarOctal

/-- The four normal-play combinatorial game outcome classes. -/
inductive Outcome where
  | L : Outcome
  | R : Outcome
  | N : Outcome
  | P : Outcome
deriving DecidableEq, Repr

/-- Two-digit octal ruleset `0.d1 d2`. -/
structure OctalRules where
  d1 : Nat
  d2 : Nat
deriving DecidableEq, Repr

def OctalRules.bit0 (d : Nat) : Bool := (d &&& 1) != 0
def OctalRules.bit1 (d : Nat) : Bool := (d &&& 2) != 0
def OctalRules.bit2 (d : Nat) : Bool := (d &&& 4) != 0

/-- A normal-play partizan two-digit octal game. -/
structure PartizanGame where
  left  : OctalRules
  right : OctalRules
deriving DecidableEq, Repr

/-- Total token count across a list (multiset) of heap sizes. -/
def totalTokens : List Nat → Nat
  | [] => 0
  | h :: hs => h + totalTokens hs

theorem totalTokens_nil : totalTokens [] = 0 := rfl

theorem totalTokens_cons (h : Nat) (hs : List Nat) :
    totalTokens (h :: hs) = h + totalTokens hs := rfl

theorem totalTokens_append (xs ys : List Nat) :
    totalTokens (xs ++ ys) = totalTokens xs + totalTokens ys := by
  induction xs with
  | nil => simp [totalTokens]
  | cons x xs ih =>
    simp [totalTokens, ih, Nat.add_assoc]

/-- Predicate asserting all heaps in a position are strictly positive. -/
def AllPos (M : List Nat) : Prop := ∀ h ∈ M, h ≥ 1

theorem allPos_nil : AllPos [] := by
  intro h hh
  cases hh

theorem allPos_cons {h : Nat} {hs : List Nat} :
    AllPos (h :: hs) ↔ h ≥ 1 ∧ AllPos hs := by
  constructor
  · intro hp
    exact ⟨hp h (List.Mem.head hs), fun x hx => hp x (List.Mem.tail h hx)⟩
  · intro ⟨hh, hhs⟩ x hx
    cases hx with
    | head => exact hh
    | tail _ ht => exact hhs x ht

theorem allPos_append {xs ys : List Nat} :
    AllPos (xs ++ ys) ↔ AllPos xs ∧ AllPos ys := by
  constructor
  · intro hp
    exact ⟨fun x hx => hp x (List.mem_append_left ys hx),
           fun y hy => hp y (List.mem_append_right xs hy)⟩
  · intro ⟨hxs, hys⟩ z hz
    cases List.mem_append.mp hz with
    | inl h => exact hxs z h
    | inr h => exact hys z h

/-- Legal single-heap move in a two-digit octal game `0.d1 d2`. -/
inductive OctalMove (r : OctalRules) : Nat → List Nat → Prop where
  | take1_0 :
      OctalRules.bit0 r.d1 = true →
      OctalMove r 1 []
  | take1_1 (h : Nat) :
      OctalRules.bit1 r.d1 = true →
      h ≥ 2 →
      OctalMove r h [h - 1]
  | take1_2 (h a b : Nat) :
      OctalRules.bit2 r.d1 = true →
      a ≥ 1 → b ≥ 1 →
      a + b + 1 = h →
      OctalMove r h [a, b]
  | take2_0 :
      OctalRules.bit0 r.d2 = true →
      OctalMove r 2 []
  | take2_1 (h : Nat) :
      OctalRules.bit1 r.d2 = true →
      h ≥ 3 →
      OctalMove r h [h - 2]
  | take2_2 (h a b : Nat) :
      OctalRules.bit2 r.d2 = true →
      a ≥ 1 → b ≥ 1 →
      a + b + 2 = h →
      OctalMove r h [a, b]

/-- Every legal single-heap move starts from a positive heap. -/
theorem octalMove_src_pos {r : OctalRules} {h : Nat} {nh : List Nat}
    (hm : OctalMove r h nh) : h ≥ 1 := by
  cases hm <;> omega

/-- Every legal single-heap move leaves only positive heaps. -/
theorem octalMove_dst_pos {r : OctalRules} {h : Nat} {nh : List Nat}
    (hm : OctalMove r h nh) : AllPos nh := by
  cases hm with
  | take1_0 _ => exact allPos_nil
  | take1_1 _ _ hh =>
    intro x hx
    cases hx with
    | head => omega
    | tail _ ht => cases ht
  | take1_2 _ _ _ _ ha hb _ =>
    intro x hx
    cases hx with
    | head => exact ha
    | tail _ ht =>
      cases ht with
      | head => exact hb
      | tail _ ht2 => cases ht2
  | take2_0 _ => exact allPos_nil
  | take2_1 _ _ hh =>
    intro x hx
    cases hx with
    | head => omega
    | tail _ ht => cases ht
  | take2_2 _ _ _ _ ha hb _ =>
    intro x hx
    cases hx with
    | head => exact ha
    | tail _ ht =>
      cases ht with
      | head => exact hb
      | tail _ ht2 => cases ht2

/-- Every legal single-heap move strictly decreases total tokens. -/
theorem octalMove_decreases {r : OctalRules} {h : Nat} {nh : List Nat}
    (hm : OctalMove r h nh) : totalTokens nh < h := by
  cases hm <;> simp [totalTokens] <;> omega

/-- Single-move relation on a position (list of heap sizes), replacing one heap `h`
    with `nh` according to `OctalMove r h nh` and preserving all other heaps. -/
inductive Move (r : OctalRules) : List Nat → List Nat → Prop where
  | mk (pre post : List Nat) (h : Nat) (nh : List Nat) :
      OctalMove r h nh →
      Move r (pre ++ h :: post) (pre ++ nh ++ post)

/-- Left move relation in partizan octal game `G`. -/
abbrev MoveL (G : PartizanGame) : List Nat → List Nat → Prop := Move G.left

/-- Right move relation in partizan octal game `G`. -/
abbrev MoveR (G : PartizanGame) : List Nat → List Nat → Prop := Move G.right

theorem move_allPos {r : OctalRules} {M M' : List Nat}
    (hp : AllPos M) (hm : Move r M M') : AllPos M' := by
  cases hm with
  | mk pre post h nh hmv =>
    rw [allPos_append, allPos_cons] at hp
    rw [allPos_append, allPos_append]
    exact ⟨⟨hp.1, octalMove_dst_pos hmv⟩, hp.2.2⟩

/-- Every legal position move strictly decreases total tokens. -/
theorem move_decreases {r : OctalRules} {M M' : List Nat}
    (hm : Move r M M') : totalTokens M' < totalTokens M := by
  cases hm with
  | mk pre post h nh hmv =>
    have hd := octalMove_decreases hmv
    simp [totalTokens_append, totalTokens_cons]
    omega

/-- Helper: prepend a heap to a move. -/
theorem move_cons {r : OctalRules} {x : Nat} {M M' : List Nat}
    (hm : Move r M M') : Move r (x :: M) (x :: M') := by
  cases hm with
  | mk pre post h nh hmv =>
    have := Move.mk (x :: pre) post h nh hmv
    simpa [List.cons_append] using this

/-- Helper: move directly at the head heap. -/
theorem move_head {r : OctalRules} {h : Nat} {nh post : List Nat}
    (hmv : OctalMove r h nh) : Move r (h :: post) (nh ++ post) := by
  have := Move.mk [] post h nh hmv
  simpa [List.nil_append] using this

/-- Helper: split a list around a member `h`. -/
theorem exists_split_of_mem {α : Type} {M : List α} {h : α} (hm : h ∈ M) :
    ∃ pre post, M = pre ++ h :: post := by
  induction M with
  | nil => cases hm
  | cons x xs ih =>
    cases hm with
    | head => exact ⟨[], xs, rfl⟩
    | tail _ ht =>
      rcases ih ht with ⟨pre, post, heq⟩
      exact ⟨x :: pre, post, by simp [heq]⟩

/-- Mutual normal-play winning predicates defined by well-founded recursion on `totalTokens M`. -/
def winsPair (G : PartizanGame) (M : List Nat) : Prop × Prop :=
  (∃ (M' : List Nat) (_ : MoveL G M M'), ¬ (winsPair G M').2,
   ∃ (M' : List Nat) (_ : MoveR G M M'), ¬ (winsPair G M').1)
termination_by totalTokens M
decreasing_by
  · exact move_decreases ‹MoveL G M M'›
  · exact move_decreases ‹MoveR G M M'›

/-- Left wins moving first from `M` in normal-play partizan game `G`. -/
def WinsL (G : PartizanGame) (M : List Nat) : Prop := (winsPair G M).1

/-- Right wins moving first from `M` in normal-play partizan game `G`. -/
def WinsR (G : PartizanGame) (M : List Nat) : Prop := (winsPair G M).2

theorem winsL_iff (G : PartizanGame) (M : List Nat) :
    WinsL G M ↔ ∃ M', MoveL G M M' ∧ ¬ WinsR G M' := by
  unfold WinsL WinsR
  rw [winsPair]
  exact ⟨fun ⟨M', hm, hn⟩ => ⟨M', hm, hn⟩, fun ⟨M', hm, hn⟩ => ⟨M', hm, hn⟩⟩

theorem winsR_iff (G : PartizanGame) (M : List Nat) :
    WinsR G M ↔ ∃ M', MoveR G M M' ∧ ¬ WinsL G M' := by
  unfold WinsL WinsR
  rw [winsPair]
  exact ⟨fun ⟨M', hm, hn⟩ => ⟨M', hm, hn⟩, fun ⟨M', hm, hn⟩ => ⟨M', hm, hn⟩⟩

/-- Exact outcome class predicate for normal-play partizan games. -/
def HasOutcome (G : PartizanGame) (M : List Nat) (o : Outcome) : Prop :=
  match o with
  | Outcome.L => WinsL G M ∧ ¬ WinsR G M
  | Outcome.R => ¬ WinsL G M ∧ WinsR G M
  | Outcome.N => WinsL G M ∧ WinsR G M
  | Outcome.P => ¬ WinsL G M ∧ ¬ WinsR G M

/-- Outcome uniqueness: a position cannot simultaneously have two distinct outcomes. -/
theorem hasOutcome_unique {G : PartizanGame} {M : List Nat} {o1 o2 : Outcome}
    (h1 : HasOutcome G M o1) (h2 : HasOutcome G M o2) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp [HasOutcome] at h1 h2
  all_goals first | rfl | exact absurd h1.1 h2.1 | exact absurd h2.1 h1.1 | exact absurd h1.2 h2.2 | exact absurd h2.2 h1.2

end UpStarOctal
