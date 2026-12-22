/-!
# Verified `Init`-Only LRAT (Hinted RUP) UNSAT Proof Checker

Pure-kernel Lean 4 formalization of Reverse Unit Propagation (RUP) with clause-index
hints (LRAT). Zero Mathlib, zero `sorry`, zero `native_decide`.
-/

namespace IteratedMycielskian

/-- Evaluate a DIMACS-style integer literal (`+v` for `a v = true`, `-v` for `a v = false`). -/
def evalLit (a : Nat → Bool) (l : Int) : Bool :=
  if l > 0 then a l.natAbs else !a l.natAbs

/-- Evaluate a clause (disjunction of literals). -/
def evalClause (a : Nat → Bool) (cl : List Int) : Bool :=
  cl.any (evalLit a)

/-- Evaluate a CNF formula (conjunction of clauses). -/
def evalCNF (a : Nat → Bool) (cnf : List (List Int)) : Bool :=
  cnf.all (evalClause a)

/-- A CNF formula is satisfiable if some Boolean assignment satisfies all its clauses. -/
def Satisfiable (cnf : List (List Int)) : Prop :=
  ∃ a : Nat → Bool, evalCNF a cnf = true

/-- Negate a DIMACS literal. -/
def negLit (l : Int) : Int := -l

theorem evalLit_neg (a : Nat → Bool) (l : Int) (hl : l ≠ 0) :
    evalLit a (negLit l) = !evalLit a l := by
  unfold evalLit negLit
  have h1 : (-l).natAbs = l.natAbs := Int.natAbs_neg l
  rw [h1]
  by_cases hp : l > 0
  · have hn : ¬ (-l > 0) := by omega
    simp only [hp, hn, ↓reduceIte]
  · have hn : -l > 0 := by omega
    simp only [hp, hn, ↓reduceIte, Bool.not_not]

/-- Partial assignment represented as a list of true literals. -/
def litTrueIn (forced : List Int) (l : Int) : Bool :=
  forced.any (· == l)

def litFalseIn (forced : List Int) (l : Int) : Bool :=
  forced.any (· == negLit l)

/-- Soundness invariant: every literal in `forced` evaluates to `true` under `a`. -/
def ForcedSound (a : Nat → Bool) (forced : List Int) : Prop :=
  ∀ l ∈ forced, evalLit a l = true

theorem litFalseIn_eval {a : Nat → Bool} {forced : List Int}
    (hs : ForcedSound a forced) {l : Int} (hl : l ≠ 0)
    (hf : litFalseIn forced l = true) : evalLit a l = false := by
  unfold litFalseIn at hf
  rw [List.any_eq_true] at hf
  rcases hf with ⟨x, hx, heq⟩
  have hxeq : x = negLit l := by simpa using heq
  subst hxeq
  have htrue : evalLit a (negLit l) = true := hs _ hx
  rw [evalLit_neg a l hl] at htrue
  cases h : evalLit a l <;> simp [h] at htrue ⊢

/-- Analyze a clause under `forced`:
    - `none` if conflict (all literals false) or already satisfied, wait:
    Let's return an explicit inductive `ClauseStatus` for crystal-clear soundness! -/
inductive ClauseStatus where
  | conflict : ClauseStatus
  | unit : Int → ClauseStatus
  | other : ClauseStatus

def scanClause (forced : List Int) : List Int → Option Int → ClauseStatus
  | [], none => .conflict
  | [], some u => .unit u
  | l :: ls, acc =>
    if l == 0 then .other
    else if litFalseIn forced l then scanClause forced ls acc
    else match acc with
      | none => scanClause forced ls (some l)
      | some _ => .other

theorem scanClause_conflict {a : Nat → Bool} {forced : List Int}
    (hs : ForcedSound a forced) (cl : List Int)
    (hscan : scanClause forced cl none = .conflict) :
    evalClause a cl = false := by
  induction cl with
  | nil => rfl
  | cons l ls ih =>
    unfold scanClause at hscan
    by_cases h0 : (l == 0) = true
    · simp [h0] at hscan
    · simp [h0] at hscan
      by_cases hf : litFalseIn forced l = true
      · simp [hf] at hscan
        have hl0 : l ≠ 0 := by
          intro h; apply h0; simp [h]
        have hlf : evalLit a l = false := litFalseIn_eval hs hl0 hf
        have hls : evalClause a ls = false := ih hscan
        unfold evalClause
        simp [hlf, evalClause] at hls ⊢
        exact hls
      · simp [hf] at hscan
        -- scanClause forced ls (some l) can never return .conflict!
        have hne : ∀ (xs : List Int) (u : Int), scanClause forced xs (some u) ≠ .conflict := by
          intro xs
          induction xs with
          | nil => intro u; simp [scanClause]
          | cons y ys ihy =>
            intro u
            unfold scanClause
            split
            · simp
            · split
              · exact ihy u
              · simp
        exact absurd hscan (hne ls l)

theorem scanClause_unit {a : Nat → Bool} {forced : List Int}
    (hs : ForcedSound a forced) (cl : List Int) (u : Int)
    (hscan : scanClause forced cl none = .unit u)
    (hEval : evalClause a cl = true) :
    evalLit a u = true := by
  -- Helper for general accumulator `acc`
  have hgen : ∀ (xs : List Int) (acc : Option Int),
      scanClause forced xs acc = .unit u →
      (match acc with
       | none => evalClause a xs = true
       | some w => evalLit a w = true ∨ evalClause a xs = true) →
      evalLit a u = true := by
    intro xs
    induction xs with
    | nil =>
      intro acc hsc hev
      cases acc with
      | none => simp [scanClause] at hsc
      | some w =>
        simp [scanClause] at hsc
        subst hsc
        rcases hev with hw | hnil
        · exact hw
        · simp [evalClause] at hnil
    | cons l ls ih =>
      intro acc hsc hev
      unfold scanClause at hsc
      by_cases h0 : (l == 0) = true
      · simp [h0] at hsc
      · simp [h0] at hsc
        have hl0 : l ≠ 0 := by intro h; apply h0; simp [h]
        by_cases hf : litFalseIn forced l = true
        · simp [hf] at hsc
          have hlf : evalLit a l = false := litFalseIn_eval hs hl0 hf
          apply ih acc hsc
          cases acc with
          | none =>
            unfold evalClause at hev ⊢
            simpa [List.any_cons, hlf] using hev
          | some w =>
            rcases hev with hw | hxs
            · exact Or.inl hw
            · refine Or.inr ?_
              unfold evalClause at hxs ⊢
              simpa [List.any_cons, hlf] using hxs
        · simp [hf] at hsc
          cases acc with
          | none =>
            apply ih (some l) hsc
            unfold evalClause at hev ⊢
            rw [List.any_cons, Bool.or_eq_true] at hev
            exact hev
          | some w => simp at hsc
  exact hgen cl none hscan hEval

/-- Check a single LRAT hint sequence against clause array `db`. -/
def checkHints (db : Array (List Int)) (forced : List Int) : List Nat → Bool
  | [] => false
  | idx :: rest =>
    if h : idx < db.size then
      match scanClause forced (db[idx]) none with
      | .conflict => true
      | .unit u => checkHints db (u :: forced) rest
      | .other => false
    else false

theorem checkHints_sound {a : Nat → Bool} {db : Array (List Int)}
    (hdb : ∀ i (hi : i < db.size), evalClause a (db[i]) = true)
    (hints : List Nat) (forced : List Int)
    (hs : ForcedSound a forced)
    (hchk : checkHints db forced hints = true) : False := by
  induction hints generalizing forced with
  | nil => simp [checkHints] at hchk
  | cons idx rest ih =>
    unfold checkHints at hchk
    by_cases h : idx < db.size
    · simp [h] at hchk
      match hsc : scanClause forced (db[idx]) none with
      | .conflict =>
        have hfalse := scanClause_conflict hs (db[idx]) hsc
        have htrue := hdb idx h
        rw [hfalse] at htrue
        exact Bool.false_ne_true htrue
      | .unit u =>
        rw [hsc] at hchk
        have hu : evalLit a u = true := scanClause_unit hs (db[idx]) u hsc (hdb idx h)
        have hs' : ForcedSound a (u :: forced) := by
          intro l hl
          cases hl with
          | head => exact hu
          | tail _ hmem => exact hs l hmem
        exact ih (u :: forced) hs' hchk
      | .other =>
        rw [hsc] at hchk
        exact Bool.false_ne_true hchk
    · simp [h] at hchk

/-- Check that every literal in `target` is nonzero, and assume all literals of `target` false. -/
def allNonZero (cl : List Int) : Bool :=
  cl.all (· != 0)

def checkLratStep (db : Array (List Int)) (target : List Int) (hints : List Nat) : Bool :=
  allNonZero target && checkHints db (target.map negLit) hints

theorem checkLratStep_sound {a : Nat → Bool} {db : Array (List Int)}
    (hdb : ∀ i (hi : i < db.size), evalClause a (db[i]) = true)
    {target : List Int} {hints : List Nat}
    (hstep : checkLratStep db target hints = true) :
    evalClause a target = true := by
  unfold checkLratStep at hstep
  simp at hstep
  rcases hstep with ⟨hnz, hchk⟩
  by_cases ht : evalClause a target = true
  · exact ht
  · exfalso
    have hfalse : ∀ l ∈ target, evalLit a l = false := by
      intro l hl
      by_cases he : evalLit a l = true
      · exfalso; apply ht
        unfold evalClause
        rw [List.any_eq_true]
        exact ⟨l, hl, he⟩
      · cases h : evalLit a l <;> simp [h] at he ⊢
    have hfs : ForcedSound a (target.map negLit) := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨l, hl, rfl⟩
      unfold allNonZero at hnz
      rw [List.all_eq_true] at hnz
      have hl0 : l ≠ 0 := by
        have := hnz l hl
        simpa using this
      rw [evalLit_neg a l hl0, hfalse l hl]
      rfl
    exact checkHints_sound hdb hints (target.map negLit) hfs hchk

/-- Check a full LRAT UNSAT proof: every step passes and the final derived clause is `[]`. -/
def checkLratLoop (db : Array (List Int)) : List (List Int × List Nat) → Bool
  | [] => false
  | [(target, hints)] => target.isEmpty && checkLratStep db target hints
  | (target, hints) :: rest =>
    if checkLratStep db target hints then
      checkLratLoop (db.push target) rest
    else false

def checkLratProof (cnf : List (List Int)) (proof : List (List Int × List Nat)) : Bool :=
  checkLratLoop cnf.toArray proof

theorem checkLratLoop_sound {a : Nat → Bool} (proof : List (List Int × List Nat))
    (db : Array (List Int))
    (hdb : ∀ i (hi : i < db.size), evalClause a (db[i]) = true)
    (hloop : checkLratLoop db proof = true) : False := by
  induction proof generalizing db with
  | nil => simp [checkLratLoop] at hloop
  | cons hd tl ih =>
    rcases hd with ⟨target, hints⟩
    cases tl with
    | nil =>
      simp [checkLratLoop] at hloop
      rcases hloop with ⟨hempty, hstep⟩
      have hev := checkLratStep_sound hdb hstep
      cases target with
      | nil => simp [evalClause] at hev
      | cons _ _ => simp at hempty
    | cons hd2 tl2 =>
      unfold checkLratLoop at hloop
      split at hloop
      · rename_i hstep
        have hev := checkLratStep_sound hdb hstep
        apply ih (db.push target)
        · intro i hi
          rw [Array.size_push] at hi
          by_cases hlt : i < db.size
          · rw [Array.getElem_push_lt hlt]
            exact hdb i hlt
          · have heq : i = db.size := by omega
            subst heq
            rw [Array.getElem_push_eq]
            exact hev
        · exact hloop
      · exact Bool.false_ne_true hloop

/-- Master soundness theorem: a verified LRAT proof certifies UNSAT. -/
theorem checkLratProof_sound (cnf : List (List Int)) (proof : List (List Int × List Nat))
    (hchk : checkLratProof cnf proof = true) : ¬ Satisfiable cnf := by
  intro ⟨a, ha⟩
  unfold evalCNF at ha
  rw [List.all_eq_true] at ha
  have hdb : ∀ i (hi : i < cnf.toArray.size), evalClause a (cnf.toArray[i]) = true := by
    intro i hi
    have hmem : cnf.toArray[i] ∈ cnf := by
      simp
    exact ha _ hmem
  exact checkLratLoop_sound proof cnf.toArray hdb hchk

end IteratedMycielskian
