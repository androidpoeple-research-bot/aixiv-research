namespace HalfDuplexObstructions

/-- Local single-round half-duplex events: send 0, send 1, receive 0, receive 1. -/
inductive Event where
  | s0 | s1 | r0 | r1
  deriving DecidableEq, Repr

/-- Single-round party action: send 0, send 1, or receive. -/
inductive Action where
  | send0 | send1 | recv
  deriving DecidableEq, Repr

/-- A single-round joint transcript symbol (Alice's event, Bob's event). -/
structure Sym where
  a : Event
  b : Event
  deriving DecidableEq, Repr

/-- The action taken by a party given their observed local event. -/
def actionOf : Event → Action
  | .s0 => .send0
  | .s1 => .send1
  | .r0 => .recv
  | .r1 => .recv

/-- The 12 consistent half-duplex symbols: 8 non-silent outcomes (0..7) and 4 silent symbols (8..11). -/
def symOf : Fin 12 → Sym
  | ⟨0, _⟩  => ⟨.s0, .s0⟩  -- s_00
  | ⟨1, _⟩  => ⟨.s0, .s1⟩  -- s_01
  | ⟨2, _⟩  => ⟨.s1, .s0⟩  -- s_10
  | ⟨3, _⟩  => ⟨.s1, .s1⟩  -- s_11
  | ⟨4, _⟩  => ⟨.s0, .r0⟩  -- SR_0
  | ⟨5, _⟩  => ⟨.s1, .r1⟩  -- SR_1
  | ⟨6, _⟩  => ⟨.r0, .s0⟩  -- RS_0
  | ⟨7, _⟩  => ⟨.r1, .s1⟩  -- RS_1
  | ⟨8, _⟩  => ⟨.r0, .r0⟩  -- sil_00
  | ⟨9, _⟩  => ⟨.r0, .r1⟩  -- sil_01
  | ⟨10, _⟩ => ⟨.r1, .r0⟩  -- sil_10
  | ⟨11, _⟩ => ⟨.r1, .r1⟩  -- sil_11

/-- Whether a symbol is consistent with Alice taking action `aa` and Bob taking action `bb`
    under an adversarial half-duplex channel (silent rounds allow arbitrary adversary bits). -/
def symConsistent (aa bb : Action) (s : Sym) : Bool :=
  match aa, bb with
  | .send0, .send0 => decide (s = ⟨.s0, .s0⟩)
  | .send0, .send1 => decide (s = ⟨.s0, .s1⟩)
  | .send1, .send0 => decide (s = ⟨.s1, .s0⟩)
  | .send1, .send1 => decide (s = ⟨.s1, .s1⟩)
  | .send0, .recv  => decide (s = ⟨.s0, .r0⟩)
  | .send1, .recv  => decide (s = ⟨.s1, .r1⟩)
  | .recv,  .send0 => decide (s = ⟨.r0, .s0⟩)
  | .recv,  .send1 => decide (s = ⟨.r1, .s1⟩)
  | .recv,  .recv  =>
      decide (s = ⟨.r0, .r0⟩ ∨ s = ⟨.r0, .r1⟩ ∨ s = ⟨.r1, .r0⟩ ∨ s = ⟨.r1, .r1⟩)

def isSend : Event → Bool
  | .s0 => true
  | .s1 => true
  | .r0 => false
  | .r1 => false

def evSend : Bool → Event
  | false => .s0
  | true  => .s1

def evRecv : Bool → Event
  | false => .r0
  | true  => .r1

/-- Pattern D_{u,v} = {s_v, r_u} × {s_u, r_v} from Dektiarev (arXiv:2612.14026v1, Sec. 3.1). -/
def inPatternD (u v : Bool) (s : Sym) : Bool :=
  (decide (s.a = evSend v) || decide (s.a = evRecv u)) &&
  (decide (s.b = evSend u) || decide (s.b = evRecv v))

/-- Two symbols are confusable iff they share pattern SS or some pattern D_{u,v}. -/
def confusable (i j : Fin 12) : Bool :=
  let s1 := symOf i
  let s2 := symOf j
  let bothSS := isSend s1.a && isSend s1.b && isSend s2.a && isSend s2.b
  let shareD :=
    (inPatternD false false s1 && inPatternD false false s2) ||
    (inPatternD false true  s1 && inPatternD false true  s2) ||
    (inPatternD true  false s1 && inPatternD true  false s2) ||
    (inPatternD true  true  s1 && inPatternD true  true  s2)
  bothSS || shareD

/-- Total Boolean d-round non-adaptive Phase-1 AND-gadget whose diagonal pairs (i, i)
    form a 1-fooling set of size k for f under an adversarial half-duplex channel. -/
structure Phase1Gadget (d k : Nat) where
  aAct : Fin k → Fin d → Action
  bAct : Fin k → Fin d → Action
  diagA : Fin k → Fin d → Event
  diagB : Fin k → Fin d → Event
  alpha : Fin k → (Fin d → Event) → Bool
  beta : Fin k → (Fin d → Event) → Bool
  f : Fin k → Fin k → Bool
  diag_run : ∀ i r, symConsistent (aAct i r) (bAct i r) ⟨diagA i r, diagB i r⟩ = true
  diag_one : ∀ i, f i i = true
  correct : ∀ i j u v,
    (∀ r, symConsistent (aAct i r) (bAct j r) ⟨u r, v r⟩ = true) →
    (alpha i u && beta j v) = f i j
  fooling : ∀ i j, i ≠ j → f i j = false ∨ f j i = false

-- Monotone adversary-invariance Horn closure (mutually inductive).
mutual
  inductive ForcedA {d k : Nat}
      (aAct bAct : Fin k → Fin d → Action)
      (diagA diagB : Fin k → Fin d → Event) : Fin k → (Fin d → Event) → Prop where
    | diag (i : Fin k) : ForcedA aAct bAct diagA diagB i (diagA i)
    | spread (i j : Fin k) (u v : Fin d → Event) :
        ForcedPair aAct bAct diagA diagB i j →
        (∀ r, symConsistent (aAct i r) (bAct j r) ⟨u r, v r⟩ = true) →
        ForcedA aAct bAct diagA diagB i u

  inductive ForcedB {d k : Nat}
      (aAct bAct : Fin k → Fin d → Action)
      (diagA diagB : Fin k → Fin d → Event) : Fin k → (Fin d → Event) → Prop where
    | diag (j : Fin k) : ForcedB aAct bAct diagA diagB j (diagB j)
    | spread (i j : Fin k) (u v : Fin d → Event) :
        ForcedPair aAct bAct diagA diagB i j →
        (∀ r, symConsistent (aAct i r) (bAct j r) ⟨u r, v r⟩ = true) →
        ForcedB aAct bAct diagA diagB j v

  inductive ForcedPair {d k : Nat}
      (aAct bAct : Fin k → Fin d → Action)
      (diagA diagB : Fin k → Fin d → Event) : Fin k → Fin k → Prop where
    | trigger (i j : Fin k) (u v : Fin d → Event) :
        (∀ r, symConsistent (aAct i r) (bAct j r) ⟨u r, v r⟩ = true) →
        ForcedA aAct bAct diagA diagB i u →
        ForcedB aAct bAct diagA diagB j v →
        ForcedPair aAct bAct diagA diagB i j
end

-- General depth-d soundness of monotone Horn closure for any Phase1Gadget.
mutual
  private theorem horn_a_aux {d k : Nat} (G : Phase1Gadget d k) :
      ∀ i u, ForcedA G.aAct G.bAct G.diagA G.diagB i u → G.alpha i u = true
    | i, _, .diag _ => by
        have h1 := G.correct i i (G.diagA i) (G.diagB i) (G.diag_run i)
        rw [G.diag_one i] at h1
        exact (Bool.and_eq_true _ _).mp h1 |>.1
    | i, u, .spread _ j _ v hp hrun => by
        have hf := horn_pair_aux G i j hp
        have h1 := G.correct i j u v hrun
        rw [hf] at h1
        exact (Bool.and_eq_true _ _).mp h1 |>.1

  private theorem horn_b_aux {d k : Nat} (G : Phase1Gadget d k) :
      ∀ j v, ForcedB G.aAct G.bAct G.diagA G.diagB j v → G.beta j v = true
    | j, _, .diag _ => by
        have h1 := G.correct j j (G.diagA j) (G.diagB j) (G.diag_run j)
        rw [G.diag_one j] at h1
        exact (Bool.and_eq_true _ _).mp h1 |>.2
    | j, v, .spread i _ u _ hp hrun => by
        have hf := horn_pair_aux G i j hp
        have h1 := G.correct i j u v hrun
        rw [hf] at h1
        exact (Bool.and_eq_true _ _).mp h1 |>.2

  private theorem horn_pair_aux {d k : Nat} (G : Phase1Gadget d k) :
      ∀ i j, ForcedPair G.aAct G.bAct G.diagA G.diagB i j → G.f i j = true
    | i, j, .trigger _ _ u v hrun ha hb => by
        have h1 := G.correct i j u v hrun
        have ha' := horn_a_aux G i u ha
        have hb' := horn_b_aux G j v hb
        rw [ha', hb'] at h1
        exact h1.symm
end

/-- General depth-d soundness of monotone Horn closure for any Phase1Gadget. -/
theorem horn_closure_sound {d k : Nat} (G : Phase1Gadget d k) :
    (∀ i u, ForcedA G.aAct G.bAct G.diagA G.diagB i u → G.alpha i u = true) ∧
    (∀ j v, ForcedB G.aAct G.bAct G.diagA G.diagB j v → G.beta j v = true) ∧
    (∀ i j, ForcedPair G.aAct G.bAct G.diagA G.diagB i j → G.f i j = true) :=
  ⟨horn_a_aux G, horn_b_aux G, horn_pair_aux G⟩

/-- Corollary: No valid Phase1Gadget can have a distinct pair (i, j) mutually forced by Horn closure. -/
theorem horn_no_mutual_forced {d k : Nat} (G : Phase1Gadget d k)
    (i j : Fin k) (hne : i ≠ j)
    (hij : ForcedPair G.aAct G.bAct G.diagA G.diagB i j)
    (hji : ForcedPair G.aAct G.bAct G.diagA G.diagB j i) : False := by
  have hs := (horn_closure_sound G).2.2
  have h1 := hs i j hij
  have h2 := hs j i hji
  rcases G.fooling i j hne with hf | hf
  · rw [h1] at hf; cases hf
  · rw [h2] at hf; cases hf

end HalfDuplexObstructions
