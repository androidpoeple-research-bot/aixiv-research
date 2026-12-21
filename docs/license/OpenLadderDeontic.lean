/-!
# Formal Deontic Logic & Orthogonal State-Machine Verification (v2.0):
# `MITNC-1.0` (Shared-World Negative Control) vs. `LicenseRef-Open-Ladder-2.0`

Pure-kernel Lean 4 formalization (`0` external imports, `0` `sorry`, `0` custom axioms).
Verifies the normative consistency and lifecycle invariants of `OPEN-LADDER-2.0.md`:
1. **Orthogonal Product State Machine** (`restricted`, `copyrightActive`, `patentActive`,
   `breach : BreachStatus`, `priorCureUsed : Bool`):
   - `no_cure_reset_via_restriction_toggle`: toggling Restricted status during a 30-day
     cure period never erases `curing d` or resets `d`.
   - `cure_clock_runs_during_suspension`: ticking past day 30 while suspended permanently
     terminates rights; lifting a restriction never revives `.terminated`.
   - `no_infinite_first_cure`: `priorCureUsed` persists across `.cure`, so any subsequent
     breach notice terminates immediately.
   - `patent_suit_preserves_copyright`: §2 patent litigation terminates only `patentActive`,
     preserving `copyrightActive`.
2. **Passive-Fund Isolation & Multi-Hop Agency** (§0):
   - `Affiliated` requires operational-control edges (`sameAiLineOrSharedAssets`), proving
     `passive_fund_isolation` (independent portfolio entities are not tainted).
   - `AgencyChain` is inductive transitive, proving multi-hop agency propagation.
3. **Multi-Clause Normative Model & Shared-World `MITNC-1.0` Negative Control**.

Scope & Intentional Abstractions:
- Single-actor lifecycle model: §7(b) downstream protection, §7(c) severability, and §8
  bilingual interpretation sit outside the single-actor transition system.
- §3(c) ordinary public hosting and commercial distribution without customer background
  verification are subsumed under compliant `copyrightUseOrDistribute true`.
- §7(a)(1) rolling 12-month pre-notice self-cure is omitted from `LicenseEvent` because the
  state machine begins at formal written notice (`.breachNotice`).
- In `Clause3b_PermittedInference`, a §7-terminated provider does not regain general §1/§2
  rights (`Clause1_CopyrightGrant` / `Clause2_PatentGrant`), while transient per-request
  processing for a compliant non-restricted beneficiary remains scoped solely to `Clause3b`.
-/

namespace OpenLadderFormalV2

/-! ## Part I: Ontology with Passive-Fund Isolation & Multi-Hop Agency (§0) -/

inductive LegalSubject where
  | naturalPerson (id : Nat)
  | legalPerson (id : Nat)
  | unincorporatedOrg (id : Nat)
  deriving DecidableEq, Repr

inductive TechnicalArtifact where
  | model (id : Nat)
  | crawler (id : Nat)
  | apiService (id : Nat)
  deriving DecidableEq, Repr

structure InferencePolicy where
  bindingNoTrainingOrEval : Bool
  onlyTransientOrCacheOrComplianceLogs : Bool
  deriving DecidableEq, Repr

structure LegalEnv where
  imposesPublicResearchRestriction : LegalSubject → Prop
  /-- Operational control edge: (>50% voting OR trust/board control) AND
      (same AI model line OR shared R&D/compute/model assets — excludes isolated passive-fund siblings). -/
  operationalControl : LegalSubject → LegalSubject → Prop
  /-- Direct agency step: acting for, on behalf of, or at the direction of a principal. -/
  directAgency : LegalSubject → LegalSubject → Prop

/-- Reflexive-symmetric-transitive closure strictly over operational-control edges (§0). -/
inductive Affiliated (env : LegalEnv) : LegalSubject → LegalSubject → Prop where
  | refl (x : LegalSubject) : Affiliated env x x
  | fwd {x y : LegalSubject} : env.operationalControl x y → Affiliated env x y
  | bwd {x y : LegalSubject} : env.operationalControl y x → Affiliated env x y
  | trans {x y z : LegalSubject} : Affiliated env x y → Affiliated env y z → Affiliated env x z

/-- Multi-hop agency chain (`agent1 → agent2 → principal`, §0). -/
inductive AgencyChain (env : LegalEnv) : LegalSubject → LegalSubject → Prop where
  | step {x y : LegalSubject} : env.directAgency x y → AgencyChain env x y
  | trans {x y z : LegalSubject} : env.directAgency x y → AgencyChain env y z → AgencyChain env x z

def RestrictedEntity (env : LegalEnv) (x : LegalSubject) : Prop :=
  (∃ p, Affiliated env x p ∧ env.imposesPublicResearchRestriction p) ∨
  (∃ a p, AgencyChain env x a ∧ Affiliated env a p ∧ env.imposesPublicResearchRestriction p)

/-- **Ontology Theorem 1 (Multi-Hop Agency + Transitive Affiliate Propagation)**:
    If `agent1` acts for `agent2` who acts for `B`, and `A` operationally controls `B`,
    then `A`'s Public Research Restriction propagates to `agent1`. -/
theorem multi_hop_agency_propagation (env : LegalEnv) (A B agent1 agent2 : LegalSubject)
    (hAB : env.operationalControl A B)
    (h12 : env.directAgency agent1 agent2)
    (h2B : env.directAgency agent2 B)
    (hRestrA : env.imposesPublicResearchRestriction A) :
    RestrictedEntity env agent1 := by
  right
  exact ⟨B, A, AgencyChain.trans h12 (AgencyChain.step h2B), Affiliated.bwd hAB, hRestrA⟩

/-- **Ontology Theorem 2 (Passive-Fund Isolation)**:
    Two portfolio entities `P1` (restricted) and `P2` (isolated, no operationalControl edge
    connecting them) are not tainted into `RestrictedEntity` status. -/
theorem passive_fund_isolation :
    let env : LegalEnv := {
      imposesPublicResearchRestriction := fun x => x = .legalPerson 1,
      operationalControl := fun _ _ => False,
      directAgency := fun _ _ => False
    }
    ¬ RestrictedEntity env (.legalPerson 2) := by
  dsimp only
  intro h
  rcases h with ⟨p, hAff, hEq⟩ | ⟨a, p, hAg, _, _⟩
  · have hEqId : ∀ x y, Affiliated {
        imposesPublicResearchRestriction := fun z => z = .legalPerson 1,
        operationalControl := fun _ _ => False,
        directAgency := fun _ _ => False
      } x y → x = y := by
      intro x y hA
      induction hA with
      | refl _ => rfl
      | fwd h => exact False.elim h
      | bwd h => exact False.elim h
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    have h2p : LegalSubject.legalPerson 2 = p := hEqId _ _ hAff
    rw [← h2p] at hEq
    simp at hEq
  · cases hAg with
    | step h => exact False.elim h
    | trans h _ => exact False.elim h

/-! ## Part II: Shared-World Negative Control Against `MITNC-1.0` -/

namespace MITNC_SharedWorld

structure MitncWorld where
  user : LegalSubject
  userIsExcluded : Prop
  apiOperator : LegalSubject
  apiBenefitsOperator : Prop
  userSubmitsWorkToApi : Prop

def sec2c_s3_Permitted (w : MitncWorld) : Prop :=
  ¬ w.userIsExcluded ∧ w.userSubmitsWorkToApi

def sec2c_s1_Forbidden (w : MitncWorld) : Prop :=
  w.apiBenefitsOperator ∧ w.userSubmitsWorkToApi

theorem mitnc_shared_world_contradiction :
    ∃ w : MitncWorld, sec2c_s3_Permitted w ∧ sec2c_s1_Forbidden w := by
  refine ⟨{
    user := .naturalPerson 1,
    userIsExcluded := False,
    apiOperator := .legalPerson 2,
    apiBenefitsOperator := True,
    userSubmitsWorkToApi := True
  }, ⟨id, trivial⟩, ⟨trivial, trivial⟩⟩

end MITNC_SharedWorld

/-! ## Part III: Orthogonal Product State Machine (§2, §3(a), §7) -/

inductive BreachStatus where
  | none
  | curing (daysElapsed : Nat)
  | terminated
  deriving DecidableEq, Repr

/-- Orthogonal state record: restriction status, copyright grant, patent grant, cure clock,
    and consumed first-cure history are tracked independently. -/
structure LicenseState where
  restricted : Bool
  copyrightActive : Bool
  patentActive : Bool
  breach : BreachStatus
  priorCureUsed : Bool
  deriving DecidableEq, Repr

def initialCleanState : LicenseState :=
  { restricted := false, copyrightActive := true, patentActive := true,
    breach := .none, priorCureUsed := false }

def canExerciseCopyright (st : LicenseState) : Bool :=
  (!st.restricted) && st.copyrightActive && (st.breach != .terminated)

def canExercisePatent (st : LicenseState) : Bool :=
  (!st.restricted) && st.patentActive && (st.breach != .terminated)

inductive LicenseEvent where
  | breachNotice
  | tickDays (delta : Nat)
  | cure
  | patentLitigation
  | restrictionChanged (nowRestricted : Bool)
  deriving DecidableEq, Repr

/-- Complete orthogonal transition function (§2, §3(a), §7(a)(2)–(4)). -/
def step (st : LicenseState) (ev : LicenseEvent) : LicenseState :=
  match ev with
  | .patentLitigation =>
      -- §2: terminates only patent licenses; copyright remains intact.
      { st with patentActive := false }
  | .restrictionChanged nowR =>
      -- §3(a) & §7(a)(4): updates `restricted` only; never clears breach, clock, or termination.
      { st with restricted := nowR }
  | .breachNotice =>
      match st.breach with
      | .terminated => st
      | .curing _ =>
          -- Second/overlapping breach while already curing terminates immediately.
          { st with copyrightActive := false, patentActive := false, breach := .terminated }
      | .none =>
          if st.priorCureUsed then
            -- §7(a)(3): repeat breach terminates immediately.
            { st with copyrightActive := false, patentActive := false, breach := .terminated }
          else
            -- §7(a)(2): first-time breach enters 30-day cure; rights remain active (no retroactive gap).
            { st with breach := .curing 0 }
  | .tickDays delta =>
      match st.breach with
      | .curing d =>
          -- §7(a)(4): 30-day cure period continues running while `st.restricted = true`.
          if d + delta ≤ 30 then { st with breach := .curing (d + delta) }
          else { st with copyrightActive := false, patentActive := false, breach := .terminated }
      | _ => st
  | .cure =>
      match st.breach with
      | .curing d =>
          if d ≤ 30 then
            -- §7(a)(2): cures breach and permanently records `priorCureUsed := true`.
            { st with breach := .none, priorCureUsed := true }
          else
            { st with copyrightActive := false, patentActive := false, breach := .terminated }
      | _ => st

/-- **State-Machine Theorem 3 (Restriction Toggle Does Not Reset Cure Clock)**:
    Toggling `restricted` true then false on day `d` of a cure period never clears
    the breach or resets `d`. -/
theorem no_cure_reset_via_restriction_toggle (d : Nat) (hd : d ≤ 30) :
    let s1 := step initialCleanState .breachNotice
    let s2 := step s1 (.tickDays d)
    let s3 := step s2 (.restrictionChanged true)
    let s4 := step s3 (.restrictionChanged false)
    s4.breach = .curing d ∧ canExerciseCopyright s3 = false := by
  simp [step, initialCleanState, canExerciseCopyright, hd]

/-- **State-Machine Theorem 4 (Cure Clock Runs During Suspension — No Revival)**:
    If a licensee in a 30-day cure period becomes Restricted and day 31 passes without cure,
    lifting the restriction afterward cannot revive copyright or patent rights. -/
theorem cure_clock_runs_during_suspension :
    let s1 := step initialCleanState .breachNotice
    let s2 := step s1 (.restrictionChanged true)
    let s3 := step s2 (.tickDays 31)
    let s4 := step s3 (.restrictionChanged false)
    s4.breach = .terminated ∧
    canExerciseCopyright s4 = false ∧
    canExercisePatent s4 = false := by
  decide

/-- **State-Machine Theorem 5 (No Infinite First-Time Cure)**:
    After curing a first breach within 30 days, `priorCureUsed = true` persists, so a second
    breach notice immediately and permanently terminates both copyright and patent rights. -/
theorem no_infinite_first_cure :
    let s1 := step initialCleanState .breachNotice
    let s2 := step s1 (.tickDays 10)
    let s3 := step s2 .cure
    let s4 := step s3 .breachNotice
    s3.breach = .none ∧ s3.priorCureUsed = true ∧
    s4.breach = .terminated ∧ canExerciseCopyright s4 = false := by
  decide

/-- **State-Machine Theorem 6 (§2 Patent-Only Termination Preserves Copyright)**:
    Filing patent litigation terminates only `patentActive`, leaving `copyrightActive` intact. -/
theorem patent_suit_preserves_copyright :
    let s1 := step initialCleanState .patentLitigation
    canExercisePatent s1 = false ∧ canExerciseCopyright s1 = true := by
  decide

/-- **State-Machine Theorem 7 (Permanent Termination Is Strictly Absorbing)**:
    Once `st.breach = .terminated`, no event can ever revive `canExerciseCopyright` or `canExercisePatent`. -/
theorem terminated_cannot_revive (st : LicenseState) (ev : LicenseEvent)
    (hTerm : st.breach = .terminated) :
    (step st ev).breach = .terminated ∧
    canExerciseCopyright (step st ev) = false ∧
    canExercisePatent (step st ev) = false := by
  cases ev <;> simp [step, hTerm, canExerciseCopyright, canExercisePatent]

/-! ## Part IV: Multi-Clause Deontic Consistency & Permitted Commercial Inference (§3(b)) -/

inductive Action where
  | copyrightUseOrDistribute (preservesNoticesAndSec3a : Bool)
  | patentPractice
  | processInferenceForUser (svc : TechnicalArtifact) (beneficiary : LegalSubject) (policy : InferencePolicy)
  | retainForTrainingOrEval (model : TechnicalArtifact)
  | proxyCircumvention (target : LegalSubject)
  deriving DecidableEq, Repr

structure EvalWorld where
  env : LegalEnv
  actor : LegalSubject
  state : LicenseState
  action : Action

def Clause1_CopyrightGrant (w : EvalWorld) : Prop :=
  ¬ RestrictedEntity w.env w.actor ∧
  canExerciseCopyright w.state = true ∧
  match w.action with
  | .copyrightUseOrDistribute ok => ok = true
  | .processInferenceForUser _ _ _ => True
  | .retainForTrainingOrEval _ => True
  | _ => False

def Clause2_PatentGrant (w : EvalWorld) : Prop :=
  ¬ RestrictedEntity w.env w.actor ∧
  canExercisePatent w.state = true ∧
  w.action = .patentPractice

def Clause3b_PermittedInference (w : EvalWorld) : Prop :=
  match w.action with
  | .processInferenceForUser _ beneficiary policy =>
      ¬ RestrictedEntity w.env beneficiary ∧
      policy.bindingNoTrainingOrEval = true ∧
      policy.onlyTransientOrCacheOrComplianceLogs = true
  | _ => False

def Permitted (w : EvalWorld) : Prop :=
  Clause1_CopyrightGrant w ∨ Clause2_PatentGrant w ∨ Clause3b_PermittedInference w

def Forbidden (w : EvalWorld) : Prop :=
  (match w.action with | .proxyCircumvention _ => True | _ => False) ∨
  (match w.action with | .copyrightUseOrDistribute ok => ok = false | _ => False) ∨
  (w.action = .patentPractice ∧ (RestrictedEntity w.env w.actor ∨ canExercisePatent w.state = false)) ∨
  (w.action ≠ .patentPractice ∧
   (RestrictedEntity w.env w.actor ∨ canExerciseCopyright w.state = false) ∧
   ¬ Clause3b_PermittedInference w)

/-- **Deontic Theorem 8 (Global Consistency Across Split Copyright/Patent/Inference Grants)**:
    No `EvalWorld` can simultaneously be `Permitted` and `Forbidden` (`¬(P ∧ F)`). -/
theorem open_ladder_v2_deontic_consistency (w : EvalWorld) :
    ¬ (Permitted w ∧ Forbidden w) := by
  intro ⟨hP, hF⟩
  rcases hP with hC1 | hC2 | hC3b
  · obtain ⟨hNR, hCpy, hAct⟩ := hC1
    rcases hF with hProxy | hNoNotice | hPatF | hGenF
    · cases hA : w.action <;> simp [hA] at hAct hProxy
    · cases hA : w.action <;> simp [hA] at hAct hNoNotice
      rw [hAct] at hNoNotice; exact Bool.noConfusion hNoNotice
    · rw [hPatF.1] at hAct; exact hAct
    · cases hGenF.2.1 with
      | inl hR => exact hNR hR
      | inr hNC => rw [hCpy] at hNC; exact Bool.noConfusion hNC
  · obtain ⟨hNR, hPat, hA⟩ := hC2
    rcases hF with hProxy | hNoNotice | hPatF | hGenF
    · rw [hA] at hProxy; exact hProxy
    · rw [hA] at hNoNotice; exact hNoNotice
    · cases hPatF.2 with
      | inl hR => exact hNR hR
      | inr hNP => rw [hPat] at hNP; exact Bool.noConfusion hNP
    · exact hGenF.1 hA
  · rcases hF with hProxy | hNoNotice | hPatF | hGenF
    · cases hA : w.action <;> simp [Clause3b_PermittedInference, hA] at hC3b hProxy
    · cases hA : w.action <;> simp [Clause3b_PermittedInference, hA] at hC3b hNoNotice
    · simp [Clause3b_PermittedInference, hPatF.1] at hC3b
    · exact hGenF.2.2 hC3b

end OpenLadderFormalV2

/-! ## Pure-Kernel Axiom Audit -/
#print axioms OpenLadderFormalV2.multi_hop_agency_propagation
#print axioms OpenLadderFormalV2.passive_fund_isolation
#print axioms OpenLadderFormalV2.MITNC_SharedWorld.mitnc_shared_world_contradiction
#print axioms OpenLadderFormalV2.no_cure_reset_via_restriction_toggle
#print axioms OpenLadderFormalV2.cure_clock_runs_during_suspension
#print axioms OpenLadderFormalV2.no_infinite_first_cure
#print axioms OpenLadderFormalV2.patent_suit_preserves_copyright
#print axioms OpenLadderFormalV2.terminated_cannot_revive
#print axioms OpenLadderFormalV2.open_ladder_v2_deontic_consistency
