/-!
# Formal Deontic Logic & Orthogonal State-Machine Verification (2026-12-26):
# `MITNC-1.0` (Shared-World Negative Control) vs. `LicenseRef-Open-Ladder-2026-12-26`

Pure-kernel Lean 4 formalization (`0` external imports, `0` `sorry`, `0` custom axioms).
Verifies the normative consistency and lifecycle invariants of `LICENSE.md`
(`LicenseRef-Open-Ladder-2026-12-26`, CalVer date-versioned successor to v2.0):
1. **Orthogonal Product State Machine** (`restriction : RestrictionStatus`,
   `copyrightActive`, `patentActive`, `breach : BreachStatus`, `priorCureUsed : Bool`):
   - `no_cure_reset_via_restriction_toggle`: toggling Restricted status during a 30-day
     cure period never erases `curing d` or resets `d`.
   - `cure_clock_runs_during_suspension`: ticking past day 30 while suspended permanently
     terminates rights; lifting a restriction never revives `.terminated`.
   - `lift_requires_30_continuous_days`: lifting a restriction enters a 30-day continuous
     publicly verifiable cooldown (`lifting 0`); re-imposing on day 15 resets the clock,
     and rights vest only after 30 consecutive lifted days (§3(a)).
   - `no_infinite_first_cure`: `priorCureUsed` persists across `.cure`, so any subsequent
     breach notice terminates immediately.
   - `patent_suit_preserves_copyright`: §2 patent litigation terminates only `patentActive`,
     preserving `copyrightActive`.
2. **Ontology, VIP Gating Safe Harbors, Passive-Fund & Per-Model Cloud Isolation** (§0):
   - `asymmetric_vip_gating_restricts_unless_safe_harbor`: asymmetric VIP gating triggers
     `RestrictedEntity` unless strictly inside the 90-day red-team or 180-day academic
     peer-review safe harbors.
   - `per_model_isolated_cloud_host_unaffected`: an isolated cloud hosting/inference line
     with no operational-control / shared-asset edge to a restricted model line is not tainted.
   - `passive_fund_isolation` & `multi_hop_agency_propagation`.
3. **CMI Protection (§5(a)) & Global Multi-Clause Deontic Consistency**:
   - `cmi_stripping_always_forbidden`: intentional CMI stripping (e.g. `17 U.S.C. §1202(c)`
     headers/metadata) is strictly forbidden and never permitted by §1/§2/§3(b).
   - `open_ladder_20261226_deontic_consistency`: `¬ (Permitted w ∧ Forbidden w)`.
-/

namespace OpenLadderFormal20261226

/-! ## Part I: Ontology, VIP Gating Safe Harbors & Isolation (§0) -/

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
  isolatedFromRestrictedModelLine : Bool
  deriving DecidableEq, Repr

/-- VIP gating status for a legal subject (§0(2)):
    - `none`: no asymmetric VIP gating;
    - `redTeamSafeHarbor days`: pre-release safety/red-team window (`days ≤ 90` exempt);
    - `academicPeerReviewSafeHarbor days`: academic peer-review window (`days ≤ 180` exempt);
    - `commercialVipGating`: asymmetric commercial VIP gating (always restricted). -/
inductive VipGatingStatus where
  | none
  | redTeamSafeHarbor (days : Nat)
  | academicPeerReviewSafeHarbor (days : Nat)
  | commercialVipGating
  deriving DecidableEq, Repr

def isUnexcusedVipGating (v : VipGatingStatus) : Prop :=
  match v with
  | .none => False
  | .redTeamSafeHarbor days => days > 90
  | .academicPeerReviewSafeHarbor days => days > 180
  | .commercialVipGating => True

structure LegalEnv where
  imposesGeneralResearchProhibition : LegalSubject → Prop
  vipGating : LegalSubject → VipGatingStatus
  /-- Operational control edge: (>50% voting OR trust/board control) AND
      (same AI model line OR shared R&D/training-data/compute/model assets —
      excludes passive-fund siblings and verifiably isolated per-model cloud hosts). -/
  operationalControl : LegalSubject → LegalSubject → Prop
  /-- Direct agency step: acting for, on behalf of, or at the direction of a principal. -/
  directAgency : LegalSubject → LegalSubject → Prop

def imposesPublicResearchRestriction (env : LegalEnv) (x : LegalSubject) : Prop :=
  env.imposesGeneralResearchProhibition x ∨ isUnexcusedVipGating (env.vipGating x)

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
  (∃ p, Affiliated env x p ∧ imposesPublicResearchRestriction env p) ∨
  (∃ a p, AgencyChain env x a ∧ Affiliated env a p ∧ imposesPublicResearchRestriction env p)

/-- **Ontology Theorem 1 (Multi-Hop Agency + Transitive Affiliate Propagation)** -/
theorem multi_hop_agency_propagation (env : LegalEnv) (A B agent1 agent2 : LegalSubject)
    (hAB : env.operationalControl A B)
    (h12 : env.directAgency agent1 agent2)
    (h2B : env.directAgency agent2 B)
    (hRestrA : imposesPublicResearchRestriction env A) :
    RestrictedEntity env agent1 := by
  right
  exact ⟨B, A, AgencyChain.trans h12 (AgencyChain.step h2B), Affiliated.bwd hAB, hRestrA⟩

/-- **Ontology Theorem 2 (Passive-Fund Isolation)** -/
theorem passive_fund_isolation :
    let env : LegalEnv := {
      imposesGeneralResearchProhibition := fun x => x = .legalPerson 1,
      vipGating := fun _ => .none,
      operationalControl := fun _ _ => False,
      directAgency := fun _ _ => False
    }
    ¬ RestrictedEntity env (.legalPerson 2) := by
  dsimp only
  intro h
  rcases h with ⟨p, hAff, hRestr⟩ | ⟨a, p, hAg, _, _⟩
  · have hEqId : ∀ x y, Affiliated {
        imposesGeneralResearchProhibition := fun z => z = .legalPerson 1,
        vipGating := fun _ => .none,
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
    rw [← h2p] at hRestr
    rcases hRestr with hEq | hVip
    · simp at hEq
    · exact hVip
  · cases hAg with
    | step h => exact False.elim h
    | trans h _ => exact False.elim h

/-- **Ontology Theorem 3 (Asymmetric VIP Gating Restricts; 90d Red-Team & 180d Peer-Review Safe Harbors Exempt)** -/
theorem asymmetric_vip_gating_restricts_unless_safe_harbor :
    let env : LegalEnv := {
      imposesGeneralResearchProhibition := fun _ => False,
      vipGating := fun x =>
        match x with
        | .legalPerson 1 => .commercialVipGating
        | .legalPerson 2 => .redTeamSafeHarbor 90
        | .legalPerson 3 => .academicPeerReviewSafeHarbor 180
        | _ => .none,
      operationalControl := fun _ _ => False,
      directAgency := fun _ _ => False
    }
    RestrictedEntity env (.legalPerson 1) ∧
    ¬ RestrictedEntity env (.legalPerson 2) ∧
    ¬ RestrictedEntity env (.legalPerson 3) := by
  dsimp only
  have hAffEq : ∀ x y, Affiliated {
      imposesGeneralResearchProhibition := fun _ => False,
      vipGating := fun z =>
        match z with
        | .legalPerson 1 => .commercialVipGating
        | .legalPerson 2 => .redTeamSafeHarbor 90
        | .legalPerson 3 => .academicPeerReviewSafeHarbor 180
        | _ => .none,
      operationalControl := fun _ _ => False,
      directAgency := fun _ _ => False
    } x y → x = y := by
    intro x y hA
    induction hA with
    | refl _ => rfl
    | fwd h => exact False.elim h
    | bwd h => exact False.elim h
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  refine ⟨?_, ?_, ?_⟩
  · left
    exact ⟨.legalPerson 1, Affiliated.refl _, Or.inr trivial⟩
  · intro h
    rcases h with ⟨p, hAff, hR⟩ | ⟨_, _, hAg, _, _⟩
    · have hp := hAffEq _ _ hAff
      rw [← hp] at hR
      rcases hR with hGen | hVip
      · exact hGen
      · exact Nat.not_lt_of_le (Nat.le_refl 90) hVip
    · cases hAg with
      | step h => exact False.elim h
      | trans h _ => exact False.elim h
  · intro h
    rcases h with ⟨p, hAff, hR⟩ | ⟨_, _, hAg, _, _⟩
    · have hp := hAffEq _ _ hAff
      rw [← hp] at hR
      rcases hR with hGen | hVip
      · exact hGen
      · exact Nat.not_lt_of_le (Nat.le_refl 180) hVip
    · cases hAg with
      | step h => exact False.elim h
      | trans h _ => exact False.elim h

/-- **Ontology Theorem 4 (Per-Model Isolated Cloud Host Unaffected by Sibling Restricted Model Line)** -/
theorem per_model_isolated_cloud_host_unaffected :
    let env : LegalEnv := {
      imposesGeneralResearchProhibition := fun _ => False,
      vipGating := fun x => if x = .legalPerson 10 then .commercialVipGating else .none,
      operationalControl := fun _ _ => False,
      directAgency := fun _ _ => False
    }
    RestrictedEntity env (.legalPerson 10) ∧ ¬ RestrictedEntity env (.legalPerson 20) := by
  dsimp only
  refine ⟨Or.inl ⟨.legalPerson 10, Affiliated.refl _, Or.inr (by simp [isUnexcusedVipGating])⟩, ?_⟩
  intro h
  rcases h with ⟨p, hAff, hR⟩ | ⟨_, _, hAg, _, _⟩
  · have hEq : ∀ x y, Affiliated {
        imposesGeneralResearchProhibition := fun _ => False,
        vipGating := fun z => if z = .legalPerson 10 then .commercialVipGating else .none,
        operationalControl := fun _ _ => False,
        directAgency := fun _ _ => False
      } x y → x = y := by
      intro x y hA
      induction hA with
      | refl _ => rfl
      | fwd h => exact False.elim h
      | bwd h => exact False.elim h
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    have hp := hEq _ _ hAff
    rw [← hp] at hR
    rcases hR with hGen | hVip
    · exact hGen
    · simp [isUnexcusedVipGating] at hVip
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

/-! ## Part III: Orthogonal Product State Machine with 30-Day Continuous Lift Window (§2, §3(a), §7) -/

inductive BreachStatus where
  | none
  | curing (daysElapsed : Nat)
  | terminated
  deriving DecidableEq, Repr

/-- Restriction lifecycle (§3(a)):
    - `clear`: not restricted;
    - `active`: currently imposing a Public Research Restriction (including VIP gating);
    - `lifting daysContinuous`: publicly lifted for `daysContinuous` consecutive calendar days
      (must reach `>= 30` before transitioning back to `clear`). -/
inductive RestrictionStatus where
  | clear
  | active
  | lifting (daysContinuous : Nat)
  deriving DecidableEq, Repr

structure LicenseState where
  restriction : RestrictionStatus
  copyrightActive : Bool
  patentActive : Bool
  breach : BreachStatus
  priorCureUsed : Bool
  deriving DecidableEq, Repr

def initialCleanState : LicenseState :=
  { restriction := .clear, copyrightActive := true, patentActive := true,
    breach := .none, priorCureUsed := false }

def isRestrictionClear (r : RestrictionStatus) : Bool :=
  match r with
  | .clear => true
  | _ => false

def canExerciseCopyright (st : LicenseState) : Bool :=
  isRestrictionClear st.restriction && st.copyrightActive && (st.breach != .terminated)

def canExercisePatent (st : LicenseState) : Bool :=
  isRestrictionClear st.restriction && st.patentActive && (st.breach != .terminated)

inductive LicenseEvent where
  | breachNotice
  | tickDays (delta : Nat)
  | cure
  | patentLitigation
  | restrictionImposed
  | restrictionLifted
  deriving DecidableEq, Repr

def tickRestriction (r : RestrictionStatus) (delta : Nat) : RestrictionStatus :=
  match r with
  | .lifting d =>
      if d + delta ≥ 30 then .clear else .lifting (d + delta)
  | other => other

/-- Complete orthogonal transition function (§2, §3(a), §7(a)(2)–(4)). -/
def step (st : LicenseState) (ev : LicenseEvent) : LicenseState :=
  match ev with
  | .patentLitigation =>
      { st with patentActive := false }
  | .restrictionImposed =>
      -- §3(a): re-imposing immediately activates restriction and resets any lifting clock.
      { st with restriction := .active }
  | .restrictionLifted =>
      -- §3(a): lifting enters the 30-day continuous publicly verifiable window (never instant).
      match st.restriction with
      | .active => { st with restriction := .lifting 0 }
      | _ => st
  | .breachNotice =>
      match st.breach with
      | .terminated => st
      | .curing _ =>
          { st with copyrightActive := false, patentActive := false, breach := .terminated }
      | .none =>
          if st.priorCureUsed then
            { st with copyrightActive := false, patentActive := false, breach := .terminated }
          else
            { st with breach := .curing 0 }
  | .tickDays delta =>
      let nextR := tickRestriction st.restriction delta
      match st.breach with
      | .curing d =>
          if d + delta ≤ 30 then
            { st with restriction := nextR, breach := .curing (d + delta) }
          else
            { st with restriction := nextR, copyrightActive := false, patentActive := false, breach := .terminated }
      | _ => { st with restriction := nextR }
  | .cure =>
      match st.breach with
      | .curing d =>
          if d ≤ 30 then
            { st with breach := .none, priorCureUsed := true }
          else
            { st with copyrightActive := false, patentActive := false, breach := .terminated }
      | _ => st

/-- **State-Machine Theorem 5 (Restriction Toggle Does Not Reset Cure Clock)** -/
theorem no_cure_reset_via_restriction_toggle (d : Nat) (hd : d ≤ 30) :
    let s1 := step initialCleanState .breachNotice
    let s2 := step s1 (.tickDays d)
    let s3 := step s2 .restrictionImposed
    let s4 := step s3 .restrictionLifted
    s4.breach = .curing d ∧ canExerciseCopyright s3 = false ∧ canExerciseCopyright s4 = false := by
  simp [step, tickRestriction, initialCleanState, canExerciseCopyright, isRestrictionClear, hd]

/-- **State-Machine Theorem 6 (30-Day Continuous Lift Window Blocks 1-Day Flip-Flop Gaming)** -/
theorem lift_requires_30_continuous_days :
    let s1 := step initialCleanState .restrictionImposed
    let s2 := step s1 .restrictionLifted
    let s3 := step s2 (.tickDays 15)
    let s4 := step s3 .restrictionImposed
    let s5 := step s4 .restrictionLifted
    let s6 := step s5 (.tickDays 29)
    let s7 := step s6 (.tickDays 1)
    canExerciseCopyright s2 = false ∧
    canExerciseCopyright s3 = false ∧
    s5.restriction = .lifting 0 ∧
    canExerciseCopyright s6 = false ∧
    s7.restriction = .clear ∧
    canExerciseCopyright s7 = true := by
  decide

/-- **State-Machine Theorem 7 (Cure Clock Runs During Suspension — No Revival After 30-Day Lift)** -/
theorem cure_clock_runs_during_suspension :
    let s1 := step initialCleanState .breachNotice
    let s2 := step s1 .restrictionImposed
    let s3 := step s2 (.tickDays 31)
    let s4 := step s3 .restrictionLifted
    let s5 := step s4 (.tickDays 30)
    s5.breach = .terminated ∧
    canExerciseCopyright s5 = false ∧
    canExercisePatent s5 = false := by
  decide

/-- **State-Machine Theorem 8 (No Infinite First-Time Cure)** -/
theorem no_infinite_first_cure :
    let s1 := step initialCleanState .breachNotice
    let s2 := step s1 (.tickDays 10)
    let s3 := step s2 .cure
    let s4 := step s3 .breachNotice
    s3.breach = .none ∧ s3.priorCureUsed = true ∧
    s4.breach = .terminated ∧ canExerciseCopyright s4 = false := by
  decide

/-- **State-Machine Theorem 9 (§2 Patent-Only Termination Preserves Copyright)** -/
theorem patent_suit_preserves_copyright :
    let s1 := step initialCleanState .patentLitigation
    canExercisePatent s1 = false ∧ canExerciseCopyright s1 = true := by
  decide

/-- **State-Machine Theorem 10 (Permanent Termination Is Strictly Absorbing)** -/
theorem terminated_cannot_revive (st : LicenseState) (ev : LicenseEvent)
    (hTerm : st.breach = .terminated) :
    (step st ev).breach = .terminated ∧
    canExerciseCopyright (step st ev) = false ∧
    canExercisePatent (step st ev) = false := by
  cases ev <;> simp [step, hTerm, canExerciseCopyright, canExercisePatent]
  case restrictionLifted =>
    cases st.restriction <;> simp [hTerm]

/-! ## Part IV: Multi-Clause Deontic Consistency, CMI Protection (§5(a)) & Isolated Cloud Inference (§3(b)) -/

inductive Action where
  | copyrightUseOrDistribute (preservesNoticesAndCmi : Bool)
  | patentPractice
  | processInferenceForUser (svc : TechnicalArtifact) (beneficiary : LegalSubject) (policy : InferencePolicy)
  | retainForTrainingOrEval (model : TechnicalArtifact)
  | stripCmiMetadata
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
      policy.onlyTransientOrCacheOrComplianceLogs = true ∧
      policy.isolatedFromRestrictedModelLine = true
  | _ => False

def Permitted (w : EvalWorld) : Prop :=
  Clause1_CopyrightGrant w ∨ Clause2_PatentGrant w ∨ Clause3b_PermittedInference w

def Forbidden (w : EvalWorld) : Prop :=
  (match w.action with | .proxyCircumvention _ => True | _ => False) ∨
  (match w.action with | .stripCmiMetadata => True | _ => False) ∨
  (match w.action with | .copyrightUseOrDistribute ok => ok = false | _ => False) ∨
  (w.action = .patentPractice ∧ (RestrictedEntity w.env w.actor ∨ canExercisePatent w.state = false)) ∨
  (w.action ≠ .patentPractice ∧
   (RestrictedEntity w.env w.actor ∨ canExerciseCopyright w.state = false) ∧
   ¬ Clause3b_PermittedInference w)

/-- **Deontic Theorem 11 (Intentional CMI Stripping Is Always Forbidden and Never Permitted)** -/
theorem cmi_stripping_always_forbidden (w : EvalWorld) (hCmi : w.action = .stripCmiMetadata) :
    Forbidden w ∧ ¬ Permitted w := by
  refine ⟨Or.inr (Or.inl (by simp [hCmi])), ?_⟩
  intro hP
  rcases hP with ⟨_, _, hAct⟩ | ⟨_, _, hAct⟩ | h3b
  · simp [hCmi] at hAct
  · rw [hCmi] at hAct; cases hAct
  · simp [Clause3b_PermittedInference, hCmi] at h3b

/-- **Deontic Theorem 12 (Global Consistency Across Split Copyright/Patent/Inference/CMI Grants)** -/
theorem open_ladder_20261226_deontic_consistency (w : EvalWorld) :
    ¬ (Permitted w ∧ Forbidden w) := by
  intro ⟨hP, hF⟩
  rcases hP with hC1 | hC2 | hC3b
  · obtain ⟨hNR, hCpy, hAct⟩ := hC1
    rcases hF with hProxy | hCmi | hNoNotice | hPatF | hGenF
    · cases hA : w.action <;> simp [hA] at hAct hProxy
    · cases hA : w.action <;> simp [hA] at hAct hCmi
    · cases hA : w.action <;> simp [hA] at hAct hNoNotice
      rw [hAct] at hNoNotice; exact Bool.noConfusion hNoNotice
    · rw [hPatF.1] at hAct; exact hAct
    · cases hGenF.2.1 with
      | inl hR => exact hNR hR
      | inr hNC => rw [hCpy] at hNC; exact Bool.noConfusion hNC
  · obtain ⟨hNR, hPat, hA⟩ := hC2
    rcases hF with hProxy | hCmi | hNoNotice | hPatF | hGenF
    · rw [hA] at hProxy; exact hProxy
    · rw [hA] at hCmi; exact hCmi
    · rw [hA] at hNoNotice; exact hNoNotice
    · cases hPatF.2 with
      | inl hR => exact hNR hR
      | inr hNP => rw [hPat] at hNP; exact Bool.noConfusion hNP
    · exact hGenF.1 hA
  · rcases hF with hProxy | hCmi | hNoNotice | hPatF | hGenF
    · cases hA : w.action <;> simp [Clause3b_PermittedInference, hA] at hC3b hProxy
    · cases hA : w.action <;> simp [Clause3b_PermittedInference, hA] at hC3b hCmi
    · cases hA : w.action <;> simp [Clause3b_PermittedInference, hA] at hC3b hNoNotice
    · simp [Clause3b_PermittedInference, hPatF.1] at hC3b
    · exact hGenF.2.2 hC3b

end OpenLadderFormal20261226

/-! ## Pure-Kernel Axiom Audit (13 Exported Theorems) -/
#print axioms OpenLadderFormal20261226.multi_hop_agency_propagation
#print axioms OpenLadderFormal20261226.passive_fund_isolation
#print axioms OpenLadderFormal20261226.asymmetric_vip_gating_restricts_unless_safe_harbor
#print axioms OpenLadderFormal20261226.per_model_isolated_cloud_host_unaffected
#print axioms OpenLadderFormal20261226.MITNC_SharedWorld.mitnc_shared_world_contradiction
#print axioms OpenLadderFormal20261226.no_cure_reset_via_restriction_toggle
#print axioms OpenLadderFormal20261226.lift_requires_30_continuous_days
#print axioms OpenLadderFormal20261226.cure_clock_runs_during_suspension
#print axioms OpenLadderFormal20261226.no_infinite_first_cure
#print axioms OpenLadderFormal20261226.patent_suit_preserves_copyright
#print axioms OpenLadderFormal20261226.terminated_cannot_revive
#print axioms OpenLadderFormal20261226.cmi_stripping_always_forbidden
#print axioms OpenLadderFormal20261226.open_ladder_20261226_deontic_consistency
