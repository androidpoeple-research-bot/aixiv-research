import PartizanOctal.Core
import PartizanOctal.SPA
import PartizanOctal.Families

namespace PartizanOctal

/-! ## Deterministic Finite Automata over Heap-Size Words -/

structure DFA (Q : Type) where
  start : Q
  step  : Q → Nat → Q
  out   : Q → Outcome

def DFA.run {Q : Type} (d : DFA Q) (q : Q) : List Nat → Q
  | [] => q
  | x :: xs => d.run (d.step q x) xs

def DFA.eval {Q : Type} (d : DFA Q) (M : List Nat) : Outcome :=
  d.out (d.run d.start M)

theorem DFA.run_append {Q : Type} (d : DFA Q) (q : Q) (xs ys : List Nat) :
    d.run q (xs ++ ys) = d.run (d.run q xs) ys := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => exact ih (d.step q x)

/-- Pure `Init` pigeonhole principle: no map `Fin (k + 1) → Fin k` is injective. -/
theorem fin_pigeonhole_aux : ∀ (k : Nat) (f : Fin (k + 1) → Fin k),
    ∃ i j : Fin (k + 1), i.val < j.val ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, by omega⟩)
  | k + 1, f => by
    let last : Fin (k + 2) := ⟨k + 1, by omega⟩
    by_cases hhit : ∃ i : Fin (k + 1), f ⟨i.val, by omega⟩ = f last
    · rcases hhit with ⟨i, hi⟩
      exact ⟨⟨i.val, by omega⟩, last, by simp [last], hi⟩
    · let g : Fin (k + 1) → Fin k := fun i =>
        let v := f ⟨i.val, by omega⟩
        if hlt : v.val < (f last).val then
          ⟨v.val, by omega⟩
        else
          have hne : v.val ≠ (f last).val := fun heq =>
            hhit ⟨i, Fin.ext heq⟩
          ⟨v.val - 1, by omega⟩
      rcases fin_pigeonhole_aux k g with ⟨i, j, hlt, hg⟩
      refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, by simpa using hlt, ?_⟩
      apply Fin.ext
      have hgi := congrArg Fin.val hg
      dsimp only [g] at hgi
      by_cases h1 : (f ⟨i.val, by omega⟩).val < (f last).val <;>
        by_cases h2 : (f ⟨j.val, by omega⟩).val < (f last).val <;>
        simp [h1, h2] at hgi
      · exact hgi
      · have hne : (f ⟨j.val, by omega⟩).val ≠ (f last).val := fun heq =>
          hhit ⟨j, Fin.ext heq⟩
        omega
      · have hne : (f ⟨i.val, by omega⟩).val ≠ (f last).val := fun heq =>
          hhit ⟨i, Fin.ext heq⟩
        omega
      · have hne1 : (f ⟨i.val, by omega⟩).val ≠ (f last).val := fun heq =>
          hhit ⟨i, Fin.ext heq⟩
        have hne2 : (f ⟨j.val, by omega⟩).val ≠ (f last).val := fun heq =>
          hhit ⟨j, Fin.ext heq⟩
        omega

theorem fin_pigeonhole {k : Nat} (f : Nat → Fin k) :
    ∃ i j : Nat, i < j ∧ f i = f j := by
  rcases fin_pigeonhole_aux k (fun i => f i.val) with ⟨i, j, hlt, heq⟩
  exact ⟨i.val, j.val, hlt, heq⟩

/-- Outcome uniqueness: a position cannot simultaneously have two distinct outcomes. -/
theorem hasOutcome_unique {G : PartizanGame} {M : List Nat} {o1 o2 : Outcome}
    (h1 : HasOutcome G M o1) (h2 : HasOutcome G M o2) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp [HasOutcome] at h1 h2
  all_goals first | rfl | exact absurd h1.1 h2.1 | exact absurd h2.1 h1.1 | exact absurd h1.2 h2.2 | exact absurd h2.2 h1.2

/-- Helper: `AllPos` on `List.replicate n h`. -/
private theorem allPos_replicate {n h : Nat} (hh : h ≥ 1) : AllPos (List.replicate n h) := by
  intro x hx
  rw [List.mem_replicate] at hx
  rw [hx.2]
  exact hh

/-- Generic Myhill–Nerode No-DFA theorem from a separating two-heap witness `(hPos, hNeg)`. -/
theorem no_dfa_of_witness (G : PartizanGame) (hPos hNeg : Nat)
    (hPos_pos : hPos ≥ 1) (hNeg_pos : hNeg ≥ 1)
    (hsep : ∀ n m : Nat, n ≥ 1 → m ≥ 1 →
      (HasOutcome G (List.replicate n hPos ++ List.replicate m hNeg) Outcome.L ↔ n ≥ m)) :
    ∀ (k : Nat) (d : DFA (Fin k)), ¬ (∀ M, AllPos M → HasOutcome G M (d.eval M)) := by
  intro k d hdec
  rcases fin_pigeonhole (fun i => d.run d.start (List.replicate (i + 1) hPos)) with ⟨i, j, hlt, hst⟩
  let M1 := List.replicate (i + 1) hPos ++ List.replicate (j + 1) hNeg
  let M2 := List.replicate (j + 1) hPos ++ List.replicate (j + 1) hNeg
  have hpos1 : AllPos M1 := allPos_append.mpr ⟨allPos_replicate hPos_pos, allPos_replicate hNeg_pos⟩
  have hpos2 : AllPos M2 := allPos_append.mpr ⟨allPos_replicate hPos_pos, allPos_replicate hNeg_pos⟩
  have heval : d.eval M1 = d.eval M2 := by
    simp only [DFA.eval, M1, M2, DFA.run_append, hst]
  have hL2 : HasOutcome G M2 Outcome.L :=
    (hsep (j + 1) (j + 1) (by omega) (by omega)).mpr (by omega)
  have hout2 : d.eval M2 = Outcome.L := by
    have h2 := hdec M2 hpos2
    exact hasOutcome_unique h2 hL2
  have hout1 : d.eval M1 = Outcome.L := heval.trans hout2
  have hL1 : HasOutcome G M1 Outcome.L := by
    have h1 := hdec M1 hpos1
    rwa [hout1] at h1
  have hge := (hsep (i + 1) (j + 1) (by omega) (by omega)).mp hL1
  omega

/-! ## Helper Lemmas for Replicate Counts and Sums -/

private theorem countBool_replicate (p : Nat → Bool) (n h : Nat) :
    countBool p (List.replicate n h) = if p h then n else 0 := by
  induction n with
  | zero => simp [countBool]
  | succ k ih =>
    simp [List.replicate_succ, countBool, ih]
    cases p h <;> simp <;> omega

private theorem sumNat_replicate (f : Nat → Nat) (n h : Nat) :
    sumNat f (List.replicate n h) = n * f h := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp [List.replicate_succ, sumNat, ih, Nat.succ_mul]
    omega

private theorem hasBig_replicate_of_pos (spec : SPASpec) {n h : Nat}
    (hn : n ≥ 1) (hb : spec.isBig h = true) : hasBig spec (List.replicate n h) := by
  refine ⟨h, ?_, hb⟩
  rw [List.mem_replicate]
  exact ⟨by omega, rfl⟩

/-- If `hasBig spec M` holds and `spaOutcome` agrees with `G`, then
    `HasOutcome G M Outcome.L ↔ W spec M ≥ 0`. -/
private theorem hasOutcome_L_iff_of_hasBig (G : PartizanGame) (spec : SPASpec)
    (hcls : ∀ M, AllPos M → HasOutcome G M (spaOutcome spec M))
    {M : List Nat} (hp : AllPos M) (hb : hasBig spec M) :
    HasOutcome G M Outcome.L ↔ W spec M ≥ 0 := by
  have hM := hcls M hp
  constructor
  · intro hL
    have heq := hasOutcome_unique hM hL
    unfold spaOutcome at heq
    have hnb : ¬ (¬ hasBig spec M ∧ par spec M = 0 ∧ qCount spec M = 0) :=
      fun h => h.1 hb
    simp [hnb] at heq
    by_cases hge : W spec M ≥ 0
    · exact hge
    · have h := heq (by omega)
      split at h <;> cases h
  · intro hge
    have heq : spaOutcome spec M = Outcome.L := by
      unfold spaOutcome
      have hnb : ¬ (¬ hasBig spec M ∧ par spec M = 0 ∧ qCount spec M = 0) :=
        fun h => h.1 hb
      simp [hnb, hge]
    rwa [heq] at hM

/-! ## Witness `W` Computations for Families I, II, III -/

private theorem witness_fam1 (n m : Nat) (hn : n ≥ 1) (_hm : m ≥ 1) :
    hasBig specFam1 (List.replicate n 6 ++ List.replicate m 3) ∧
    W specFam1 (List.replicate n 6 ++ List.replicate m 3) = (n : Int) - (m : Int) := by
  constructor
  · exact ⟨6, List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), by simp [specFam1]⟩
  · unfold W sSum qCount par
    rw [sumNat_append, countBool_append, countBool_append,
        sumNat_replicate, countBool_replicate, countBool_replicate,
        sumNat_replicate, countBool_replicate, countBool_replicate]
    simp [specFam1]

private theorem witness_fam2 (n m : Nat) (hn : n ≥ 1) (_hm : m ≥ 1) :
    hasBig specFam2 (List.replicate n 5 ++ List.replicate m 2) ∧
    W specFam2 (List.replicate n 5 ++ List.replicate m 2) = (n : Int) - (m : Int) := by
  constructor
  · exact ⟨5, List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), by simp [specFam2]⟩
  · unfold W sSum qCount par
    rw [sumNat_append, countBool_append, countBool_append,
        sumNat_replicate, countBool_replicate, countBool_replicate,
        sumNat_replicate, countBool_replicate, countBool_replicate]
    simp [specFam2]

private theorem witness_fam3 (n m : Nat) (hn : n ≥ 1) (_hm : m ≥ 1) :
    hasBig specFam3 (List.replicate n 4 ++ List.replicate m 2) ∧
    W specFam3 (List.replicate n 4 ++ List.replicate m 2) = (n : Int) - (m : Int) := by
  constructor
  · exact ⟨4, List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), by simp [specFam3]⟩
  · unfold W sSum qCount par
    rw [sumNat_append, countBool_append, countBool_append,
        sumNat_replicate, countBool_replicate, countBool_replicate,
        sumNat_replicate, countBool_replicate, countBool_replicate]
    simp [specFam3]

/-! ## Theorem 3(a): No Outcome DFA for All 6 Games -/

theorem no_dfa_045_022 : ∀ (k : Nat) (d : DFA (Fin k)),
    ¬ (∀ M, AllPos M → HasOutcome game_045_022 M (d.eval M)) :=
  no_dfa_of_witness game_045_022 6 3 (by omega) (by omega) (fun n m hn hm => by
    have ⟨hb, hw⟩ := witness_fam1 n m hn hm
    have hpos : AllPos (List.replicate n 6 ++ List.replicate m 3) :=
      allPos_append.mpr ⟨allPos_replicate (by omega), allPos_replicate (by omega)⟩
    rw [hasOutcome_L_iff_of_hasBig game_045_022 specFam1 thm_045_022 hpos hb, hw]
    omega)

theorem no_dfa_045_023 : ∀ (k : Nat) (d : DFA (Fin k)),
    ¬ (∀ M, AllPos M → HasOutcome game_045_023 M (d.eval M)) :=
  no_dfa_of_witness game_045_023 6 3 (by omega) (by omega) (fun n m hn hm => by
    have ⟨hb, hw⟩ := witness_fam1 n m hn hm
    have hpos : AllPos (List.replicate n 6 ++ List.replicate m 3) :=
      allPos_append.mpr ⟨allPos_replicate (by omega), allPos_replicate (by omega)⟩
    rw [hasOutcome_L_iff_of_hasBig game_045_023 specFam1 thm_045_023 hpos hb, hw]
    omega)

theorem no_dfa_047_022 : ∀ (k : Nat) (d : DFA (Fin k)),
    ¬ (∀ M, AllPos M → HasOutcome game_047_022 M (d.eval M)) :=
  no_dfa_of_witness game_047_022 6 3 (by omega) (by omega) (fun n m hn hm => by
    have ⟨hb, hw⟩ := witness_fam1 n m hn hm
    have hpos : AllPos (List.replicate n 6 ++ List.replicate m 3) :=
      allPos_append.mpr ⟨allPos_replicate (by omega), allPos_replicate (by omega)⟩
    rw [hasOutcome_L_iff_of_hasBig game_047_022 specFam1 thm_047_022 hpos hb, hw]
    omega)

theorem no_dfa_047_023 : ∀ (k : Nat) (d : DFA (Fin k)),
    ¬ (∀ M, AllPos M → HasOutcome game_047_023 M (d.eval M)) :=
  no_dfa_of_witness game_047_023 6 3 (by omega) (by omega) (fun n m hn hm => by
    have ⟨hb, hw⟩ := witness_fam1 n m hn hm
    have hpos : AllPos (List.replicate n 6 ++ List.replicate m 3) :=
      allPos_append.mpr ⟨allPos_replicate (by omega), allPos_replicate (by omega)⟩
    rw [hasOutcome_L_iff_of_hasBig game_047_023 specFam1 thm_047_023 hpos hb, hw]
    omega)

theorem no_dfa_057_033 : ∀ (k : Nat) (d : DFA (Fin k)),
    ¬ (∀ M, AllPos M → HasOutcome game_057_033 M (d.eval M)) :=
  no_dfa_of_witness game_057_033 5 2 (by omega) (by omega) (fun n m hn hm => by
    have ⟨hb, hw⟩ := witness_fam2 n m hn hm
    have hpos : AllPos (List.replicate n 5 ++ List.replicate m 2) :=
      allPos_append.mpr ⟨allPos_replicate (by omega), allPos_replicate (by omega)⟩
    rw [hasOutcome_L_iff_of_hasBig game_057_033 specFam2 thm_057_033 hpos hb, hw]
    omega)

theorem no_dfa_057_031 : ∀ (k : Nat) (d : DFA (Fin k)),
    ¬ (∀ M, AllPos M → HasOutcome game_057_031 M (d.eval M)) :=
  no_dfa_of_witness game_057_031 4 2 (by omega) (by omega) (fun n m hn hm => by
    have ⟨hb, hw⟩ := witness_fam3 n m hn hm
    have hpos : AllPos (List.replicate n 4 ++ List.replicate m 2) :=
      allPos_append.mpr ⟨allPos_replicate (by omega), allPos_replicate (by omega)⟩
    rw [hasOutcome_L_iff_of_hasBig game_057_031 specFam3 thm_057_031 hpos hb, hw]
    omega)

/-! ## Theorem 3(b): No Single-Heap Outcome `R` (Outside the Budgetary Hierarchy) -/

private theorem no_single_heap_R_of_W_ge (G : PartizanGame) (spec : SPASpec)
    (hcls : ∀ M, AllPos M → HasOutcome G M (spaOutcome spec M))
    (hw : ∀ h : Nat, h ≥ 1 → W spec [h] ≥ -1) :
    ∀ h : Nat, h ≥ 1 → ¬ HasOutcome G [h] Outcome.R := by
  intro h hh hR
  have hpos : AllPos [h] := allPos_cons.mpr ⟨hh, allPos_nil⟩
  have heq := hasOutcome_unique (hcls [h] hpos) hR
  have hwge := hw h hh
  unfold spaOutcome at heq
  by_cases hp : ¬ hasBig spec [h] ∧ par spec [h] = 0 ∧ qCount spec [h] = 0
  · simp [hp] at heq
  · simp [hp] at heq
    by_cases h0 : W spec [h] ≥ 0
    · simp [h0] at heq
    · simp [h0] at heq
      have : W spec [h] = -1 := by omega
      simp [this] at heq

theorem no_single_heap_R_045_022 : ∀ h : Nat, h ≥ 1 → ¬ HasOutcome game_045_022 [h] Outcome.R :=
  no_single_heap_R_of_W_ge game_045_022 specFam1 thm_045_022 (by
    intro h hh
    unfold W sSum qCount par
    simp [specFam1, sumNat, countBool]
    split <;> split <;> split <;> omega)

theorem no_single_heap_R_045_023 : ∀ h : Nat, h ≥ 1 → ¬ HasOutcome game_045_023 [h] Outcome.R :=
  no_single_heap_R_of_W_ge game_045_023 specFam1 thm_045_023 (by
    intro h hh
    unfold W sSum qCount par
    simp [specFam1, sumNat, countBool]
    split <;> split <;> split <;> omega)

theorem no_single_heap_R_047_022 : ∀ h : Nat, h ≥ 1 → ¬ HasOutcome game_047_022 [h] Outcome.R :=
  no_single_heap_R_of_W_ge game_047_022 specFam1 thm_047_022 (by
    intro h hh
    unfold W sSum qCount par
    simp [specFam1, sumNat, countBool]
    split <;> split <;> split <;> omega)

theorem no_single_heap_R_047_023 : ∀ h : Nat, h ≥ 1 → ¬ HasOutcome game_047_023 [h] Outcome.R :=
  no_single_heap_R_of_W_ge game_047_023 specFam1 thm_047_023 (by
    intro h hh
    unfold W sSum qCount par
    simp [specFam1, sumNat, countBool]
    split <;> split <;> split <;> omega)

theorem no_single_heap_R_057_033 : ∀ h : Nat, h ≥ 1 → ¬ HasOutcome game_057_033 [h] Outcome.R :=
  no_single_heap_R_of_W_ge game_057_033 specFam2 thm_057_033 (by
    intro h hh
    unfold W sSum qCount par
    simp [specFam2, sumNat, countBool]
    split <;> split <;> split <;> omega)

theorem no_single_heap_R_057_031 : ∀ h : Nat, h ≥ 1 → ¬ HasOutcome game_057_031 [h] Outcome.R :=
  no_single_heap_R_of_W_ge game_057_031 specFam3 thm_057_031 (by
    intro h hh
    unfold W sSum qCount par
    simp [specFam3, sumNat, countBool]
    split <;> split <;> split <;> omega)

end PartizanOctal
