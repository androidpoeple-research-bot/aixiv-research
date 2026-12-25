import UpStarOctal.Core
import UpStarOctal.UpStarSPA
import UpStarOctal.Games

namespace UpStarOctal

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

private theorem allPos_replicate {n h : Nat} (hh : h ≥ 1) : AllPos (List.replicate n h) := by
  intro x hx
  rw [List.mem_replicate] at hx
  rw [hx.2]
  exact hh

/-- Generic Myhill–Nerode No-DFA theorem from a separating two-heap witness `(hPos, hNeg)`
    where `n * (hPos) + m * (hNeg)` has outcome `L` iff `n ≥ m + 2`. -/
theorem no_dfa_of_witness_ge2 (G : PartizanGame) (hPos hNeg : Nat)
    (hPos_pos : hPos ≥ 1) (hNeg_pos : hNeg ≥ 1)
    (hsep : ∀ n m : Nat, n ≥ 1 → m ≥ 1 →
      (HasOutcome G (List.replicate n hPos ++ List.replicate m hNeg) Outcome.L ↔ n ≥ m + 2)) :
    ∀ (k : Nat) (d : DFA (Fin k)), ¬ (∀ M, AllPos M → HasOutcome G M (d.eval M)) := by
  intro k d hdec
  rcases fin_pigeonhole (fun i => d.run d.start (List.replicate (i + 1) hPos)) with ⟨i, j, hlt, hst⟩
  let p1 := List.replicate (i + 1) hPos ++ [hPos]
  let p2 := List.replicate (j + 1) hPos ++ [hPos]
  have hp_eq : d.run d.start p1 = d.run d.start p2 := by
    simp only [p1, p2, DFA.run_append, hst]
  let A := p1 ++ List.replicate j hNeg
  let B := p2 ++ List.replicate j hNeg
  have rep_snoc : ∀ (n : Nat), List.replicate n hPos ++ [hPos] = List.replicate (n + 1) hPos := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  have hA_eq : A = List.replicate (i + 2) hPos ++ List.replicate j hNeg := by
    simp only [A, p1, rep_snoc (i + 1)]
  have hB_eq : B = List.replicate (j + 2) hPos ++ List.replicate j hNeg := by
    simp only [B, p2, rep_snoc (j + 1)]
  have hposA : AllPos A := by
    rw [hA_eq]; exact allPos_append.mpr ⟨allPos_replicate hPos_pos, allPos_replicate hNeg_pos⟩
  have hposB : AllPos B := by
    rw [hB_eq]; exact allPos_append.mpr ⟨allPos_replicate hPos_pos, allPos_replicate hNeg_pos⟩
  have heval : d.eval A = d.eval B := by
    simp only [DFA.eval, A, B, DFA.run_append, hp_eq]
  have hLB : HasOutcome G B Outcome.L := by
    rw [hB_eq]
    exact (hsep (j + 2) j (by omega) (by omega)).mpr (by omega)
  have houtB : d.eval B = Outcome.L := hasOutcome_unique (hdec B hposB) hLB
  have houtA : d.eval A = Outcome.L := heval.trans houtB
  have hLA : HasOutcome G A Outcome.L := by
    have h1 := hdec A hposA
    rwa [houtA] at h1
  rw [hA_eq] at hLA
  have hge := (hsep (i + 2) j (by omega) (by omega)).mp hLA
  omega

/-- Helper: when `cVal spec M = 0`, `HasOutcome G M .L ↔ W spec M ≥ 2`. -/
private theorem hasOutcome_L_iff_W_ge2_of_c0 (G : PartizanGame) (spec : UpStarSpec)
    (hcls : ∀ M, AllPos M → HasOutcome G M (upStarOutcome spec M))
    {M : List Nat} (hp : AllPos M) (hc0 : cVal spec M = 0)
    (hpar : par spec M = (W spec M % 2 != 0)) :
    HasOutcome G M Outcome.L ↔ W spec M ≥ 2 := by
  have hM := hcls M hp
  constructor
  · intro hL
    have heq := hasOutcome_unique hM hL
    unfold upStarOutcome at heq
    dsimp only at heq
    rw [hc0, hpar] at heq
    by_cases h2 : W spec M ≥ 2
    · exact h2
    · by_cases h1 : W spec M = 1
      · simp [h1] at heq
      · simp [h2, h1] at heq
        by_cases hR : W spec M ≤ -2 ∨ W spec M = -1 ∧ W spec M % 2 = 0 <;> simp [hR] at heq <;> by_cases h0 : W spec M = 0 ∧ W spec M % 2 = 0 <;> simp [h0] at heq
  · intro h2
    have heq : upStarOutcome spec M = Outcome.L := by
      unfold upStarOutcome
      dsimp only
      have hne0 : ¬ (W spec M = 0 ∧ par spec M = false ∧ cVal spec M = 0) := by omega
      have hL : W spec M ≥ 2 ∨ (W spec M = 1 ∧ (par spec M = false ∨ cVal spec M ≥ 2)) ∨
          (W spec M = 0 ∧ par spec M = false ∧ cVal spec M ≥ 1) := Or.inl h2
      simp [hne0, hL]
    rwa [heq] at hM

/-! ## Theorem 3(a): No Outcome DFA for `0.53:0.31` and `0.55:0.31` -/

theorem no_dfa_053_031 : ∀ (k : Nat) (d : DFA (Fin k)),
    ¬ (∀ M, AllPos M → HasOutcome game_053_031 M (d.eval M)) :=
  no_dfa_of_witness_ge2 game_053_031 5 2 (by omega) (by omega) (fun n m hn hm => by
    let M := List.replicate n 5 ++ List.replicate m 2
    have hpos : AllPos M := allPos_append.mpr ⟨allPos_replicate (by omega), allPos_replicate (by omega)⟩
    have hW : W spec_053_031 M = (n : Int) - (m : Int) := by
      simp [M, W_append, W_replicate, spec_053_031, w53]; omega
    have ho : ones spec_053_031 M = 0 := by
      simp [M, ones_append, ones_replicate, spec_053_031]
    have hc : cVal spec_053_031 M = 0 := by
      unfold cVal; simp [M, rawC_append, rawC_replicate, spec_053_031]
    have hp : par spec_053_031 M = (W spec_053_031 M % 2 != 0) := by
      unfold par; simp [ho]
    have hcls : ∀ L, AllPos L → HasOutcome game_053_031 L (upStarOutcome spec_053_031 L) :=
      fun L hL => (thm_053_031 L hL).2.2
    rw [hasOutcome_L_iff_W_ge2_of_c0 game_053_031 spec_053_031 hcls hpos hc hp, hW]
    omega)

theorem no_dfa_055_031 : ∀ (k : Nat) (d : DFA (Fin k)),
    ¬ (∀ M, AllPos M → HasOutcome game_055_031 M (d.eval M)) :=
  no_dfa_of_witness_ge2 game_055_031 6 2 (by omega) (by omega) (fun n m hn hm => by
    let M := List.replicate n 6 ++ List.replicate m 2
    have hpos : AllPos M := allPos_append.mpr ⟨allPos_replicate (by omega), allPos_replicate (by omega)⟩
    have hW : W spec_055_031 M = (n : Int) - (m : Int) := by
      simp [M, W_append, W_replicate, spec_055_031, w55]; omega
    have ho : ones spec_055_031 M = 0 := by
      simp [M, ones_append, ones_replicate, spec_055_031]
    have hc : cVal spec_055_031 M = 0 := by
      unfold cVal; simp [M, rawC_append, rawC_replicate, spec_055_031]
    have hp : par spec_055_031 M = (W spec_055_031 M % 2 != 0) := by
      unfold par; simp [ho]
    have hcls : ∀ L, AllPos L → HasOutcome game_055_031 L (upStarOutcome spec_055_031 L) :=
      fun L hL => (thm_055_031 L hL).2.2
    rw [hasOutcome_L_iff_W_ge2_of_c0 game_055_031 spec_055_031 hcls hpos hc hp, hW]
    omega)

/-! ## Theorem 3(b): No Single-Heap Outcome `R` (Outside the Budgetary Hierarchy) -/

private theorem no_single_heap_R_of_upstar (G : PartizanGame) (spec : UpStarSpec)
    (hcls : ∀ M, AllPos M → HasOutcome G M (upStarOutcome spec M))
    (hw : ∀ h : Nat, h ≥ 1 → W spec [h] ≥ -1)
    (hneg : ∀ h : Nat, h ≥ 1 → W spec [h] = -1 → par spec [h] = true) :
    ∀ h : Nat, h ≥ 1 → ¬ HasOutcome G [h] Outcome.R := by
  intro h hh hR
  have hpos : AllPos [h] := allPos_cons.mpr ⟨hh, allPos_nil⟩
  have heq := hasOutcome_unique (hcls [h] hpos) hR
  have hwge := hw h hh
  unfold upStarOutcome at heq
  dsimp only at heq
  by_cases hP : W spec [h] = 0 ∧ par spec [h] = false ∧ cVal spec [h] = 0
  · simp [hP] at heq
  · simp [hP] at heq
    by_cases hL : W spec [h] ≥ 2 ∨ (W spec [h] = 1 ∧ (par spec [h] = false ∨ cVal spec [h] ≥ 2)) ∨
        (W spec [h] = 0 ∧ par spec [h] = false ∧ cVal spec [h] ≥ 1)
    · simp [hL] at heq
    · simp [hL] at heq
      by_cases hRcond : W spec [h] ≤ -2 ∨ (W spec [h] = -1 ∧ par spec [h] = false)
      · rcases hRcond with hle2 | ⟨heq1, hpf⟩
        · omega
        · have hpt := hneg h hh heq1
          rw [hpf] at hpt; cases hpt
      · exact hRcond (Or.inr (heq (by omega)))

theorem no_single_heap_R_053_031 : ∀ h : Nat, h ≥ 1 → ¬ HasOutcome game_053_031 [h] Outcome.R :=
  no_single_heap_R_of_upstar game_053_031 spec_053_031
    (fun M hM => (thm_053_031 M hM).2.2)
    (fun h hh => by
      match h with
      | 0 => omega
      | 1 | 2 | 3 => simp [W, spec_053_031, w53]
      | h' + 4 => simp [W, spec_053_031, w53])
    (fun h hh hw => by
      match h with
      | 0 => omega
      | 1 | 3 => simp [W, spec_053_031, w53] at hw
      | 2 => simp [par, W, ones, spec_053_031, w53]
      | h' + 4 => simp [W, spec_053_031, w53] at hw)

theorem no_single_heap_R_055_031 : ∀ h : Nat, h ≥ 1 → ¬ HasOutcome game_055_031 [h] Outcome.R :=
  no_single_heap_R_of_upstar game_055_031 spec_055_031
    (fun M hM => (thm_055_031 M hM).2.2)
    (fun h hh => by
      match h with
      | 0 => omega
      | 1 | 2 | 3 | 4 => simp [W, spec_055_031, w55]
      | h' + 5 => simp [W, spec_055_031, w55])
    (fun h hh hw => by
      match h with
      | 0 => omega
      | 1 | 3 | 4 => simp [W, spec_055_031, w55] at hw
      | 2 => simp [par, W, ones, spec_055_031, w55]
      | h' + 5 => simp [W, spec_055_031, w55] at hw)

end UpStarOctal
