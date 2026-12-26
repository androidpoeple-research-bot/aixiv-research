import Octal33SPA.Core
import Octal33SPA.Game055033
import Octal33SPA.Game053033

namespace Octal33SPA

/-- A deterministic finite automaton (DFA) classifier over the positive-heap alphabet
    with finite state space `Fin K`. -/
structure FiniteStateClassifier (K : Nat) where
  init   : Fin K
  step   : Fin K → Nat → Fin K
  accept : Fin K → Outcome

def FiniteStateClassifier.runFrom {K : Nat} (A : FiniteStateClassifier K) (q : Fin K) : List Nat → Fin K
  | [] => q
  | h :: hs => A.runFrom (A.step q h) hs

def FiniteStateClassifier.run {K : Nat} (A : FiniteStateClassifier K) (xs : List Nat) : Fin K :=
  A.runFrom A.init xs

theorem FiniteStateClassifier.runFrom_append {K : Nat} (A : FiniteStateClassifier K)
    (q : Fin K) (xs ys : List Nat) :
    A.runFrom q (xs ++ ys) = A.runFrom (A.runFrom q xs) ys := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => simp [FiniteStateClassifier.runFrom, ih]

theorem FiniteStateClassifier.run_append {K : Nat} (A : FiniteStateClassifier K)
    (xs ys : List Nat) :
    A.run (xs ++ ys) = A.runFrom (A.run xs) ys := by
  exact A.runFrom_append A.init xs ys

/-- Pure-`Init` pigeonhole principle: any map `f : Nat → Fin K` collides on `0 ≤ i < j ≤ K`. -/
theorem pigeonhole_fin {K : Nat} (f : Nat → Fin K) :
    ∃ i j, i < j ∧ f i = f j := by
  -- Induction on K
  induction K with
  | zero => exact Fin.elim0 (f 0)
  | succ k ih =>
    by_cases hlast : ∃ a b, a < b ∧ f a = ⟨k, Nat.lt_succ_self k⟩ ∧ f b = ⟨k, Nat.lt_succ_self k⟩
    · rcases hlast with ⟨a, b, hab, ha, hb⟩
      exact ⟨a, b, hab, ha.trans hb.symm⟩
    · -- At most one index maps to `k`; shift past it to get a map into `Fin k`
      by_cases hex : ∃ m, f m = ⟨k, Nat.lt_succ_self k⟩
      · rcases hex with ⟨m, hm⟩
        have hlt : ∀ n, (f (m + 1 + n)).val < k := by
          intro n
          have hne : f (m + 1 + n) ≠ ⟨k, Nat.lt_succ_self k⟩ := fun heq =>
            hlast ⟨m, m + 1 + n, by omega, hm, heq⟩
          have hle := (f (m + 1 + n)).isLt
          have hv : (f (m + 1 + n)).val ≠ k := fun h => hne (Fin.ext h)
          omega
        let g : Nat → Fin k := fun n => ⟨(f (m + 1 + n)).val, hlt n⟩
        rcases ih g with ⟨i, j, hij, hge⟩
        refine ⟨m + 1 + i, m + 1 + j, by omega, Fin.ext ?_⟩
        have hv : (g i).val = (g j).val := congrArg Fin.val hge; exact hv
      · have hlt : ∀ n, (f n).val < k := by
          intro n
          have hne : f n ≠ ⟨k, Nat.lt_succ_self k⟩ := fun heq => hex ⟨n, heq⟩
          have hle := (f n).isLt
          have hv : (f n).val ≠ k := fun h => hne (Fin.ext h)
          omega
        let g : Nat → Fin k := fun n => ⟨(f n).val, hlt n⟩
        rcases ih g with ⟨i, j, hij, hge⟩
        have hv : (g i).val = (g j).val := congrArg Fin.val hge; exact ⟨i, j, hij, Fin.ext hv⟩

theorem allPos_replicate (n h : Nat) (hh : h ≥ 1) : AllPos (List.replicate n h) := by
  induction n with
  | zero => exact allPos_nil
  | succ k ih => exact allPos_cons.mpr ⟨hh, ih⟩

theorem W55_replicate (n h : Nat) : W55 (List.replicate n h) = (n : Int) * w55 h := by
  induction n with
  | zero => simp [W55]
  | succ k ih =>
    simp only [List.replicate_succ, W55, ih]
    rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, Int.add_mul, Int.one_mul, Int.add_comm]

theorem P55_replicate_even (n h : Nat) : P55 (List.replicate (2 * n) h) = false := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [this, List.replicate_succ, List.replicate_succ]
    simp [P55, ih]

theorem C55_replicate_9_pos {n : Nat} (hn : n ≥ 1) : C55 (List.replicate (2 * n) 9) = true := by
  cases n with
  | zero => omega
  | succ k =>
    have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [this, List.replicate_succ]
    simp [C55, c55]

theorem W53_replicate (n h : Nat) : W53 (List.replicate n h) = (n : Int) * w53 h := by
  induction n with
  | zero => simp [W53]
  | succ k ih =>
    simp only [List.replicate_succ, W53, ih]
    rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, Int.add_mul, Int.one_mul, Int.add_comm]

theorem P53_replicate_ne1 (n h : Nat) (h1 : h ≠ 1) : P53 (List.replicate n h) = false := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, P53, p53, h1, ih]

theorem N3_replicate_ne3 (n h : Nat) (h3 : h ≠ 3) : N3 (List.replicate n h) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, N3, h3, ih]

theorem H6_replicate_lt6 (n h : Nat) (h6 : h < 6) : H6 (List.replicate n h) = false := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, H6, ih]; omega

/-- **Theorem 3(a) for `0.55:0.33`**: No finite-state DFA classifies `0.55:0.33`. -/
theorem no_dfa_055_033 (K : Nat) (A : FiniteStateClassifier K) :
    ¬ (∀ M, AllPos M → HasOutcome game055033 M (A.accept (A.run M))) := by
  intro hcorr
  let pref : Nat → List Nat := fun m => List.replicate (2 * m) 9
  rcases pigeonhole_fin (fun m => A.run (pref m)) with ⟨i, j, hij, hcol⟩
  let suf : List Nat := List.replicate (2 * j) 2
  have hrunEq : A.run (pref i ++ suf) = A.run (pref j ++ suf) := by
    rw [FiniteStateClassifier.run_append, FiniteStateClassifier.run_append, hcol]
  have hp1 : AllPos (pref i ++ suf) :=
    allPos_append.mpr ⟨allPos_replicate _ 9 (by omega), allPos_replicate _ 2 (by omega)⟩
  have hp2 : AllPos (pref j ++ suf) :=
    allPos_append.mpr ⟨allPos_replicate _ 9 (by omega), allPos_replicate _ 2 (by omega)⟩
  have ho1 : HasOutcome game055033 (pref i ++ suf) Outcome.R := by
    have h := thm_055_033 (pref i ++ suf) hp1
    have hW : W55 (pref i ++ suf) ≤ -2 := by
      simp [pref, suf, W55_append, W55_replicate, w55]; omega
    have hcl : classify55 (W55 (pref i ++ suf)) (P55 (pref i ++ suf)) (C55 (pref i ++ suf)) = Outcome.R := by
      unfold classify55
      have h1 : ¬ (W55 (pref i ++ suf) ≥ 1) := by omega
      have h2 : ¬ (W55 (pref i ++ suf) = 0) := by omega
      have h3 : ¬ (W55 (pref i ++ suf) = -1) := by omega
      simp [h1, h2, h3]
    rw [hcl] at h; exact h
  have ho2 : HasOutcome game055033 (pref j ++ suf) Outcome.L := by
    have h := thm_055_033 (pref j ++ suf) hp2
    have hW : W55 (pref j ++ suf) = 0 := by
      simp [pref, suf, W55_append, W55_replicate, w55]; omega
    have hP : P55 (pref j ++ suf) = false := by
      simp [pref, suf, P55_append, P55_replicate_even]
    have hC : C55 (pref j ++ suf) = true := by
      simp [pref, suf, C55_append, C55_replicate_9_pos (by omega : j ≥ 1)]
    have hcl : classify55 (W55 (pref j ++ suf)) (P55 (pref j ++ suf)) (C55 (pref j ++ suf)) = Outcome.L := by
      rw [hW, hP, hC]; decide
    rw [hcl] at h; exact h
  have ha1 := hasOutcome_unique ho1 (hcorr (pref i ++ suf) hp1)
  have ha2 := hasOutcome_unique ho2 (hcorr (pref j ++ suf) hp2)
  rw [hrunEq] at ha1
  have : Outcome.R = Outcome.L := ha1.trans ha2.symm
  cases this

/-- **Theorem 3(a) for `0.53:0.33`**: No finite-state DFA classifies `0.53:0.33`. -/
theorem no_dfa_053_033 (K : Nat) (A : FiniteStateClassifier K) :
    ¬ (∀ M, AllPos M → HasOutcome game053033 M (A.accept (A.run M))) := by
  intro hcorr
  let pref : Nat → List Nat := fun m => List.replicate m 5
  rcases pigeonhole_fin (fun m => A.run (pref m)) with ⟨i, j, hij, hcol⟩
  let suf : List Nat := List.replicate j 2
  have hrunEq : A.run (pref i ++ suf) = A.run (pref j ++ suf) := by
    rw [FiniteStateClassifier.run_append, FiniteStateClassifier.run_append, hcol]
  have hp1 : AllPos (pref i ++ suf) :=
    allPos_append.mpr ⟨allPos_replicate _ 5 (by omega), allPos_replicate _ 2 (by omega)⟩
  have hp2 : AllPos (pref j ++ suf) :=
    allPos_append.mpr ⟨allPos_replicate _ 5 (by omega), allPos_replicate _ 2 (by omega)⟩
  have ho2 : HasOutcome game053033 (pref j ++ suf) Outcome.P := by
    have h := thm_053_033 (pref j ++ suf) hp2
    have hW : W53 (pref j ++ suf) = 0 := by
      simp [pref, suf, W53_append, W53_replicate, w53]; omega
    have hP : P53 (pref j ++ suf) = false := by
      simp [pref, suf, P53_append, P53_replicate_ne1 _ 5 (by omega), P53_replicate_ne1 _ 2 (by omega)]
    have hN : N3 (pref j ++ suf) = 0 := by
      simp [pref, suf, N3_append, N3_replicate_ne3 _ 5 (by omega), N3_replicate_ne3 _ 2 (by omega)]
    have hH : H6 (pref j ++ suf) = false := by
      simp [pref, suf, H6_append, H6_replicate_lt6 _ 5 (by omega), H6_replicate_lt6 _ 2 (by omega)]
    have hcl : classify53 (W53 (pref j ++ suf)) (P53 (pref j ++ suf)) (N3 (pref j ++ suf)) (H6 (pref j ++ suf)) = Outcome.P := by
      rw [hW, hP, hN, hH]; decide
    rw [hcl] at h; exact h
  have ho1_ne_P : ¬ HasOutcome game053033 (pref i ++ suf) Outcome.P := by
    intro hP
    have h := thm_053_033 (pref i ++ suf) hp1
    have hEq := hasOutcome_unique hP h
    have hW : W53 (pref i ++ suf) ≤ -1 := by
      simp [pref, suf, W53_append, W53_replicate, w53]; omega
    have hH : H6 (pref i ++ suf) = false := by
      simp [pref, suf, H6_append, H6_replicate_lt6 _ 5 (by omega), H6_replicate_lt6 _ 2 (by omega)]
    have hne : classify53 (W53 (pref i ++ suf)) (P53 (pref i ++ suf)) (N3 (pref i ++ suf)) (H6 (pref i ++ suf)) ≠ Outcome.P := by
      unfold classify53
      rw [hH]
      have h1 : ¬ (W53 (pref i ++ suf) ≥ 2) := by omega
      have h2 : ¬ (W53 (pref i ++ suf) = 1) := by omega
      have h3 : ¬ (W53 (pref i ++ suf) = 0) := by omega
      simp only [Bool.false_eq_true, ite_false, h1, h2, h3]
      by_cases hm1 : W53 (pref i ++ suf) = -1
      · simp only [hm1, ite_true]
        cases P53 (pref i ++ suf) <;> decide
      · simp only [hm1, ite_false]; decide
    exact hne hEq.symm
  have ha2 := hasOutcome_unique ho2 (hcorr (pref j ++ suf) hp2)
  have h1 := hcorr (pref i ++ suf) hp1
  rw [hrunEq, ← ha2] at h1
  exact ho1_ne_P h1

end Octal33SPA
