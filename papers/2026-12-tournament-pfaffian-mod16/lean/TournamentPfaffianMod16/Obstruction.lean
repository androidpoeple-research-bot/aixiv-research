import TournamentPfaffianMod16.Core
import TournamentPfaffianMod16.Mod8

namespace TournamentPfaffianMod16

/-! ### Helper lemmas for Kendall–Babington Smith and near-regular obstruction -/

theorem finSumNat_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSumNat n (fun i => c * f i) = c * finSumNat n f := by
  induction n with
  | zero => simp [finSumNat]
  | succ n ih =>
    simp only [finSumNat, ih, Nat.mul_add]

theorem finSumNat_lt_count (n : Nat) :
    2 * finSumNat n (fun i => finSumNat n (fun j => if i.val < j.val then 1 else 0)) =
    n * (n - 1) := by
  induction n with
  | zero => simp [finSumNat]
  | succ n ih =>
    have hinner : ∀ i : Fin n,
        finSumNat (n + 1) (fun j : Fin (n + 1) => if i.castSucc.val < j.val then 1 else 0) =
        finSumNat n (fun j : Fin n => if i.val < j.val then 1 else 0) + 1 := by
      intro i
      simp only [finSumNat, Fin.val_castSucc]
      have hlt : i.val < n := i.isLt
      simp [hlt]
    have hlast : finSumNat (n + 1) (fun j : Fin (n + 1) => if n < j.val then 1 else 0) = 0 := by
      rw [finSumNat_congr (g := fun _ => 0)]
      · exact finSumNat_zero
      · intro j; have : ¬ (n < j.val) := by omega
        simp [this]
    have hstep :
        finSumNat (n + 1) (fun i => finSumNat (n + 1) (fun j => if i.val < j.val then 1 else 0)) =
        finSumNat n (fun i => finSumNat (n + 1) (fun j => if i.castSucc.val < j.val then 1 else 0)) +
        finSumNat (n + 1) (fun j => if n < j.val then 1 else 0) := rfl
    rw [hstep, hlast, Nat.add_zero, finSumNat_congr hinner, finSumNat_add, finSumNat_const]
    have hmul : 2 * (finSumNat n (fun i => finSumNat n (fun j => if i.val < j.val then 1 else 0)) + n * 1) =
        2 * finSumNat n (fun i => finSumNat n (fun j => if i.val < j.val then 1 else 0)) + 2 * n := by
      omega
    rw [hmul, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_comm (m + 1) m]
      exact (Nat.add_mul m 2 (m + 1)).symm

theorem finSumNat_lt3_count (n : Nat) :
    6 * finSumNat n (fun i =>
      finSumNat n (fun j =>
        finSumNat n (fun l => if i.val < j.val ∧ j.val < l.val then 1 else 0))) =
    n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp [finSumNat]
  | succ n ih =>
    have hsplit_l : ∀ (i j : Fin n),
        finSumNat (n + 1) (fun l : Fin (n + 1) =>
          if i.castSucc.val < j.castSucc.val ∧ j.castSucc.val < l.val then 1 else 0) =
        finSumNat n (fun l : Fin n => if i.val < j.val ∧ j.val < l.val then 1 else 0) +
        (if i.val < j.val then 1 else 0) := by
      intro i j
      simp only [finSumNat, Fin.val_castSucc]
      have hj : j.val < n := j.isLt
      by_cases hij : i.val < j.val
      · simp [hij, hj]
      · simp [hij]
    have hlast_j : ∀ (i : Fin n),
        finSumNat (n + 1) (fun l : Fin (n + 1) =>
          if i.castSucc.val < n ∧ n < l.val then 1 else 0) = 0 := by
      intro i
      rw [finSumNat_congr (g := fun _ => 0)]
      · exact finSumNat_zero
      · intro l; have : ¬ (n < l.val) := by omega
        simp [this]
    have hlast_i :
        finSumNat (n + 1) (fun j : Fin (n + 1) =>
          finSumNat (n + 1) (fun l : Fin (n + 1) =>
            if n < j.val ∧ j.val < l.val then 1 else 0)) = 0 := by
      rw [finSumNat_congr (g := fun _ => 0)]
      · exact finSumNat_zero
      · intro j
        have : ¬ (n < j.val) := by omega
        rw [finSumNat_congr (g := fun _ => 0)]
        · exact finSumNat_zero
        · intro l; simp [this]
    have hstep_i : ∀ (i : Fin n),
        finSumNat (n + 1) (fun j : Fin (n + 1) =>
          finSumNat (n + 1) (fun l : Fin (n + 1) =>
            if i.castSucc.val < j.val ∧ j.val < l.val then 1 else 0)) =
        finSumNat n (fun j : Fin n =>
          finSumNat n (fun l : Fin n => if i.val < j.val ∧ j.val < l.val then 1 else 0)) +
        finSumNat n (fun j : Fin n => if i.val < j.val then 1 else 0) := by
      intro i
      have hs :
          finSumNat (n + 1) (fun j : Fin (n + 1) =>
            finSumNat (n + 1) (fun l : Fin (n + 1) =>
              if i.castSucc.val < j.val ∧ j.val < l.val then 1 else 0)) =
          finSumNat n (fun j : Fin n =>
            finSumNat (n + 1) (fun l : Fin (n + 1) =>
              if i.castSucc.val < j.castSucc.val ∧ j.castSucc.val < l.val then 1 else 0)) +
          finSumNat (n + 1) (fun l : Fin (n + 1) =>
            if i.castSucc.val < n ∧ n < l.val then 1 else 0) := rfl
      rw [hs, hlast_j i, Nat.add_zero, finSumNat_congr (hsplit_l i), finSumNat_add]
    have hstep :
        finSumNat (n + 1) (fun i => finSumNat (n + 1) (fun j => finSumNat (n + 1) (fun l =>
          if i.val < j.val ∧ j.val < l.val then 1 else 0))) =
        finSumNat n (fun i => finSumNat (n + 1) (fun j => finSumNat (n + 1) (fun l =>
          if i.castSucc.val < j.val ∧ j.val < l.val then 1 else 0))) +
        finSumNat (n + 1) (fun j => finSumNat (n + 1) (fun l =>
          if n < j.val ∧ j.val < l.val then 1 else 0)) := rfl
    rw [hstep, hlast_i, Nat.add_zero, finSumNat_congr hstep_i, finSumNat_add]
    have h2 := finSumNat_lt_count n
    have hmul : 6 * (finSumNat n (fun i => finSumNat n (fun j => finSumNat n (fun l =>
          if i.val < j.val ∧ j.val < l.val then 1 else 0))) +
          finSumNat n (fun i => finSumNat n (fun j => if i.val < j.val then 1 else 0))) =
        6 * finSumNat n (fun i => finSumNat n (fun j => finSumNat n (fun l =>
          if i.val < j.val ∧ j.val < l.val then 1 else 0))) +
        3 * (2 * finSumNat n (fun i => finSumNat n (fun j => if i.val < j.val then 1 else 0))) := by
      omega
    rw [hmul, ih, h2]
    cases n with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ r =>
        have hs1 : r + 1 + 1 - 1 = r + 1 := by omega
        have hs2 : r + 1 + 1 - 2 = r := by omega
        have hs3 : r + 1 + 1 + 1 - 1 = r + 2 := by omega
        have hs4 : r + 1 + 1 + 1 - 2 = r + 1 := by omega
        rw [hs1, hs2, hs3, hs4]
        have heq1 : (r + 2) * (r + 1) * r + 3 * ((r + 2) * (r + 1)) =
            (r + 2) * (r + 1) * (r + 3) := by
          rw [Nat.mul_comm 3 ((r + 2) * (r + 1)), ← Nat.mul_add]
        have heq2 : (r + 2) * (r + 1) * (r + 3) = (r + 3) * (r + 2) * (r + 1) := by
          calc (r + 2) * (r + 1) * (r + 3)
              = (r + 3) * ((r + 2) * (r + 1)) := Nat.mul_comm _ _
            _ = (r + 3) * (r + 2) * (r + 1) := (Nat.mul_assoc _ _ _).symm
        exact Eq.trans heq1 heq2

/-- For a fixed vertex `v`, `2 * (# of pairs x < y with S v x = 1 ∧ S v y = 1) = d(v) * (d(v) - 1)`. -/
theorem outDeg_pairs_count {n : Nat} (S : Mat n) (v : Fin n) :
    2 * finSumNat n (fun x =>
      finSumNat n (fun y => if x.val < y.val ∧ S v x = 1 ∧ S v y = 1 then 1 else 0)) =
    outDeg n S v * (outDeg n S v - 1) := by
  suffices hgen : ∀ (m : Nat) (p : Fin m → Prop) [DecidablePred p],
      2 * finSumNat m (fun x => finSumNat m (fun y => if x.val < y.val ∧ p x ∧ p y then 1 else 0)) =
      finSumNat m (fun x => if p x then 1 else 0) * (finSumNat m (fun x => if p x then 1 else 0) - 1) by
    exact hgen n (fun x => S v x = 1)
  intro m p _
  induction m with
  | zero => simp [finSumNat]
  | succ m ih =>
    let p' : Fin m → Prop := fun x => p x.castSucc
    have hinner : ∀ x : Fin m,
        finSumNat (m + 1) (fun y : Fin (m + 1) => if x.castSucc.val < y.val ∧ p x.castSucc ∧ p y then 1 else 0) =
        finSumNat m (fun y : Fin m => if x.val < y.val ∧ p' x ∧ p' y then 1 else 0) +
        (if p' x ∧ p ⟨m, Nat.lt_succ_self m⟩ then 1 else 0) := by
      intro x
      simp only [finSumNat, Fin.val_castSucc, p']
      have hx : x.val < m := x.isLt
      by_cases hp1 : p x.castSucc <;> by_cases hp2 : p ⟨m, Nat.lt_succ_self m⟩ <;> simp [hx, hp1, hp2]
    have hlast :
        finSumNat (m + 1) (fun y : Fin (m + 1) => if m < y.val ∧ p ⟨m, Nat.lt_succ_self m⟩ ∧ p y then 1 else 0) = 0 := by
      rw [finSumNat_congr (g := fun _ => 0)]
      · exact finSumNat_zero
      · intro y; have : ¬ (m < y.val) := by omega
        simp [this]
    have hstepL :
        finSumNat (m + 1) (fun x => finSumNat (m + 1) (fun y => if x.val < y.val ∧ p x ∧ p y then 1 else 0)) =
        finSumNat m (fun x => finSumNat (m + 1) (fun y => if x.castSucc.val < y.val ∧ p x.castSucc ∧ p y then 1 else 0)) +
        finSumNat (m + 1) (fun y => if m < y.val ∧ p ⟨m, Nat.lt_succ_self m⟩ ∧ p y then 1 else 0) := rfl
    have hstepR :
        finSumNat (m + 1) (fun x => if p x then 1 else 0) =
        finSumNat m (fun x => if p' x then 1 else 0) + (if p ⟨m, Nat.lt_succ_self m⟩ then 1 else 0) := rfl
    rw [hstepL, hlast, Nat.add_zero, finSumNat_congr hinner, finSumNat_add, hstepR]
    have hih := ih p'
    by_cases hpm : p ⟨m, Nat.lt_succ_self m⟩
    · have hadd : finSumNat m (fun x => if p' x ∧ p ⟨m, Nat.lt_succ_self m⟩ then 1 else 0) =
          finSumNat m (fun x => if p' x then 1 else 0) := by
        apply finSumNat_congr; intro x; simp [hpm]
      rw [hadd]
      simp only [hpm, ↓reduceIte]
      have hmul : 2 * (finSumNat m (fun x => finSumNat m (fun y => if x.val < y.val ∧ p' x ∧ p' y then 1 else 0)) +
            finSumNat m (fun x => if p' x then 1 else 0)) =
          2 * finSumNat m (fun x => finSumNat m (fun y => if x.val < y.val ∧ p' x ∧ p' y then 1 else 0)) +
          2 * finSumNat m (fun x => if p' x then 1 else 0) := by omega
      rw [hmul, hih]
      generalize finSumNat m (fun x => if p' x then 1 else 0) = D
      cases D with
      | zero => simp
      | succ d =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_comm (d + 1) d]
        exact (Nat.add_mul d 2 (d + 1)).symm
    · have hadd : finSumNat m (fun x => if p' x ∧ p ⟨m, Nat.lt_succ_self m⟩ then 1 else 0) = 0 := by
        rw [finSumNat_congr (g := fun _ => 0)]
        · exact finSumNat_zero
        · intro x; simp [hpm]
      rw [hadd, Nat.add_zero]
      simp only [hpm, ↓reduceIte, Nat.add_zero]
      exact hih

/-- Sum of all out-degrees in a tournament on `n` vertices equals `n * (n - 1) / 2` (doubled). -/
theorem sum_outDeg_twice {n : Nat} (S : Mat n) (hS : IsTournament n S) :
    2 * finSumNat n (fun v => outDeg n S v) = n * (n - 1) := by
  rcases hS with ⟨hdiag, hskew, hpm⟩
  have hpair : ∀ i j : Fin n,
      (if S i j = 1 then 1 else 0) + (if S j i = 1 then 1 else 0) =
      (if i.val < j.val then 1 else 0) + (if j.val < i.val then 1 else 0) := by
    intro i j
    by_cases heq : i = j
    · subst heq; simp [hdiag]
    · have hne_val : i.val ≠ j.val := fun h => heq (Fin.ext h)
      rcases hpm i j heq with h1 | h1
      · have hji : S j i = -1 := by have := hskew j i; omega
        by_cases hlt : i.val < j.val
        · have hgt : ¬ j.val < i.val := by omega
          simp [h1, hji, hlt, hgt]
        · have hgt : j.val < i.val := by omega
          simp [h1, hji, hlt, hgt]
      · have hji : S j i = 1 := by have := hskew j i; omega
        by_cases hlt : i.val < j.val
        · have hgt : ¬ j.val < i.val := by omega
          simp [h1, hji, hlt, hgt]
        · have hgt : j.val < i.val := by omega
          simp [h1, hji, hlt, hgt]
  have hsum_eq :
      finSumNat n (fun i => finSumNat n (fun j => (if S i j = 1 then 1 else 0) + (if S j i = 1 then 1 else 0))) =
      finSumNat n (fun i => finSumNat n (fun j => (if i.val < j.val then 1 else 0) + (if j.val < i.val then 1 else 0))) := by
    apply finSumNat_congr; intro i; apply finSumNat_congr; intro j; exact hpair i j
  have hlhs :
      finSumNat n (fun i => finSumNat n (fun j => (if S i j = 1 then 1 else 0) + (if S j i = 1 then 1 else 0))) =
      2 * finSumNat n (fun v => outDeg n S v) := by
    have h1 : ∀ i : Fin n,
        finSumNat n (fun j => (if S i j = 1 then 1 else 0) + (if S j i = 1 then 1 else 0)) =
        finSumNat n (fun j => if S i j = 1 then 1 else 0) +
        finSumNat n (fun j => if S j i = 1 then 1 else 0) :=
      fun i => finSumNat_add _ _
    rw [finSumNat_congr h1, finSumNat_add]
    rw [finSumNat_swap (fun i j => if S j i = 1 then 1 else 0)]
    have : finSumNat n (fun i => finSumNat n (fun j => if S i j = 1 then 1 else 0)) =
        finSumNat n (fun v => outDeg n S v) := rfl
    rw [this]; omega
  have hrhs :
      finSumNat n (fun i => finSumNat n (fun j => (if i.val < j.val then 1 else 0) + (if j.val < i.val then 1 else 0))) =
      n * (n - 1) := by
    have h1 : ∀ i : Fin n,
        finSumNat n (fun j => (if i.val < j.val then 1 else 0) + (if j.val < i.val then 1 else 0)) =
        finSumNat n (fun j => if i.val < j.val then 1 else 0) +
        finSumNat n (fun j => if j.val < i.val then 1 else 0) :=
      fun i => finSumNat_add _ _
    rw [finSumNat_congr h1, finSumNat_add]
    rw [finSumNat_swap (fun i j => if j.val < i.val then 1 else 0)]
    have hlt := finSumNat_lt_count n
    omega
  rw [← hlhs, hsum_eq, hrhs]

/-- Kendall–Babington Smith identity:
    `6 * c3(S) + 3 * ∑_v d(v)(d(v) - 1) = n(n - 1)(n - 2)`. -/
theorem kendall_babington_smith {n : Nat} (S : Mat n) (hS : IsTournament n S) :
    6 * c3Count n S + 3 * finSumNat n (fun v => outDeg n S v * (outDeg n S v - 1)) =
    n * (n - 1) * (n - 2) := by
  rcases hS with ⟨hdiag, hskew, hpm⟩
  have htriple : ∀ i j l : Fin n,
      (if i.val < j.val ∧ j.val < l.val then 1 else 0) =
      (if i.val < j.val ∧ j.val < l.val ∧
          ((S i j = 1 ∧ S j l = 1 ∧ S i l = -1) ∨
           (S i j = -1 ∧ S j l = -1 ∧ S i l = 1)) then 1 else 0) +
      ((if i.val < j.val ∧ j.val < l.val ∧ S i j = 1 ∧ S i l = 1 then 1 else 0) +
       ((if i.val < j.val ∧ j.val < l.val ∧ S j i = 1 ∧ S j l = 1 then 1 else 0) +
        (if i.val < j.val ∧ j.val < l.val ∧ S l i = 1 ∧ S l j = 1 then 1 else 0))) := by
    intro i j l
    by_cases h1 : i.val < j.val
    · by_cases h2 : j.val < l.val
      · have hij : i ≠ j := fun h => by subst h; omega
        have hjl : j ≠ l := fun h => by subst h; omega
        have hil : i ≠ l := fun h => by subst h; omega
        have hji := hskew j i
        have hli := hskew l i
        have hlj := hskew l j
        rcases hpm i j hij with s1 | s1 <;>
        rcases hpm j l hjl with s2 | s2 <;>
        rcases hpm i l hil with s3 | s3 <;>
        · simp only [h1, h2, true_and]
          rw [hji, hli, hlj, s1, s2, s3]
          decide
      · simp [h1, h2]
    · simp [h1]
  have hsum_all :
      finSumNat n (fun i => finSumNat n (fun j => finSumNat n (fun l =>
        if i.val < j.val ∧ j.val < l.val then 1 else 0))) =
      c3Count n S +
      (finSumNat n (fun i => finSumNat n (fun j => finSumNat n (fun l =>
        if i.val < j.val ∧ j.val < l.val ∧ S i j = 1 ∧ S i l = 1 then 1 else 0))) +
       (finSumNat n (fun i => finSumNat n (fun j => finSumNat n (fun l =>
        if i.val < j.val ∧ j.val < l.val ∧ S j i = 1 ∧ S j l = 1 then 1 else 0))) +
        finSumNat n (fun i => finSumNat n (fun j => finSumNat n (fun l =>
        if i.val < j.val ∧ j.val < l.val ∧ S l i = 1 ∧ S l j = 1 then 1 else 0))))) := by
    have step1 : ∀ i j : Fin n,
        finSumNat n (fun l => if i.val < j.val ∧ j.val < l.val then 1 else 0) =
        finSumNat n (fun l => if i.val < j.val ∧ j.val < l.val ∧
            ((S i j = 1 ∧ S j l = 1 ∧ S i l = -1) ∨ (S i j = -1 ∧ S j l = -1 ∧ S i l = 1)) then 1 else 0) +
        (finSumNat n (fun l => if i.val < j.val ∧ j.val < l.val ∧ S i j = 1 ∧ S i l = 1 then 1 else 0) +
         (finSumNat n (fun l => if i.val < j.val ∧ j.val < l.val ∧ S j i = 1 ∧ S j l = 1 then 1 else 0) +
          finSumNat n (fun l => if i.val < j.val ∧ j.val < l.val ∧ S l i = 1 ∧ S l j = 1 then 1 else 0))) := by
      intro i j
      rw [finSumNat_congr (htriple i j), finSumNat_add, finSumNat_add, finSumNat_add]
    have step2 : ∀ i : Fin n,
        finSumNat n (fun j => finSumNat n (fun l => if i.val < j.val ∧ j.val < l.val then 1 else 0)) =
        finSumNat n (fun j => finSumNat n (fun l => if i.val < j.val ∧ j.val < l.val ∧
            ((S i j = 1 ∧ S j l = 1 ∧ S i l = -1) ∨ (S i j = -1 ∧ S j l = -1 ∧ S i l = 1)) then 1 else 0)) +
        (finSumNat n (fun j => finSumNat n (fun l => if i.val < j.val ∧ j.val < l.val ∧ S i j = 1 ∧ S i l = 1 then 1 else 0)) +
         (finSumNat n (fun j => finSumNat n (fun l => if i.val < j.val ∧ j.val < l.val ∧ S j i = 1 ∧ S j l = 1 then 1 else 0)) +
          finSumNat n (fun j => finSumNat n (fun l => if i.val < j.val ∧ j.val < l.val ∧ S l i = 1 ∧ S l j = 1 then 1 else 0)))) := by
      intro i
      rw [finSumNat_congr (step1 i), finSumNat_add, finSumNat_add, finSumNat_add]
    rw [finSumNat_congr step2, finSumNat_add, finSumNat_add, finSumNat_add]
    rfl
  have hsrc :
      finSumNat n (fun i => finSumNat n (fun j => finSumNat n (fun l =>
        if i.val < j.val ∧ j.val < l.val ∧ S i j = 1 ∧ S i l = 1 then 1 else 0))) +
      (finSumNat n (fun i => finSumNat n (fun j => finSumNat n (fun l =>
        if i.val < j.val ∧ j.val < l.val ∧ S j i = 1 ∧ S j l = 1 then 1 else 0))) +
       finSumNat n (fun i => finSumNat n (fun j => finSumNat n (fun l =>
        if i.val < j.val ∧ j.val < l.val ∧ S l i = 1 ∧ S l j = 1 then 1 else 0)))) =
      finSumNat n (fun v => finSumNat n (fun x => finSumNat n (fun y =>
        if x.val < y.val ∧ S v x = 1 ∧ S v y = 1 then 1 else 0))) := by
    have ht2 :
        finSumNat n (fun i => finSumNat n (fun j => finSumNat n (fun l =>
          if i.val < j.val ∧ j.val < l.val ∧ S j i = 1 ∧ S j l = 1 then 1 else 0))) =
        finSumNat n (fun v => finSumNat n (fun x => finSumNat n (fun y =>
          if x.val < v.val ∧ v.val < y.val ∧ S v x = 1 ∧ S v y = 1 then 1 else 0))) := by
      rw [finSumNat_swap]
    have ht3 :
        finSumNat n (fun i => finSumNat n (fun j => finSumNat n (fun l =>
          if i.val < j.val ∧ j.val < l.val ∧ S l i = 1 ∧ S l j = 1 then 1 else 0))) =
        finSumNat n (fun v => finSumNat n (fun x => finSumNat n (fun y =>
          if x.val < y.val ∧ y.val < v.val ∧ S v x = 1 ∧ S v y = 1 then 1 else 0))) := by
      have s1 : ∀ i : Fin n,
          finSumNat n (fun j => finSumNat n (fun l =>
            if i.val < j.val ∧ j.val < l.val ∧ S l i = 1 ∧ S l j = 1 then 1 else 0)) =
          finSumNat n (fun l => finSumNat n (fun j =>
            if i.val < j.val ∧ j.val < l.val ∧ S l i = 1 ∧ S l j = 1 then 1 else 0)) :=
        fun i => finSumNat_swap _
      rw [finSumNat_congr s1, finSumNat_swap]
    rw [ht2, ht3]
    rw [← finSumNat_add, ← finSumNat_add]
    apply finSumNat_congr; intro v
    rw [← finSumNat_add, ← finSumNat_add]
    apply finSumNat_congr; intro x
    rw [← finSumNat_add, ← finSumNat_add]
    apply finSumNat_congr; intro y
    by_cases hxy : x.val < y.val ∧ S v x = 1 ∧ S v y = 1
    · rcases hxy with ⟨h1, h2, h3⟩
      have hne_vx : v ≠ x := by intro h; subst h; have := hdiag v; omega
      have hne_vy : v ≠ y := by intro h; subst h; have := hdiag v; omega
      have hvx : v.val ≠ x.val := fun h => hne_vx (Fin.ext h)
      have hvy : v.val ≠ y.val := fun h => hne_vy (Fin.ext h)
      by_cases c1 : v.val < x.val
      · have c2 : ¬ x.val < v.val := by omega
        have c3 : ¬ y.val < v.val := by omega
        simp [h1, h2, h3, c1, c2, c3]
      · by_cases c2 : v.val < y.val
        · have c1' : x.val < v.val := by omega
          have c3 : ¬ y.val < v.val := by omega
          simp [h1, h2, h3, c1, c1', c2, c3]
        · have c3 : y.val < v.val := by omega
          simp [h1, h2, h3, c1, c2, c3]
    · by_cases h1 : v.val < x.val ∧ x.val < y.val ∧ S v x = 1 ∧ S v y = 1
      · exfalso; exact hxy ⟨h1.2.1, h1.2.2.1, h1.2.2.2⟩
      · by_cases h2 : x.val < v.val ∧ v.val < y.val ∧ S v x = 1 ∧ S v y = 1
        · exfalso; exact hxy ⟨by omega, h2.2.2.1, h2.2.2.2⟩
        · by_cases h3 : x.val < y.val ∧ y.val < v.val ∧ S v x = 1 ∧ S v y = 1
          · exfalso; exact hxy ⟨h3.1, h3.2.2.1, h3.2.2.2⟩
          · simp [hxy, h2, h3]
  rw [hsrc] at hsum_all
  have hpairs : 2 * finSumNat n (fun v => finSumNat n (fun x => finSumNat n (fun y =>
        if x.val < y.val ∧ S v x = 1 ∧ S v y = 1 then 1 else 0))) =
      finSumNat n (fun v => outDeg n S v * (outDeg n S v - 1)) := by
    rw [← finSumNat_mul_left]
    apply finSumNat_congr; intro v
    exact outDeg_pairs_count S v
  have hlt3 := finSumNat_lt3_count n
  omega

/-- Product of two consecutive natural numbers is even. -/
theorem mul_succ_even (m : Nat) : (m * (m + 1)) % 2 = 0 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
      rw [Nat.mul_add, Nat.mul_comm (m + 1) m, Nat.mul_comm (m + 1) 2]
    rw [h]; omega

/-- Product of three consecutive natural numbers is divisible by 6. -/
theorem mul_three_consec_div6 (m : Nat) : (m * (m + 1) * (m + 2)) % 6 = 0 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : (m + 1) * (m + 2) * (m + 3) = m * (m + 1) * (m + 2) + 3 * ((m + 1) * (m + 2)) := by
      calc (m + 1) * (m + 2) * (m + 3)
          = (m + 1) * (m + 2) * m + (m + 1) * (m + 2) * 3 := Nat.mul_add _ m 3
        _ = m * ((m + 1) * (m + 2)) + 3 * ((m + 1) * (m + 2)) := by
            rw [Nat.mul_comm ((m + 1) * (m + 2)) m, Nat.mul_comm ((m + 1) * (m + 2)) 3]
        _ = m * (m + 1) * (m + 2) + 3 * ((m + 1) * (m + 2)) := by
            rw [Nat.mul_assoc]
    have heven : ((m + 1) * (m + 2)) % 2 = 0 := mul_succ_even (m + 1)
    rw [h]; omega

/-- Every near-regular tournament on `2*k` vertices has an even number of directed 3-cycles,
    specifically `6 * c3(S) = 2 * k * (k - 1) * (k + 1)`. -/
theorem near_regular_c3_even (k : Nat) (S : Mat (2 * k))
    (hS : IsTournament (2 * k) S) (hnr : IsNearRegular k S) :
    c3Count (2 * k) S % 2 = 0 := by
  cases k with
  | zero =>
    simp [c3Count, finSumNat]
  | succ m =>
    have hkbs := kendall_babington_smith S hS
    have hsum := sum_outDeg_twice S hS
    have hquad : ∀ v : Fin (2 * (m + 1)),
        outDeg (2 * (m + 1)) S v * (outDeg (2 * (m + 1)) S v - 1) + 2 * m * m =
        m * (m - 1) + 2 * m * outDeg (2 * (m + 1)) S v := by
      intro v
      rcases hnr v with hd | hd
      · simp only [Nat.add_sub_cancel] at hd
        rw [hd]
      · rw [hd]
        simp only [Nat.add_sub_cancel]
        cases m with
        | zero => simp
        | succ r =>
          simp only [Nat.add_sub_cancel]
          have e1 : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by
            have h1 : (r + 2) * (r + 1) = r * (r + 1) + 2 * (r + 1) := Nat.add_mul r 2 (r + 1)
            rw [Nat.mul_comm r (r + 1)] at h1
            exact h1
          have e2 : 2 * (r + 1) * (r + 1 + 1) = 2 * (r + 1) * (r + 1) + 2 * (r + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          omega
    have hsum_quad :
        finSumNat (2 * (m + 1)) (fun v => outDeg (2 * (m + 1)) S v * (outDeg (2 * (m + 1)) S v - 1)) +
        2 * (m + 1) * (2 * m * m) =
        2 * (m + 1) * (m * (m - 1)) + 2 * m * finSumNat (2 * (m + 1)) (fun v => outDeg (2 * (m + 1)) S v) := by
      have h1 :
          finSumNat (2 * (m + 1)) (fun v =>
            outDeg (2 * (m + 1)) S v * (outDeg (2 * (m + 1)) S v - 1) + 2 * m * m) =
          finSumNat (2 * (m + 1)) (fun v =>
            m * (m - 1) + 2 * m * outDeg (2 * (m + 1)) S v) :=
        finSumNat_congr hquad
      rw [finSumNat_add, finSumNat_const, finSumNat_add, finSumNat_const, finSumNat_mul_left] at h1
      exact h1
    have hsum_d : 2 * m * finSumNat (2 * (m + 1)) (fun v => outDeg (2 * (m + 1)) S v) =
        m * (2 * (m + 1) * (2 * (m + 1) - 1)) := by
      calc 2 * m * finSumNat (2 * (m + 1)) (fun v => outDeg (2 * (m + 1)) S v)
          = m * (2 * finSumNat (2 * (m + 1)) (fun v => outDeg (2 * (m + 1)) S v)) := by
            rw [Nat.mul_comm 2 m, Nat.mul_assoc]
        _ = m * (2 * (m + 1) * (2 * (m + 1) - 1)) := by rw [hsum]
    rw [hsum_d] at hsum_quad
    have hdd : finSumNat (2 * (m + 1)) (fun v => outDeg (2 * (m + 1)) S v * (outDeg (2 * (m + 1)) S v - 1)) =
        2 * (m + 1) * m * m := by
      have haux : 2 * (m + 1) * (m * (m - 1)) + m * (2 * (m + 1) * (2 * (m + 1) - 1)) =
          2 * (m + 1) * m * m + 2 * (m + 1) * (2 * m * m) := by
        cases m with
        | zero => simp
        | succ r =>
          simp only [Nat.add_sub_cancel]
          have hsub : 2 * (r + 1 + 1) - 1 = 2 * r + 3 := by omega
          rw [hsub]
          generalize 2 * (r + 1 + 1) = A
          have e1 : A * ((r + 1) * r) + (r + 1) * (A * (2 * r + 3)) =
              A * ((r + 1) * r + (r + 1) * (2 * r + 3)) := by
            rw [Nat.mul_left_comm (r + 1) A (2 * r + 3), ← Nat.mul_add]
          have e2 : (r + 1) * r + (r + 1) * (2 * r + 3) = 3 * ((r + 1) * (r + 1)) := by
            rw [← Nat.mul_add]
            have : r + (2 * r + 3) = 3 * (r + 1) := by omega
            rw [this, Nat.mul_left_comm]
          have e3 : A * (r + 1) * (r + 1) + A * (2 * (r + 1) * (r + 1)) =
              A * (3 * ((r + 1) * (r + 1))) := by
            have a1 : A * (r + 1) * (r + 1) = A * ((r + 1) * (r + 1)) := Nat.mul_assoc _ _ _
            have a2 : 2 * (r + 1) * (r + 1) = 2 * ((r + 1) * (r + 1)) := Nat.mul_assoc _ _ _
            rw [a1, a2, ← Nat.mul_add]
            have : (r + 1) * (r + 1) + 2 * ((r + 1) * (r + 1)) = 3 * ((r + 1) * (r + 1)) := by omega
            rw [this]
          rw [e1, e2, e3]
      omega
    rw [hdd] at hkbs
    have hc3_6 : 6 * c3Count (2 * (m + 1)) S = 2 * m * (m + 1) * (m + 2) := by
      have hsub1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have hsub2 : 2 * (m + 1) - 2 = 2 * m := by omega
      rw [hsub1, hsub2] at hkbs
      have hexpand : 2 * (m + 1) * (2 * m + 1) * (2 * m) =
          2 * m * (m + 1) * (m + 2) + 3 * (2 * (m + 1) * m * m) := by
        have l1 : 2 * (m + 1) * (2 * m + 1) * (2 * m) = 2 * m * (m + 1) * (4 * m + 2) := by
          calc 2 * (m + 1) * (2 * m + 1) * (2 * m)
              = (2 * m) * (2 * (m + 1) * (2 * m + 1)) := Nat.mul_comm _ _
            _ = (2 * m) * ((m + 1) * (2 * (2 * m + 1))) := by
                congr 1; rw [Nat.mul_assoc, Nat.mul_left_comm 2 (m + 1) (2 * m + 1)]
            _ = 2 * m * (m + 1) * (2 * (2 * m + 1)) := (Nat.mul_assoc _ _ _).symm
            _ = 2 * m * (m + 1) * (4 * m + 2) := by congr 1; omega
        have r1 : 3 * (2 * (m + 1) * m * m) = 2 * m * (m + 1) * (3 * m) := by
          calc 3 * (2 * (m + 1) * m * m)
              = (2 * (m + 1) * m) * (3 * m) := by
                rw [Nat.mul_comm 3, Nat.mul_assoc, Nat.mul_comm m 3]
            _ = (2 * m * (m + 1)) * (3 * m) := by
                congr 1; rw [Nat.mul_assoc, Nat.mul_comm (m + 1) m, ← Nat.mul_assoc]
        rw [l1, r1, ← Nat.mul_add]
        congr 1; omega
      omega
    have hdiv6 := mul_three_consec_div6 m
    have hdiv12 : (2 * m * (m + 1) * (m + 2)) % 12 = 0 := by
      have hassoc : 2 * m * (m + 1) * (m + 2) = 2 * (m * (m + 1) * (m + 2)) := by
        calc 2 * m * (m + 1) * (m + 2)
            = (2 * (m * (m + 1))) * (m + 2) := by rw [Nat.mul_assoc 2 m (m + 1)]
          _ = 2 * (m * (m + 1) * (m + 2)) := by rw [Nat.mul_assoc 2 (m * (m + 1)) (m + 2)]
      rw [hassoc]
      omega
    omega

/-! ### Theorem 2: Half-Spectrum Obstruction & Strict Containment -/

/-- Theorem 2a (Even-`c3` Half-Spectrum Obstruction):
    Every tournament `S` on `2*k` vertices with `c3(S) ≡ 0 (mod 2)` satisfies
    `pf(S) ≡ ±1 (mod 8)` and `pf(S)^2 ≡ 1 (mod 16)`. -/
theorem c3_even_pf_mod8 (k : Nat) (S : Mat (2 * k)) (hS : IsTournament (2 * k) S)
    (heven : c3Count (2 * k) S % 2 = 0) :
    ((pf k S - 1) % 8 = 0 ∨ (pf k S + 1) % 8 = 0) ∧
    (pf k S * pf k S - 1) % 16 = 0 := by
  have h8 := pf_mod8 k S hS
  have h16 := pf_sq_mod16 k S hS
  have hc : (c3Count (2 * k) S : Int) % 2 = 0 := by omega
  constructor
  · simp only [signPow] at h8
    split at h8
    · left; omega
    · right; omega
  · omega

/-- Theorem 2b (Near-Regular Half-Spectrum Obstruction):
    Every near-regular tournament on `2*k` vertices satisfies
    `pf(S) ≡ ±1 (mod 8)` (forbidding all `±3 (mod 8)`) and `pf(S)^2 ≡ 1 (mod 16)`. -/
theorem near_regular_pf_mod8 (k : Nat) (S : Mat (2 * k))
    (hS : IsTournament (2 * k) S) (hnr : IsNearRegular k S) :
    ((pf k S - 1) % 8 = 0 ∨ (pf k S + 1) % 8 = 0) ∧
    (pf k S * pf k S - 1) % 16 = 0 :=
  c3_even_pf_mod8 k S hS (near_regular_c3_even k S hS hnr)

/-- Theorem 2c (Universal Strict Containment Witness):
    For every `k ≥ 2`, flipping arc `(0, 2)` in the transitive tournament `U_{2k}`
    yields a tournament with `pf = 3` (hence `det = 9 ≡ 9 (mod 16)`), proving
    `D_nr(2k) ⊊ D(2k)` for all `k ≥ 2`. -/
theorem flip02_trans_pf_eq_three (k : Nat) (hk : 2 ≤ k) :
    pf k (flipMat (transMat (2 * k)) ⟨0, by omega⟩ ⟨2, by omega⟩) = 3 := by
  cases k with
  | zero => omega
  | succ m =>
    let u0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    let u2 : Fin (2 * (m + 1)) := ⟨2, by omega⟩
    have h02 : u0.val < u2.val := by simp [u0, u2]
    have hflip := pf_flip m (transMat (2 * (m + 1))) u0 u2 h02
    have hdel : delTwo (transMat (2 * (m + 1))) u0 u2 = transMat (2 * m) :=
      delTwo_transMat (n := 2 * m) (u := u0) (v := u2) h02
    rw [hdel, pf_trans (m + 1), pf_trans m] at hflip
    have hS02 : transMat (2 * (m + 1)) u0 u2 = 1 := by
      simp [transMat, u0, u2]
    have hsign : signPow (u2.val - u0.val - 1) = -1 := by simp [signPow, u0, u2]
    rw [hS02, hsign] at hflip
    change pf (m + 1) (flipMat (transMat (2 * (m + 1))) u0 u2) = 3
    omega

end TournamentPfaffianMod16
