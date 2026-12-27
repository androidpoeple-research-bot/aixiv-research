import TournamentPfaffianMod16.Core
import TournamentPfaffianMod16.Mod8
import TournamentPfaffianMod16.Mod16

namespace TournamentPfaffianMod16

/-! ### Skew-Symmetric Matrices, Double-Sum Cancellation, and Adjacent Transpositions -/

/-- Predicate that `A : Mat n` is skew-symmetric (`A i i = 0` and `A i j = -A j i`). -/
def IsSkew (n : Nat) (A : Mat n) : Prop :=
  (∀ i : Fin n, A i i = 0) ∧ (∀ i j : Fin n, A i j = - A j i)

theorem isTournament_isSkew {n : Nat} {S : Mat n} (hS : IsTournament n S) : IsSkew n S :=
  ⟨hS.1, hS.2.1⟩

/-- Helper: if `f : Fin n → Int` is everywhere zero, `finSum n f = 0`. -/
theorem finSum_eq_zero {n : Nat} {f : Fin n → Int} (h : ∀ i, f i = 0) :
    finSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩, Int.add_zero]

/-- Helper: `finSum n` commutes with negation. -/
theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum n (fun i => - f i) = - finSum n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, ih (fun i => f i.castSucc)]
    omega

/-- Helper: `finSum n` is invariant under swapping two adjacent indices `q` and `q+1`. -/
theorem finSum_swap_adj {n : Nat} (q : Nat) (hq : q + 1 < n) (f : Fin n → Int) :
    finSum n (fun i =>
      if i.val = q then f ⟨q + 1, hq⟩
      else if i.val = q + 1 then f ⟨q, Nat.lt_of_succ_lt hq⟩
      else f i) = finSum n f := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [finSum]
    by_cases hm : q + 1 = m
    · subst hm
      simp only [finSum]
      have h1 : ∀ i : Fin q,
          (if i.castSucc.castSucc.val = q then f ⟨q + 1, hq⟩
           else if i.castSucc.castSucc.val = q + 1 then f ⟨q, Nat.lt_of_succ_lt hq⟩
           else f i.castSucc.castSucc) = f i.castSucc.castSucc := by
        intro i
        have hi : i.val < q := i.isLt
        simp only [Fin.val_castSucc]
        have hne1 : i.val ≠ q := by omega
        have hne2 : i.val ≠ q + 1 := by omega
        simp [hne1, hne2]
      rw [finSum_congr h1]
      have heq1 : (⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)).castSucc = (⟨q, Nat.lt_of_succ_lt hq⟩ : Fin (q + 2)) := rfl
      have hval1 : ((⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)).castSucc : Fin (q + 2)).val = q := rfl
      have hval2 : (⟨q + 1, Nat.lt_succ_self (q + 1)⟩ : Fin (q + 2)).val = q + 1 := rfl
      simp only [hval1, ↓reduceIte, show q + 1 ≠ q by omega]
      rw [heq1]
      omega
    · have hq' : q + 1 < m := by omega
      have hlast : (if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).val = q then f ⟨q + 1, hq⟩
          else if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).val = q + 1 then f ⟨q, Nat.lt_of_succ_lt hq⟩
          else f ⟨m, Nat.lt_succ_self m⟩) = f ⟨m, Nat.lt_succ_self m⟩ := by
        have hne1 : m ≠ q := by omega
        have hne2 : m ≠ q + 1 := by omega
        simp [hne1, hne2]
      rw [hlast]
      congr 1
      have hih := ih hq' (fun i => f i.castSucc)
      rw [← hih]
      apply finSum_congr; intro i
      simp only [Fin.val_castSucc]
      rfl

/-- Helper: double sum `finSum n (fun i => finSum n (fun j => F i j))` vanishes if `F i i = 0` and `F i j = - F j i`. -/
theorem finSum_double_skew {n : Nat} (F : Fin n → Fin n → Int)
    (hdiag : ∀ i, F i i = 0) (hskew : ∀ i j, F i j = - F j i) :
    finSum n (fun i => finSum n (fun j => F i j)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    have hdiag' : ∀ i : Fin m, F i.castSucc i.castSucc = 0 := fun i => hdiag i.castSucc
    have hskew' : ∀ i j : Fin m, F i.castSucc j.castSucc = - F j.castSucc i.castSucc :=
      fun i j => hskew i.castSucc j.castSucc
    have hih := ih (fun i j => F i.castSucc j.castSucc) hdiag' hskew'
    rw [finSum_add, hih, Int.zero_add, hdiag ⟨m, Nat.lt_succ_self m⟩, Int.add_zero]
    have hneg : finSum m (fun i => F ⟨m, Nat.lt_succ_self m⟩ i.castSucc) =
        - finSum m (fun i => F i.castSucc ⟨m, Nat.lt_succ_self m⟩) := by
      rw [← finSum_neg]
      apply finSum_congr; intro i
      exact hskew ⟨m, Nat.lt_succ_self m⟩ i.castSucc
    rw [hneg]; omega

/-- Helper: `finSum (n + 1)` peels off index `0`. -/
theorem finSum_succ_zero {n : Nat} (f : Fin (n + 1) → Int) :
    finSum (n + 1) f = f 0 + finSum n (fun i => f i.succ) := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    have hih := ih (fun i => f i.castSucc)
    have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
    have hcs : ∀ i : Fin m, i.succ.castSucc = i.castSucc.succ := fun _ => rfl
    have hcong : finSum m (fun i => f i.castSucc.succ) = finSum m (fun i => f i.succ.castSucc) :=
      finSum_congr (fun i => by rw [hcs])
    have hL : finSum (m + 2) f = finSum (m + 1) (fun i => f i.castSucc) + f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
    have hR : finSum (m + 1) (fun i => f i.succ) = finSum m (fun i => f i.castSucc.succ) + f (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ := rfl
    rw [hL, hR, hih, h0, hlast, hcong]
    omega

/-- Helper: `finSum (n + 1)` splits at a single skipped element `a`. -/
theorem finSum_skipIdx {n : Nat} (a : Fin (n + 1)) (f : Fin (n + 1) → Int) :
    finSum (n + 1) f = f a + finSum n (fun i => f (skipIdx a i)) := by
  induction n with
  | zero =>
    have ha : a = 0 := Fin.ext (by omega)
    subst ha; simp [finSum]
  | succ m ih =>
    by_cases ha : a.val = m + 1
    · have ha_eq : a = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext ha
      subst ha_eq
      rw [finSum]
      have hcong : finSum (m + 1) (fun i => f (skipIdx ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ i)) =
          finSum (m + 1) (fun i => f i.castSucc) := by
        apply finSum_congr; intro i
        have hi : i.val < m + 1 := i.isLt
        have heq : skipIdx ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ i = i.castSucc := by
          apply Fin.ext; unfold skipIdx; simp [hi]
        rw [heq]
      rw [hcong]; omega
    · have ha_lt : a.val < m + 1 := by omega
      let a' : Fin (m + 1) := ⟨a.val, ha_lt⟩
      have ha_cs : a'.castSucc = a := Fin.ext rfl
      have hih := ih a' (fun i => f i.castSucc)
      have hlast_skip : skipIdx a ⟨m, Nat.lt_succ_self m⟩ = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
        apply Fin.ext; unfold skipIdx
        by_cases h : m < a.val
        · omega
        · simp [h]
      have hcong : finSum m (fun i => f (skipIdx a i.castSucc)) =
          finSum m (fun i => f (skipIdx a' i).castSucc) := by
        apply finSum_congr; intro i
        congr 1
        apply Fin.ext; unfold skipIdx
        by_cases h : i.val < a.val
        · simp [Fin.val_castSucc, a', h]
        · simp [Fin.val_castSucc, a', h]
      have hL : finSum (m + 2) f = finSum (m + 1) (fun i => f i.castSucc) + f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
      have hR : finSum (m + 1) (fun i => f (skipIdx a i)) = finSum m (fun i => f (skipIdx a i.castSucc)) + f (skipIdx a ⟨m, Nat.lt_succ_self m⟩) := rfl
      rw [hL, hR, hih, ha_cs, hlast_skip, hcong]
      omega

/-- Helper: `subMat A j` is skew-symmetric when `A` is skew-symmetric. -/
theorem subMat_isSkew {k : Nat} {A : Mat (2 * (k + 1))} (hA : IsSkew (2 * (k + 1)) A)
    (j : Fin (2 * k + 1)) : IsSkew (2 * k) (subMat A j) :=
  ⟨fun _ => hA.1 _, fun _ _ => hA.2 _ _⟩

/-- Adjacent transposition `(p, p+1)` on `Fin n`. -/
def swapAdj {n : Nat} (p : Nat) (hp : p + 1 < n) (i : Fin n) : Fin n :=
  if i.val = p then ⟨p + 1, hp⟩
  else if i.val = p + 1 then ⟨p, by omega⟩
  else i

theorem swapAdj_involutive {n : Nat} (p : Nat) (hp : p + 1 < n) (i : Fin n) :
    swapAdj p hp (swapAdj p hp i) = i := by
  unfold swapAdj
  by_cases h1 : i.val = p
  · have hne : p + 1 ≠ p := by omega
    simp only [h1, ↓reduceIte, hne]
    exact Fin.ext h1.symm
  · by_cases h2 : i.val = p + 1
    · simp only [h1, h2, ↓reduceIte]
      exact Fin.ext (by simp [h2])
    · simp [h1, h2]

/-- Matrix conjugated by adjacent transposition `(p, p+1)`. -/
def swapAdjMat {n : Nat} (A : Mat n) (p : Nat) (hp : p + 1 < n) : Mat n :=
  fun i j => A (swapAdj p hp i) (swapAdj p hp j)

theorem swapAdj_val {n : Nat} (p : Nat) (hp : p + 1 < n) (i : Fin n) :
    (swapAdj p hp i).val = if i.val = p then p + 1 else if i.val = p + 1 then p else i.val := by
  unfold swapAdj; split <;> (try split) <;> rfl

theorem swapAdjMat_isSkew {n : Nat} {A : Mat n} (hA : IsSkew n A) (p : Nat) (hp : p + 1 < n) :
    IsSkew n (swapAdjMat A p hp) :=
  ⟨fun _ => hA.1 _, fun _ _ => hA.2 _ _⟩

theorem swapAdjMat_involutive {n : Nat} (A : Mat n) (p : Nat) (hp : p + 1 < n) :
    swapAdjMat (swapAdjMat A p hp) p hp = A := by
  funext i j
  simp only [swapAdjMat, swapAdj_involutive]

/-- Symmetric double-skip of two distinct indices `a, b : Fin (n + 2)` (used for rows/cols `{0, 1, a+2, b+2}`). -/
def skipTwoIdx {n : Nat} (a b : Fin (n + 2)) (i : Fin n) : Fin (n + 2) :=
  if a.val < b.val then
    if i.val < a.val then ⟨i.val, by omega⟩
    else if i.val + 1 < b.val then ⟨i.val + 1, by omega⟩
    else ⟨i.val + 2, by omega⟩
  else
    if i.val < b.val then ⟨i.val, by omega⟩
    else if i.val + 1 < a.val then ⟨i.val + 1, by omega⟩
    else ⟨i.val + 2, by omega⟩

theorem skipTwoIdx_symm {n : Nat} {a b : Fin (n + 2)} (hab : a ≠ b) (i : Fin n) :
    skipTwoIdx a b i = skipTwoIdx b a i := by
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  unfold skipTwoIdx
  by_cases h : a.val < b.val
  · have h' : ¬ b.val < a.val := by omega
    simp [h, h']
  · have h' : b.val < a.val := by omega
    simp [h, h']

/-- Submatrix deleting rows/cols `0, 1, a+2, b+2` (symmetric in `a ≠ b`). -/
def subMat4 {m : Nat} (A : Mat (2 * (m + 2))) (a b : Fin (2 * m + 2)) : Mat (2 * m) :=
  fun i l => A (skipTwoIdx a b i).succ.succ (skipTwoIdx a b l).succ.succ

theorem subMat4_symm {m : Nat} (A : Mat (2 * (m + 2))) {a b : Fin (2 * m + 2)} (hab : a ≠ b) :
    subMat4 A a b = subMat4 A b a := by
  funext i l
  simp only [subMat4, skipTwoIdx_symm hab]

theorem skipTwoIdx_val {n : Nat} (a b : Fin (n + 2)) (i : Fin n) :
    (skipTwoIdx a b i).val =
      let x := min a.val b.val
      let y := max a.val b.val
      if i.val < x then i.val
      else if i.val + 1 < y then i.val + 1
      else i.val + 2 := by
  unfold skipTwoIdx; dsimp only [min, max]
  repeat (first | split | dsimp only | omega)

theorem skipIdx_succ_skipIdx {m : Nat} (a : Fin (2 * m + 2)) (l : Fin (2 * m + 1)) (i : Fin (2 * m)) :
    (skipIdx a.succ (skipIdx l i).succ).succ = (skipTwoIdx a (skipIdx a l) i).succ.succ := by
  apply Fin.ext
  simp only [Fin.val_succ, skipIdx_val, skipTwoIdx_val]
  dsimp only [min, max]
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem skipIdx_zero_succ {m : Nat} (a : Fin (2 * m + 2)) :
    (skipIdx a.succ (0 : Fin (2 * m + 2))).succ = (1 : Fin (2 * (m + 2))) := by
  apply Fin.ext
  unfold skipIdx
  have h1 : (1 : Fin (2 * (m + 2))).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 2))
  simp only [Fin.val_succ, Fin.val_zero, h1]
  have hlt : (0 : Nat) < a.val + 1 := by omega
  simp [hlt]

theorem skipIdx_succ_eq_skipIdx {m : Nat} (a : Fin (2 * m + 2)) (l : Fin (2 * m + 1)) :
    (skipIdx a.succ l.succ).succ = (skipIdx a l).succ.succ := by
  apply Fin.ext
  unfold skipIdx
  simp only [Fin.val_succ]
  split <;> dsimp only <;> split <;> dsimp only <;> omega

/-- Crucial 2-row Laplace expansion of `pf (m + 2) A` along rows `0` and `1`:
    `pf (m + 2) A = A 0 1 * pf (m + 1) (subMat A 0) - ∑_{a, b} sgn(a, b) * A 0 (a+2) * A 1 (b+2) * pf m (subMat4 A a b)`. -/
def pairSign (a b : Nat) : Int :=
  if a = b then 0
  else if b < a then signPow (a + b + 1)
  else signPow (a + b)

theorem pairSign_skew (a b : Nat) : pairSign a b = - pairSign b a := by
  unfold pairSign
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    by_cases h : b < a
    · have h' : ¬ a < b := by omega
      simp only [hab, hba, h, h', ↓reduceIte]
      rw [Nat.add_comm b a, signPow_succ]
    · have h' : a < b := by omega
      simp only [hab, hba, h, h', ↓reduceIte]
      rw [Nat.add_comm b a, signPow_succ]
      omega

theorem pf_expand_rows01 {m : Nat} (A : Mat (2 * (m + 2))) :
    pf (m + 2) A =
      A 0 1 * pf (m + 1) (subMat A 0) +
      finSum (2 * m + 2) (fun a =>
        finSum (2 * m + 2) (fun b =>
          pairSign a.val b.val * A 0 a.succ.succ * A 1 b.succ.succ * pf m (subMat4 A a b))) := by
  rw [pf, finSum_succ_zero]
  simp only [Fin.val_zero, signPow, Nat.zero_mod, ↓reduceIte, Int.one_mul]
  have h00 : (⟨0, by omega⟩ : Fin (2 * (m + 2))) = (0 : Fin (2 * (m + 2))) := rfl
  have h01 : (0 : Fin (2 * (m + 1) + 1)).succ = (1 : Fin (2 * (m + 2))) := Fin.ext (by
    have h1 : (1 : Fin (2 * (m + 2))).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 2))
    simp only [Fin.val_succ, Fin.val_zero, h1])
  rw [h00, h01]
  congr 1
  apply finSum_congr; intro a
  rw [pf, ← finSum_mul_left]
  have hsk : finSum (2 * m + 2) (fun b => pairSign a.val b.val * A 0 a.succ.succ * A 1 b.succ.succ * pf m (subMat4 A a b)) =
      pairSign a.val a.val * A 0 a.succ.succ * A 1 a.succ.succ * pf m (subMat4 A a a) +
      finSum (2 * m + 1) (fun i => pairSign a.val (skipIdx a i).val * A 0 a.succ.succ * A 1 (skipIdx a i).succ.succ * pf m (subMat4 A a (skipIdx a i))) :=
    finSum_skipIdx (n := 2 * m + 1) a (fun b => pairSign a.val b.val * A 0 a.succ.succ * A 1 b.succ.succ * pf m (subMat4 A a b))
  rw [hsk]
  have hdiag : pairSign a.val a.val * A 0 a.succ.succ * A 1 a.succ.succ * pf m (subMat4 A a a) = 0 := by
    simp [pairSign]
  rw [hdiag, Int.zero_add]
  apply finSum_congr; intro l
  have hsub_eq : subMat (subMat A a.succ) l = subMat4 A a (skipIdx a l) := by
    funext i j
    simp only [subMat, subMat4, skipIdx_succ_skipIdx]
  have hrow1 : subMat A a.succ ⟨0, Nat.zero_lt_succ _⟩ l.succ = A 1 (skipIdx a l).succ.succ := by
    change A (skipIdx a.succ (0 : Fin (2 * m + 2))).succ (skipIdx a.succ l.succ).succ = _
    rw [skipIdx_zero_succ, skipIdx_succ_eq_skipIdx]
  rw [hsub_eq]
  change signPow a.succ.val * A 0 a.succ.succ * (signPow l.val * subMat A a.succ ⟨0, Nat.zero_lt_succ _⟩ l.succ * pf m (subMat4 A a (skipIdx a l))) = _
  rw [hrow1]
  have hps : pairSign a.val (skipIdx a l).val = signPow a.succ.val * signPow l.val := by
    unfold pairSign
    rw [skipIdx_val]
    by_cases hl : l.val < a.val
    · have hne' : a.val ≠ l.val := by omega
      simp only [hl, hne', ↓reduceIte, Fin.val_succ]
      rw [← signPow_add]
      congr 1; omega
    · have hne' : a.val ≠ l.val + 1 := by omega
      have hnotlt : ¬ l.val + 1 < a.val := by omega
      simp only [hl, hne', hnotlt, ↓reduceIte, Fin.val_succ]
      rw [← signPow_add]
      congr 1; omega
  rw [hps]
  generalize signPow a.succ.val = s1
  generalize signPow l.val = s2
  generalize A 0 a.succ.succ = x
  generalize A 1 (skipIdx a l).succ.succ = y
  generalize pf m (subMat4 A a (skipIdx a l)) = z
  calc s1 * x * (s2 * y * z)
      = s1 * x * (s2 * (y * z)) := by rw [Int.mul_assoc s2 y z]
    _ = (s1 * x * s2) * (y * z) := by rw [← Int.mul_assoc (s1 * x) s2 (y * z)]
    _ = (s1 * s2 * x) * (y * z) := by rw [Int.mul_right_comm s1 x s2]
    _ = s1 * s2 * x * y * z := by rw [← Int.mul_assoc (s1 * s2 * x) y z]

/-- Swapping rows/cols `0` and `1` negates the Pfaffian of any skew-symmetric matrix. -/
theorem pf_swap_01 {k : Nat} {A : Mat (2 * (k + 1))} (hA : IsSkew (2 * (k + 1)) A) :
    pf (k + 1) (swapAdjMat A 0 (by omega)) = - pf (k + 1) A := by
  cases k with
  | zero =>
    simp only [pf, finSum, signPow, Nat.zero_mod, ↓reduceIte, Int.one_mul, Int.mul_one, Int.zero_add]
    have h0 : swapAdj 0 (by omega : 0 + 1 < 2 * 1) ⟨0, by omega⟩ = ⟨1, by omega⟩ := rfl
    have h1 : swapAdj 0 (by omega : 0 + 1 < 2 * 1) (⟨0, by omega⟩ : Fin 1).succ = ⟨0, by omega⟩ := rfl
    simp only [swapAdjMat, h0, h1]
    exact hA.2 ⟨1, by omega⟩ ⟨0, by omega⟩
  | succ m =>
    let B := swapAdjMat A 0 (by omega)
    rw [pf_expand_rows01 B, pf_expand_rows01 A]
    have hB01 : B 0 1 = - A 0 1 := by
      have h0 : swapAdj 0 (by omega : 0 + 1 < 2 * (m + 2)) 0 = 1 := rfl
      have h1 : swapAdj 0 (by omega : 0 + 1 < 2 * (m + 2)) 1 = 0 := rfl
      simp only [B, swapAdjMat, h0, h1, hA.2 1 0]
    have hBsub0 : subMat B 0 = subMat A 0 := by
      funext i j
      simp only [subMat, B, swapAdjMat]
      have hsk : ∀ t : Fin (2 * (m + 1)), swapAdj 0 (by omega : 0 + 1 < 2 * (m + 2)) ((skipIdx 0 t).succ) = (skipIdx 0 t).succ := by
        intro t
        apply Fin.ext; unfold swapAdj skipIdx
        have hnotlt : ¬ t.val < (0 : Fin (2 * (m + 1) + 1)).val := by simp
        simp only [hnotlt, ↓reduceDIte, Fin.val_succ]
        have hne1 : t.val + 1 + 1 ≠ 0 := by omega
        have hne2 : t.val + 1 + 1 ≠ 1 := by omega
        simp [hne1, hne2]
      rw [hsk i, hsk j]
    have hB0a : ∀ a : Fin (2 * m + 2), B 0 a.succ.succ = A 1 a.succ.succ := by
      intro a
      have h0 : swapAdj 0 (by omega : 0 + 1 < 2 * (m + 2)) 0 = 1 := rfl
      have ha : swapAdj 0 (by omega : 0 + 1 < 2 * (m + 2)) a.succ.succ = a.succ.succ := by
        apply Fin.ext; unfold swapAdj; simp only [Fin.val_succ]; split <;> (try omega); split <;> (try omega); rfl
      simp only [B, swapAdjMat, h0, ha]
    have hB1b : ∀ b : Fin (2 * m + 2), B 1 b.succ.succ = A 0 b.succ.succ := by
      intro b
      have h1 : swapAdj 0 (by omega : 0 + 1 < 2 * (m + 2)) 1 = 0 := rfl
      have hb : swapAdj 0 (by omega : 0 + 1 < 2 * (m + 2)) b.succ.succ = b.succ.succ := by
        apply Fin.ext; unfold swapAdj; simp only [Fin.val_succ]; split <;> (try omega); split <;> (try omega); rfl
      simp only [B, swapAdjMat, h1, hb]
    have hBsub4 : ∀ a b : Fin (2 * m + 2), subMat4 B a b = subMat4 A a b := by
      intro a b; funext i j
      simp only [subMat4, B, swapAdjMat]
      have hfix : ∀ x : Fin (2 * m + 2), swapAdj 0 (by omega : 0 + 1 < 2 * (m + 2)) x.succ.succ = x.succ.succ := by
        intro x; apply Fin.ext; unfold swapAdj; simp only [Fin.val_succ]; split <;> (try omega); split <;> (try omega); rfl
      rw [hfix, hfix]
    have hsum_neg :
        finSum (2 * m + 2) (fun a => finSum (2 * m + 2) (fun b =>
          pairSign a.val b.val * B 0 a.succ.succ * B 1 b.succ.succ * pf m (subMat4 B a b))) +
        finSum (2 * m + 2) (fun a => finSum (2 * m + 2) (fun b =>
          pairSign a.val b.val * A 0 a.succ.succ * A 1 b.succ.succ * pf m (subMat4 A a b))) = 0 := by
      rw [← finSum_add]
      have hcomb : ∀ a : Fin (2 * m + 2),
          finSum (2 * m + 2) (fun b =>
            pairSign a.val b.val * B 0 a.succ.succ * B 1 b.succ.succ * pf m (subMat4 B a b)) +
          finSum (2 * m + 2) (fun b =>
            pairSign a.val b.val * A 0 a.succ.succ * A 1 b.succ.succ * pf m (subMat4 A a b)) =
          finSum (2 * m + 2) (fun b =>
            pairSign a.val b.val * (A 1 a.succ.succ * A 0 b.succ.succ + A 0 a.succ.succ * A 1 b.succ.succ) *
              pf m (subMat4 A a b)) := by
        intro a
        rw [← finSum_add]
        apply finSum_congr; intro b
        rw [hB0a a, hB1b b, hBsub4 a b]
        generalize pairSign a.val b.val = s
        generalize A 0 a.succ.succ = x0
        generalize A 1 a.succ.succ = x1
        generalize A 0 b.succ.succ = y0
        generalize A 1 b.succ.succ = y1
        generalize pf m (subMat4 A a b) = z
        rw [Int.mul_add, Int.add_mul, Int.mul_assoc s x1 y0, Int.mul_assoc s x0 y1]
      rw [finSum_congr hcomb]
      apply finSum_double_skew
      · intro a; simp [pairSign]
      · intro a b
        by_cases hab : a = b
        · subst hab; simp [pairSign]
        · rw [pairSign_skew a.val b.val, subMat4_symm A hab]
          generalize pairSign b.val a.val = s
          generalize A 0 a.succ.succ = x0
          generalize A 1 a.succ.succ = x1
          generalize A 0 b.succ.succ = y0
          generalize A 1 b.succ.succ = y1
          generalize pf m (subMat4 A b a) = z
          have hsym : x1 * y0 + x0 * y1 = y1 * x0 + y0 * x1 := by
            rw [Int.mul_comm x1 y0, Int.mul_comm x0 y1, Int.add_comm]
          rw [hsym, Int.neg_mul, Int.neg_mul]
    rw [hB01, hBsub0, Int.neg_mul]
    omega

/-- Any adjacent transposition `(p, p+1)` negates the Pfaffian of any skew-symmetric matrix. -/
theorem pf_swap_adj : ∀ (k : Nat) (A : Mat (2 * k)) (_ : IsSkew (2 * k) A)
    (p : Nat) (hp : p + 1 < 2 * k),
    pf k (swapAdjMat A p hp) = - pf k A := by
  intro k
  induction k with
  | zero => intro A _ p hp; omega
  | succ m ih =>
    intro A hA p hp
    by_cases hp0 : p = 0
    · subst hp0
      exact pf_swap_01 hA
    · -- `p ≥ 1`: row `0` is fixed by `swapAdj p hp`!
      let q := p - 1
      have hq_def : q = p - 1 := rfl
      have hq : q + 1 < 2 * m + 1 := by omega
      rw [pf, pf, ← finSum_neg]
      rw [← finSum_swap_adj q hq]
      apply finSum_congr; intro j
      have h0fix : swapAdj p hp ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext; unfold swapAdj
        have hne1 : (0 : Nat) ≠ p := by omega
        have hne2 : (0 : Nat) ≠ p + 1 := by omega
        simp [hne1, hne2]
      by_cases hj1 : j.val = q
      · have hj_eq : j = ⟨q, Nat.lt_of_succ_lt hq⟩ := Fin.ext hj1
        have hswap_q1 : swapAdj p hp (⟨q + 1, hq⟩ : Fin (2 * m + 1)).succ = j.succ := by
          apply Fin.ext; unfold swapAdj
          have hv : (⟨q + 1, hq⟩ : Fin (2 * m + 1)).succ.val = p + 1 := by simp only [Fin.val_succ]; omega
          have hne : p + 1 ≠ p := by omega
          simp only [hv, hne, ↓reduceIte, Fin.val_succ]; omega
        have hsub : subMat (swapAdjMat A p hp) ⟨q + 1, hq⟩ = subMat A j := by
          funext r c
          simp only [subMat, swapAdjMat]
          have hsk : ∀ i : Fin (2 * m), swapAdj p hp ((skipIdx ⟨q + 1, hq⟩ i).succ) = (skipIdx j i).succ := by
            intro i; apply Fin.ext
            simp only [Fin.val_succ, swapAdj_val, skipIdx_val]
            repeat (first | split | omega)
          rw [hsk r, hsk c]
        simp only [hj1, ↓reduceIte, swapAdjMat, h0fix, hswap_q1, hsub]
        have hsgn : signPow (q + 1) = - signPow q := signPow_succ q
        change signPow (q + 1) * A ⟨0, by omega⟩ j.succ * pf m (subMat A j) =
               -(signPow q * A ⟨0, by omega⟩ j.succ * pf m (subMat A j))
        rw [hsgn, Int.neg_mul, Int.neg_mul]
      · by_cases hj2 : j.val = q + 1
        · have hswap_q : swapAdj p hp (⟨q, Nat.lt_of_succ_lt hq⟩ : Fin (2 * m + 1)).succ = j.succ := by
            apply Fin.ext; unfold swapAdj
            have hv : (⟨q, Nat.lt_of_succ_lt hq⟩ : Fin (2 * m + 1)).succ.val = p := by simp only [Fin.val_succ]; omega
            have hjv : j.val = p := by dsimp only [q] at hj2; omega
            have hjs : j.succ.val = j.val + 1 := Fin.val_succ j
            simp only [hv, ↓reduceIte, hjs]; omega
          have hsub : subMat (swapAdjMat A p hp) ⟨q, Nat.lt_of_succ_lt hq⟩ = subMat A j := by
            funext r c
            simp only [subMat, swapAdjMat]
            have hsk : ∀ i : Fin (2 * m), swapAdj p hp ((skipIdx ⟨q, Nat.lt_of_succ_lt hq⟩ i).succ) = (skipIdx j i).succ := by
              intro i; apply Fin.ext
              simp only [Fin.val_succ, swapAdj_val, skipIdx_val]
              repeat (first | split | omega)
            rw [hsk r, hsk c]
          have hq_ne : q + 1 ≠ q := by omega
          simp only [hj1, hj2, hq_ne, ↓reduceIte, swapAdjMat, h0fix, hswap_q, hsub]
          rw [signPow_succ, Int.neg_mul, Int.neg_mul, Int.neg_neg]
        · have hj_fix : swapAdj p hp j.succ = j.succ := by
            apply Fin.ext; unfold swapAdj; simp only [Fin.val_succ]
            repeat (split <;> try omega)
            rfl
          simp only [hj1, hj2, ↓reduceIte, swapAdjMat, h0fix, hj_fix]
          by_cases hlt : j.val < q
          · have hp' : (p - 2) + 1 < 2 * m := by omega
            have hsub : subMat (swapAdjMat A p hp) j = swapAdjMat (subMat A j) (p - 2) hp' := by
              funext r c
              simp only [subMat, swapAdjMat]
              have hsk : ∀ i : Fin (2 * m), swapAdj p hp ((skipIdx j i).succ) = (skipIdx j (swapAdj (p - 2) hp' i)).succ := by
                intro i; apply Fin.ext
                simp only [Fin.val_succ, swapAdj_val, skipIdx_val]
                repeat (first | split | omega)
              rw [hsk r, hsk c]
            rw [hsub, ih (subMat A j) (subMat_isSkew hA j) (p - 2) hp', Int.mul_neg]
          · have hp' : (p - 1) + 1 < 2 * m := by omega
            have hsub : subMat (swapAdjMat A p hp) j = swapAdjMat (subMat A j) (p - 1) hp' := by
              funext r c
              simp only [subMat, swapAdjMat]
              have hsk : ∀ i : Fin (2 * m), swapAdj p hp ((skipIdx j i).succ) = (skipIdx j (swapAdj (p - 1) hp' i)).succ := by
                intro i; apply Fin.ext
                simp only [Fin.val_succ, swapAdj_val, skipIdx_val]
                repeat (first | split | omega)
              rw [hsk r, hsk c]
            rw [hsub, ih (subMat A j) (subMat_isSkew hA j) (p - 1) hp', Int.mul_neg]

/-! ### Theorem 1(1): Vertex-Relabeling Invariance of `P*(S)` -/

/-- Flipping adjacent vertices `p, p+1` changes `invCount` parity by `1` for any tournament `S`. -/
theorem finSumNat_single {n : Nat} (t : Fin n) (c : Nat) :
    finSumNat n (fun j => if j = t then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ m ihm =>
    simp only [finSumNat]
    by_cases ht : t.val = m
    · have hteq : t = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext ht
      subst hteq
      have hz : finSumNat m (fun j => if j.castSucc = ⟨m, Nat.lt_succ_self m⟩ then c else 0) = 0 := by
        apply finSumNat_eq_zero; intro j
        have hne : j.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      rw [hz, Nat.zero_add]; simp
    · have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ t := fun h => ht (congrArg Fin.val h).symm
      simp only [hne, ↓reduceIte, Nat.add_zero]
      let t' : Fin m := ⟨t.val, by omega⟩
      have hcong : finSumNat m (fun j => if j.castSucc = t then c else 0) =
          finSumNat m (fun j => if j = t' then c else 0) := by
        apply finSumNat_congr; intro j
        by_cases h : j = t'
        · have h' : j.castSucc = t := Fin.ext (by rw [Fin.val_castSucc]; exact congrArg Fin.val h)
          simp only [h', ↓reduceIte]; simp only [h, ↓reduceIte]
        · have h' : j.castSucc ≠ t := fun e => h (Fin.ext (by have := congrArg Fin.val e; simpa using this))
          simp [h, h']
      rw [hcong]
      exact ihm t'

theorem invCount_swap_adj_parity {n : Nat} {S : Mat n} (hS : IsTournament n S)
    (p : Nat) (hp : p + 1 < n) :
    (invCount n (swapAdjMat S p hp) + invCount n S) % 2 = 1 := by
  -- Show `invCount n (swapAdjMat S p hp)` and `invCount n S` agree on every pair `{i < j} ≠ {p, p+1}`
  -- via reindexing `i, j` by `swapAdj`, and differ by exactly 1 on `(p, p+1)`!
  let fp : Fin n := ⟨p, by omega⟩
  let fp1 : Fin n := ⟨p + 1, hp⟩
  have hS_pair : (if S fp1 fp = -1 then 1 else 0) + (if S fp fp1 = -1 then 1 else 0) = 1 := by
    have hne : fp ≠ fp1 := fun h => by have := congrArg Fin.val h; simp only [fp, fp1] at this; omega
    have hskew := hS.2.1 fp1 fp
    rcases hS.2.2 fp fp1 hne with h | h <;> simp [h, hskew]
  -- Pairwise bijection on `Fin n × Fin n` via `swapAdj p hp`:
  have hsum_swap : ∀ (f : Fin n → Nat),
      finSumNat n (fun i => f (swapAdj p hp i)) = finSumNat n f := by
    intro f
    have h1 : (finSumNat n (fun i => f (swapAdj p hp i)) : Int) = (finSumNat n f : Int) := by
      have toInt : ∀ m (g : Fin m → Nat), (finSumNat m g : Int) = finSum m (fun i => (g i : Int)) := by
        intro m g; induction m with
        | zero => rfl
        | succ r ih =>
          simp only [finSumNat, finSum]
          rw [Int.natCast_add, ih]
      rw [toInt, toInt]
      have := finSum_swap_adj p hp (fun i => (f i : Int))
      rw [← this]
      apply finSum_congr; intro i
      unfold swapAdj
      split <;> (try rfl); split <;> rfl
    exact Int.ofNat.inj h1
  -- Express `invCount (swapAdjMat S p hp)` by reindexing both sums by `swapAdj`:
  have hinv_reidx : invCount n (swapAdjMat S p hp) =
      finSumNat n (fun i => finSumNat n (fun j =>
        if (swapAdj p hp i).val < (swapAdj p hp j).val ∧ S i j = -1 then 1 else 0)) := by
    unfold invCount swapAdjMat
    rw [← hsum_swap (fun i => finSumNat n (fun j => if i.val < j.val ∧ S (swapAdj p hp i) (swapAdj p hp j) = -1 then 1 else 0))]
    apply finSumNat_congr; intro i
    rw [← hsum_swap (fun j => if (swapAdj p hp i).val < j.val ∧ S (swapAdj p hp (swapAdj p hp i)) (swapAdj p hp j) = -1 then 1 else 0)]
    apply finSumNat_congr; intro j
    rw [swapAdj_involutive, swapAdj_involutive]
  rw [hinv_reidx]
  unfold invCount
  rw [← finSumNat_add]
  have hmod2 : (finSumNat n (fun i =>
      finSumNat n (fun j => if (swapAdj p hp i).val < (swapAdj p hp j).val ∧ S i j = -1 then 1 else 0) +
      finSumNat n (fun j => if i.val < j.val ∧ S i j = -1 then 1 else 0))) % 2 =
    (finSumNat n (fun i => finSumNat n (fun j =>
      if (i = fp ∧ j = fp1) ∨ (i = fp1 ∧ j = fp) then
        (if (swapAdj p hp i).val < (swapAdj p hp j).val ∧ S i j = -1 then 1 else 0) +
        (if i.val < j.val ∧ S i j = -1 then 1 else 0)
      else 0))) % 2 := by
    apply finSumNat_mod2_congr; intro i
    rw [← finSumNat_add]
    apply finSumNat_mod2_congr; intro j
    by_cases hij : (i = fp ∧ j = fp1) ∨ (i = fp1 ∧ j = fp)
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      have hord : (swapAdj p hp i).val < (swapAdj p hp j).val ↔ i.val < j.val := by
        unfold swapAdj
        by_cases hi1 : i.val = p <;> by_cases hi2 : i.val = p + 1 <;>
        by_cases hj1 : j.val = p <;> by_cases hj2 : j.val = p + 1
        all_goals
          first
          | (exfalso; apply hij; left; exact ⟨Fin.ext hi1, Fin.ext hj2⟩)
          | (exfalso; apply hij; right; exact ⟨Fin.ext hi2, Fin.ext hj1⟩)
          | (simp [hi1, hi2, hj1, hj2]; try omega)
      simp only [hord]; omega
  rw [hmod2]
  -- Evaluate the exact sum over `(fp, fp1)` and `(fp1, fp)`:
  have hexact : finSumNat n (fun i => finSumNat n (fun j =>
      if (i = fp ∧ j = fp1) ∨ (i = fp1 ∧ j = fp) then
        (if (swapAdj p hp i).val < (swapAdj p hp j).val ∧ S i j = -1 then 1 else 0) +
        (if i.val < j.val ∧ S i j = -1 then 1 else 0)
      else 0)) = 1 := by
    have hinner : ∀ i : Fin n,
        finSumNat n (fun j =>
          if (i = fp ∧ j = fp1) ∨ (i = fp1 ∧ j = fp) then
            (if (swapAdj p hp i).val < (swapAdj p hp j).val ∧ S i j = -1 then 1 else 0) +
            (if i.val < j.val ∧ S i j = -1 then 1 else 0)
          else 0) =
        (if i = fp then (if S fp fp1 = -1 then 1 else 0) else 0) +
        (if i = fp1 then (if S fp1 fp = -1 then 1 else 0) else 0) := by
      intro i
      by_cases h1 : i = fp
      · subst h1
        have hne : fp ≠ fp1 := fun h => by have := congrArg Fin.val h; simp only [fp, fp1] at this; omega
        have hswap1 : swapAdj p hp fp = fp1 := by apply Fin.ext; unfold swapAdj; simp [fp, fp1]
        have hswap2 : swapAdj p hp fp1 = fp := by apply Fin.ext; unfold swapAdj; simp [fp, fp1, show p + 1 ≠ p by omega]
        have hcong : ∀ j : Fin n,
            (if (fp = fp ∧ j = fp1) ∨ (fp = fp1 ∧ j = fp) then
              (if (swapAdj p hp fp).val < (swapAdj p hp j).val ∧ S fp j = -1 then 1 else 0) +
              (if fp.val < j.val ∧ S fp j = -1 then 1 else 0)
            else 0) = (if j = fp1 then (if S fp fp1 = -1 then 1 else 0) else 0) := by
          intro j
          by_cases hj : j = fp1
          · subst hj
            simp only [hne, false_and, or_false, true_and, ↓reduceIte, hswap1, hswap2]
            have hlt1 : ¬ fp1.val < fp.val := by simp [fp, fp1]
            have hlt2 : fp.val < fp1.val := by simp [fp, fp1]
            simp [hlt1, hlt2]
          · simp [hne, hj]
        rw [finSumNat_congr hcong, finSumNat_single fp1]
        simp [hne]
      · by_cases h2 : i = fp1
        · subst h2
          have hne : fp1 ≠ fp := fun h => by have := congrArg Fin.val h; simp only [fp, fp1] at this; omega
          have hswap1 : swapAdj p hp fp = fp1 := by apply Fin.ext; unfold swapAdj; simp [fp, fp1]
          have hswap2 : swapAdj p hp fp1 = fp := by apply Fin.ext; unfold swapAdj; simp [fp, fp1, show p + 1 ≠ p by omega]
          have hcong : ∀ j : Fin n,
              (if (fp1 = fp ∧ j = fp1) ∨ (fp1 = fp1 ∧ j = fp) then
                (if (swapAdj p hp fp1).val < (swapAdj p hp j).val ∧ S fp1 j = -1 then 1 else 0) +
                (if fp1.val < j.val ∧ S fp1 j = -1 then 1 else 0)
              else 0) = (if j = fp then (if S fp1 fp = -1 then 1 else 0) else 0) := by
            intro j
            by_cases hj : j = fp
            · subst hj
              simp only [hne, false_and, false_or, true_and, ↓reduceIte, hswap1, hswap2]
              have hlt1 : fp.val < fp1.val := by simp [fp, fp1]
              have hlt2 : ¬ fp1.val < fp.val := by simp [fp, fp1]
              simp [hlt1, hlt2]
            · simp [hne, hj]
          rw [finSumNat_congr hcong, finSumNat_single fp]
          simp [hne]
        · simp only [h1, h2, ↓reduceIte, Nat.add_zero]
          apply finSumNat_eq_zero; intro j; simp [h1, h2]
    rw [finSumNat_congr hinner, finSumNat_add]
    rw [finSumNat_single fp, finSumNat_single fp1]
    omega
  rw [hexact]

/-- Theorem 1(1): `P*(S)` is invariant under every adjacent vertex transposition `(p, p+1)`
    (and hence under the entire symmetric group `S_{2k}` generated by adjacent transpositions). -/
theorem pStar_swap_adj {k : Nat} {S : Mat (2 * k)} (hS : IsTournament (2 * k) S)
    (p : Nat) (hp : p + 1 < 2 * k) :
    pStar k (swapAdjMat S p hp) = pStar k S := by
  unfold pStar
  have hpf := pf_swap_adj k S (isTournament_isSkew hS) p hp
  have hpar := invCount_swap_adj_parity hS p hp
  have hsgn : signPow (invCount (2 * k) (swapAdjMat S p hp)) = - signPow (invCount (2 * k) S) := by
    unfold signPow
    by_cases h : invCount (2 * k) S % 2 = 0
    · have h' : invCount (2 * k) (swapAdjMat S p hp) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : invCount (2 * k) (swapAdjMat S p hp) % 2 = 0 := by omega
      simp [h, h']
  rw [hpf, hsgn, Int.neg_mul, Int.mul_neg, Int.neg_neg]

/-- Apply a list of adjacent transpositions to a matrix (generating all of `S_{2k}`). -/
def applySwaps {n : Nat} (A : Mat n) : List { p : Nat // p + 1 < n } → Mat n
  | [] => A
  | ⟨p, hp⟩ :: rest => applySwaps (swapAdjMat A p hp) rest

theorem swapAdjMat_isTournament {n : Nat} {S : Mat n} (hS : IsTournament n S)
    (p : Nat) (hp : p + 1 < n) : IsTournament n (swapAdjMat S p hp) := by
  refine ⟨fun i => hS.1 _, fun i j => hS.2.1 _ _, fun i j hne => hS.2.2 _ _ ?_⟩
  intro heq
  apply hne
  have := congrArg (swapAdj p hp) heq
  simpa [swapAdj_involutive] using this

/-- Theorem 1(1) full symmetric-group corollary: `P*(S)` is invariant under any sequence
    of adjacent transpositions (i.e., any vertex relabeling in `S_{2k}`). -/
theorem pStar_applySwaps {k : Nat} {S : Mat (2 * k)} (hS : IsTournament (2 * k) S)
    (swaps : List { p : Nat // p + 1 < 2 * k }) :
    pStar k (applySwaps S swaps) = pStar k S := by
  induction swaps generalizing S with
  | nil => rfl
  | cons sw rest ih =>
    rcases sw with ⟨p, hp⟩
    simp only [applySwaps]
    rw [ih (swapAdjMat_isTournament hS p hp), pStar_swap_adj hS p hp]

/-! ### Elementary Congruence Invariance (`addRowCol`) and Zero-Row Lemma -/

/-- If a skew-symmetric matrix `A` has an all-zero row `r`, then `pf k A = 0`. -/
theorem pf_zero_row0 {k : Nat} (A : Mat (2 * (k + 1))) (hz : ∀ j, A 0 j = 0) :
    pf (k + 1) A = 0 := by
  rw [pf]
  apply finSum_eq_zero; intro j
  simp [hz]

theorem pf_zero_row {k : Nat} {A : Mat (2 * k)} (hA : IsSkew (2 * k) A)
    (r : Fin (2 * k)) (hz : ∀ j, A r j = 0) :
    pf k A = 0 := by
  cases k with
  | zero => exact Fin.elim0 r
  | succ m =>
    -- Induction on `r.val`: swap `r` down to `0` by adjacent transpositions
    suffices h : ∀ (d : Nat) (B : Mat (2 * (m + 1))), IsSkew (2 * (m + 1)) B →
        (hd : d < 2 * (m + 1)) → (∀ j, B ⟨d, hd⟩ j = 0) → pf (m + 1) B = 0 by
      exact h r.val A hA r.isLt hz
    intro d
    induction d with
    | zero =>
      intro B _ _ hzr
      exact pf_zero_row0 B hzr
    | succ d ihd =>
      intro B hB hd hzr
      have hpf := pf_swap_adj (m + 1) B hB d hd
      have hzr' : ∀ j, swapAdjMat B d hd ⟨d, by omega⟩ j = 0 := by
        intro j
        simp only [swapAdjMat]
        have hsw : swapAdj d hd ⟨d, by omega⟩ = ⟨d + 1, hd⟩ := by
          apply Fin.ext; unfold swapAdj; simp
        rw [hsw]
        exact hzr _
      have hzero := ihd (swapAdjMat B d hd) (swapAdjMat_isSkew hB d hd) (by omega) hzr'
      omega

/-- Elementary row-and-column addition: adds row `s` to row `r` and column `s` to column `r` (for `r ≠ s`). -/
def addRowCol {n : Nat} (A : Mat n) (r s : Fin n) : Mat n :=
  fun i j =>
    A i j + (if i = r then A s j else 0) + (if j = r then A i s else 0) +
    (if i = r ∧ j = r then A s s else 0)

theorem addRowCol_isSkew {n : Nat} {A : Mat n} (hA : IsSkew n A) (r s : Fin n) :
    IsSkew n (addRowCol A r s) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · simp only [addRowCol, hA.1]
    by_cases h : i = r
    · subst h; simp only [↓reduceIte, and_self, Int.zero_add, Int.add_zero]
      rw [hA.2 s i]; omega
    · simp [h]
  · simp only [addRowCol, hA.1 s, Int.add_zero]
    rw [hA.2 i j, hA.2 s j, hA.2 i s]
    by_cases hi : i = r <;> by_cases hj : j = r <;> simp [hi, hj] <;> omega

/-- Base case: adding row/col `0` to row/col `1` preserves `pf` of any skew-symmetric matrix! -/
theorem pf_addRowCol_1_0 {k : Nat} {A : Mat (2 * (k + 1))} (hA : IsSkew (2 * (k + 1)) A) :
    pf (k + 1) (addRowCol A 1 0) = pf (k + 1) A := by
  cases k with
  | zero =>
    simp only [pf, finSum, signPow, Nat.zero_mod, ↓reduceIte, Int.one_mul, Int.mul_one, Int.zero_add]
    change addRowCol A 1 0 0 1 = A 0 1
    simp only [addRowCol, hA.1 0, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, Int.add_zero, false_and]
  | succ m =>
    let B := addRowCol A 1 0
    rw [pf_expand_rows01 B, pf_expand_rows01 A]
    have h1val : (1 : Fin (2 * (m + 2))).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 2))
    have h0ne1 : (0 : Fin (2 * (m + 2))) ≠ 1 := fun h => by
      have hv := congrArg Fin.val h; simp only [Fin.val_zero, h1val] at hv; omega
    have hB01 : B 0 1 = A 0 1 := by
      simp only [B, addRowCol, h0ne1, ↓reduceIte, hA.1 0, Int.add_zero, false_and]
    have hBsub0 : subMat B 0 = subMat A 0 := by
      funext i j
      simp only [subMat, B, addRowCol]
      have hne : ∀ t : Fin (2 * (m + 1)), (skipIdx 0 t).succ ≠ (1 : Fin (2 * (m + 2))) := by
        intro t h; have hv := congrArg Fin.val h
        unfold skipIdx at hv
        have hnotlt : ¬ t.val < (0 : Fin (2 * (m + 1) + 1)).val := by simp
        simp only [hnotlt, ↓reduceDIte, Fin.val_succ, h1val] at hv
        omega
      simp [hne i, hne j]
    have hB0a : ∀ a : Fin (2 * m + 2), B 0 a.succ.succ = A 0 a.succ.succ := by
      intro a
      have hne : a.succ.succ ≠ (1 : Fin (2 * (m + 2))) := fun h => by
        have hv := congrArg Fin.val h; simp only [Fin.val_succ, h1val] at hv; omega
      simp only [B, addRowCol, h0ne1, hne, ↓reduceIte, Int.add_zero, false_and]
    have hB1b : ∀ b : Fin (2 * m + 2), B 1 b.succ.succ = A 1 b.succ.succ + A 0 b.succ.succ := by
      intro b
      have hne : b.succ.succ ≠ (1 : Fin (2 * (m + 2))) := fun h => by
        have hv := congrArg Fin.val h; simp only [Fin.val_succ, h1val] at hv; omega
      simp only [B, addRowCol, hne, ↓reduceIte, Int.add_zero, and_false]
    have hBsub4 : ∀ a b : Fin (2 * m + 2), subMat4 B a b = subMat4 A a b := by
      intro a b; funext i j
      simp only [subMat4, B, addRowCol]
      have hne : ∀ x : Fin (2 * m + 2), x.succ.succ ≠ (1 : Fin (2 * (m + 2))) := fun x h => by
        have hv := congrArg Fin.val h; simp only [Fin.val_succ, h1val] at hv; omega
      simp [hne]
    rw [hB01, hBsub0]
    congr 1
    have hdiff :
        finSum (2 * m + 2) (fun a => finSum (2 * m + 2) (fun b =>
          pairSign a.val b.val * B 0 a.succ.succ * B 1 b.succ.succ * pf m (subMat4 B a b))) =
        finSum (2 * m + 2) (fun a => finSum (2 * m + 2) (fun b =>
          pairSign a.val b.val * A 0 a.succ.succ * A 1 b.succ.succ * pf m (subMat4 A a b))) +
        finSum (2 * m + 2) (fun a => finSum (2 * m + 2) (fun b =>
          pairSign a.val b.val * A 0 a.succ.succ * A 0 b.succ.succ * pf m (subMat4 A a b))) := by
      rw [← finSum_add]
      apply finSum_congr; intro a
      rw [← finSum_add]
      apply finSum_congr; intro b
      rw [hB0a a, hB1b b, hBsub4 a b]
      generalize pairSign a.val b.val = s
      generalize A 0 a.succ.succ = x
      generalize A 1 b.succ.succ = y1
      generalize A 0 b.succ.succ = y0
      generalize pf m (subMat4 A a b) = z
      rw [Int.mul_add, Int.add_mul]
    rw [hdiff]
    have hzero : finSum (2 * m + 2) (fun a => finSum (2 * m + 2) (fun b =>
        pairSign a.val b.val * A 0 a.succ.succ * A 0 b.succ.succ * pf m (subMat4 A a b))) = 0 := by
      apply finSum_double_skew
      · intro a; simp [pairSign]
      · intro a b
        by_cases hab : a = b
        · subst hab; simp [pairSign]
        · rw [pairSign_skew a.val b.val, subMat4_symm A hab]
          generalize pairSign b.val a.val = s
          generalize A 0 a.succ.succ = x
          generalize A 0 b.succ.succ = y
          generalize pf m (subMat4 A b a) = z
          have hxy : s * x * y = s * y * x := by rw [Int.mul_right_comm s x y]
          rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, hxy]
    rw [hzero, Int.add_zero]

/-- Conjugation commutes with `addRowCol` under `swapAdj`. -/
theorem swapAdjMat_addRowCol {n : Nat} (A : Mat n) (r s : Fin n) (p : Nat) (hp : p + 1 < n) :
    swapAdjMat (addRowCol A r s) p hp =
      addRowCol (swapAdjMat A p hp) (swapAdj p hp r) (swapAdj p hp s) := by
  funext i j
  simp only [swapAdjMat, addRowCol]
  have heq : ∀ x y : Fin n, (swapAdj p hp x = y) ↔ (x = swapAdj p hp y) := by
    intro x y; constructor <;> intro h
    · rw [← h, swapAdj_involutive]
    · rw [h, swapAdj_involutive]
  simp only [heq i r, heq j r, swapAdj_involutive]

/-- General elementary congruence invariance: for ANY skew-symmetric `A : Mat (2*k)` and ANY `r ≠ s`,
    `pf k (addRowCol A r s) = pf k A`! -/
theorem pf_addRowCol {k : Nat} {A : Mat (2 * k)} (hA : IsSkew (2 * k) A)
    {r s : Fin (2 * k)} (hrs : r ≠ s) :
    pf k (addRowCol A r s) = pf k A := by
  cases k with
  | zero => exact Fin.elim0 r
  | succ m =>
    -- Step 1: reduce any `s` down to `0` by induction on `s.val`
    suffices hs0 : ∀ (sv : Nat) (B : Mat (2 * (m + 1))), IsSkew (2 * (m + 1)) B →
        (hsv : sv < 2 * (m + 1)) → ∀ (r : Fin (2 * (m + 1))), r ≠ ⟨sv, hsv⟩ →
        pf (m + 1) (addRowCol B r ⟨sv, hsv⟩) = pf (m + 1) B by
      exact hs0 s.val A hA s.isLt r hrs
    intro sv
    induction sv with
    | zero =>
      -- Now `s = 0`, `r ≠ 0`, so `r.val ≥ 1`: reduce `r.val` down to `1` by induction on `r.val - 1`
      intro B hB _ r hr0
      suffices hr1 : ∀ (d : Nat) (C : Mat (2 * (m + 1))), IsSkew (2 * (m + 1)) C →
          (hd : d + 1 < 2 * (m + 1)) →
          pf (m + 1) (addRowCol C ⟨d + 1, hd⟩ 0) = pf (m + 1) C by
        have hpos : 0 < r.val := by
          have : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
          omega
        have hr_lt : r.val < 2 * (m + 1) := r.isLt
        have hr_eq : r = ⟨(r.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hr_eq]
        exact hr1 (r.val - 1) B hB (by omega)
      intro d
      induction d with
      | zero =>
        intro C hC _
        exact pf_addRowCol_1_0 hC
      | succ d ihd =>
        intro C hC hd
        -- Swap `d + 1` and `d + 2` (since `d + 1 ≥ 1`, index `0` is fixed!)
        have hp : (d + 1) + 1 < 2 * (m + 1) := hd
        have hpf1 := pf_swap_adj (m + 1) (addRowCol C ⟨d + 1 + 1, hd⟩ 0) (addRowCol_isSkew hC _ _) (d + 1) hp
        have hpf2 := pf_swap_adj (m + 1) C hC (d + 1) hp
        rw [swapAdjMat_addRowCol] at hpf1
        have hsw_r : swapAdj (d + 1) hp ⟨d + 1 + 1, hd⟩ = ⟨d + 1, by omega⟩ := by
          apply Fin.ext; unfold swapAdj
          have hne : d + 2 ≠ d + 1 := by omega
          simp [hne]
        have hsw_0 : swapAdj (d + 1) hp (0 : Fin (2 * (m + 1))) = 0 := by
          apply Fin.ext; unfold swapAdj
          have hne1 : (0 : Fin (2 * (m + 1))).val ≠ d + 1 := by simp only [Fin.val_zero]; omega
          have hne2 : (0 : Fin (2 * (m + 1))).val ≠ d + 1 + 1 := by simp only [Fin.val_zero]; omega
          simp [hne1, hne2]
        rw [hsw_r, hsw_0] at hpf1
        have hih := ihd (swapAdjMat C (d + 1) hp) (swapAdjMat_isSkew hC (d + 1) hp) (by omega)
        rw [hih, hpf2] at hpf1
        omega
    | succ sv ihs =>
      intro B hB hsv r hrs
      -- Swap `sv` and `sv + 1` so `s` moves from `sv + 1` down to `sv`!
      have hpf1 := pf_swap_adj (m + 1) (addRowCol B r ⟨sv + 1, hsv⟩) (addRowCol_isSkew hB _ _) sv hsv
      have hpf2 := pf_swap_adj (m + 1) B hB sv hsv
      rw [swapAdjMat_addRowCol] at hpf1
      have hsw_s : swapAdj sv hsv ⟨sv + 1, hsv⟩ = ⟨sv, by omega⟩ := by
        apply Fin.ext; unfold swapAdj; simp [show sv + 1 ≠ sv by omega]
      have hne' : swapAdj sv hsv r ≠ ⟨sv, by omega⟩ := by
        intro heq
        apply hrs
        have := congrArg (swapAdj sv hsv) heq
        rw [swapAdj_involutive] at this
        have hback : swapAdj sv hsv ⟨sv, by omega⟩ = ⟨sv + 1, hsv⟩ := by
          apply Fin.ext; unfold swapAdj; simp
        rw [hback] at this
        exact this
      rw [hsw_s] at hpf1
      have hih := ihs (swapAdjMat B sv hsv) (swapAdjMat_isSkew hB sv hsv) (by omega) (swapAdj sv hsv r) hne'
      omega

end TournamentPfaffianMod16
