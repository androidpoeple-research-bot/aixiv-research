/-
  FiberDecomp.lean
  Exact finite-fiber decomposition of c3(D(A)) and c4(D(A)) over projection supports
  of size s ∈ {2, 3, 4}, proving Theorem 1, the exact c3-invariance base case,
  and Theorem 4 (extremal upper bound and equality characterization).
  Pure-Init Lean 4.37.1, zero Mathlib, zero sorry, zero native_decide.
-/
import Statement

namespace SkewDoublingC4

/-- Embed `(i : Fin k, b : Bool)` into `Fin (2 * k)` via `2 * i + b`. -/
def vtx {k : Nat} (i : Fin k) (b : Bool) : Fin (2 * k) :=
  ⟨2 * i.val + (if b then 1 else 0), by cases b <;> dsimp <;> omega⟩

theorem vtx_div {k : Nat} (i : Fin k) (b : Bool) :
    (vtx i b).val / 2 = i.val := by
  cases b <;> dsimp [vtx] <;> omega

theorem vtx_mod {k : Nat} (i : Fin k) (b : Bool) :
    decide ((vtx i b).val % 2 = 1) = b := by
  cases b <;> dsimp [vtx] <;> simp [Nat.add_mod]

theorem skewDouble_adj_vtx {k : Nat} (A : Tour k) (i j : Fin k) (bu bv : Bool) :
    (skewDouble A).adj (vtx i bu) (vtx j bv) =
    if i = j then (!bu) && bv
    else if bu == bv then A.adj i j
    else !A.adj i j := by
  change skewDoubleAdj A (vtx i bu) (vtx j bv) = _
  unfold skewDoubleAdj
  have hdi : (vtx i bu).val / 2 = i.val := vtx_div i bu
  have hdj : (vtx j bv).val / 2 = j.val := vtx_div j bv
  have hmi : decide ((vtx i bu).val % 2 = 1) = bu := vtx_mod i bu
  have hmj : decide ((vtx j bv).val % 2 = 1) = bv := vtx_mod j bv
  simp only [hdi, hdj, hmi, hmj]
  by_cases h : i = j
  · subst h; simp
  · have hv : i.val ≠ j.val := fun heq => h (Fin.ext heq)
    simp [h, hv]

theorem sumFin_double_bool {k : Nat} (f : Fin (2 * k) → Nat) :
    sumFin (2 * k) f = sumFin k (fun i => f (vtx i false) + f (vtx i true)) := by
  rw [sumFin_double]
  apply sumFin_congr
  intro i
  rfl

/-- Sum over all `2^3 = 8` copy-bit triples. -/
def sumBits3 (f : Bool → Bool → Bool → Nat) : Nat :=
  f false false false + f false false true + f false true false + f false true true +
  f true false false + f true false true + f true true false + f true true true

/-- Sum over all `2^4 = 16` copy-bit quadruples. -/
def sumBits4 (f : Bool → Bool → Bool → Bool → Nat) : Nat :=
  sumBits3 (fun b1 b2 b3 => f false b1 b2 b3) +
  sumBits3 (fun b1 b2 b3 => f true b1 b2 b3)

/-! ### Part 1: Exact Finite-Fiber Decomposition of `c3(D(A))` -/

def w3 {k : Nat} (A : Tour k) (i0 i1 i2 : Fin k) : Nat :=
  sumBits3 fun b0 b1 b2 =>
    if isC3 (skewDouble A) (vtx i0 b0) (vtx i1 b1) (vtx i2 b2) then 1 else 0

theorem c3_skewDouble_as_w3 {k : Nat} (A : Tour k) :
    c3 (skewDouble A) =
    sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => w3 A i0 i1 i2 := by
  unfold c3
  rw [sumFin_double_bool]
  apply sumFin_congr; intro i0
  rw [sumFin_double_bool, sumFin_double_bool, ← sumFin_add]
  apply sumFin_congr; intro i1
  rw [sumFin_double_bool, sumFin_double_bool, sumFin_double_bool, sumFin_double_bool]
  rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
  apply sumFin_congr; intro i2
  unfold w3 sumBits3
  dsimp only
  omega

theorem w3_eq_zero_of_bad {k : Nat} (A : Tour k) (i0 i1 i2 : Fin k)
    (hbad : i1.val < i0.val ∨ i2.val < i0.val ∨ (i0 = i1 ∧ i1 = i2)) :
    w3 A i0 i1 i2 = 0 := by
  have hzero : ∀ b0 b1 b2 : Bool,
      isC3 (skewDouble A) (vtx i0 b0) (vtx i1 b1) (vtx i2 b2) = false := by
    intro b0 b1 b2
    unfold isC3
    rcases hbad with h1 | h2 | ⟨h01, h12⟩
    · have : ¬ (vtx i0 b0).val < (vtx i1 b1).val := by
        cases b0 <;> cases b1 <;> dsimp [vtx] <;> omega
      simp [this]
    · have : ¬ (vtx i0 b0).val < (vtx i2 b2).val := by
        cases b0 <;> cases b2 <;> dsimp [vtx] <;> omega
      simp [this]
    · subst h01; subst h12
      cases b0 <;> cases b1 <;> cases b2 <;> simp [vtx]
  unfold w3 sumBits3
  simp [hzero]

theorem w3_partition {k : Nat} (A : Tour k) (i0 i1 i2 : Fin k) :
    w3 A i0 i1 i2 =
    (if i1 = i0 ∧ i0.val < i2.val then w3 A i0 i1 i2 else 0) +
    (if i0.val < i1.val ∧ i2 = i0 then w3 A i0 i1 i2 else 0) +
    (if i0.val < i1.val ∧ i2 = i1 then w3 A i0 i1 i2 else 0) +
    (if i0.val < i1.val ∧ i1.val < i2.val then w3 A i0 i1 i2 else 0) +
    (if i0.val < i2.val ∧ i2.val < i1.val then w3 A i0 i1 i2 else 0) := by
  by_cases hbad : i1.val < i0.val ∨ i2.val < i0.val ∨ (i0 = i1 ∧ i1 = i2)
  · rw [w3_eq_zero_of_bad A i0 i1 i2 hbad]
    simp
  · have hge1 : i0.val ≤ i1.val := by omega
    have hge2 : i0.val ≤ i2.val := by omega
    have hnotall : ¬ (i0.val = i1.val ∧ i1.val = i2.val) := by
      intro ⟨h1, h2⟩
      exact hbad (Or.inr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩))
    by_cases h01 : i0.val = i1.val
    · have h1 : i1 = i0 := Fin.ext h01.symm
      have h02 : i0.val < i2.val := by omega
      have hnot20 : ¬ i2.val < i0.val := by omega
      subst h1
      simp [h02, hnot20]
    · have h01lt : i0.val < i1.val := by omega
      have hn1 : i1 ≠ i0 := fun heq => h01 (congrArg Fin.val heq).symm
      by_cases h02 : i0.val = i2.val
      · have h2 : i2 = i0 := Fin.ext h02.symm
        have hn01 : i0 ≠ i1 := Ne.symm hn1
        have hnot10 : ¬ i1.val < i0.val := by omega
        subst h2
        simp [hn1, h01lt, hn01, hnot10]
      · have h02lt : i0.val < i2.val := by omega
        have hn20 : i2 ≠ i0 := fun heq => h02 (congrArg Fin.val heq).symm
        by_cases h12 : i1.val = i2.val
        · have h21 : i2 = i1 := Fin.ext h12.symm
          subst h21
          simp [hn1, h01lt]
        · have hn21 : i2 ≠ i1 := fun heq => h12 (congrArg Fin.val heq).symm
          by_cases hlt : i1.val < i2.val
          · have hngt : ¬ i2.val < i1.val := by omega
            simp [hn1, h01lt, hn20, hn21, hlt, hngt]
          · have hgt : i2.val < i1.val := by omega
            simp [hn1, h01lt, hn20, hn21, hlt, hgt, h02lt]

theorem w3_fiber2_eq {k : Nat} (A : Tour k) (i j : Fin k) (hij : i.val < j.val) :
    w3 A i i j + w3 A i j i + w3 A i j j = 2 := by
  have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
  have hne' : j ≠ i := Ne.symm hne
  have hasym : A.adj j i = !A.adj i j := A.asym j i hne'
  have hlt : ∀ b0 b1 : Bool, decide ((vtx i b0).val < (vtx j b1).val) = true := by
    intro b0 b1; cases b0 <;> cases b1 <;> simp [vtx] <;> omega
  have hlt_same : ∀ (x : Fin k) (b0 b1 : Bool),
      decide ((vtx x b0).val < (vtx x b1).val) = ((!b0) && b1) := by
    intro x b0 b1; cases b0 <;> cases b1 <;> simp [vtx]
  have hne_ij : ∀ b0 b1 : Bool, decide (vtx i b0 ≠ vtx j b1) = true := by
    intro b0 b1; simp only [decide_eq_true_eq]
    intro heq; have := congrArg Fin.val heq; cases b0 <;> cases b1 <;> dsimp [vtx] at this <;> omega
  have hne_ji : ∀ b0 b1 : Bool, decide (vtx j b0 ≠ vtx i b1) = true := by
    intro b0 b1; simp only [decide_eq_true_eq]
    intro heq; have := congrArg Fin.val heq; cases b0 <;> cases b1 <;> dsimp [vtx] at this <;> omega
  have hne_same : ∀ (x : Fin k) (b0 b1 : Bool),
      decide (vtx x b0 ≠ vtx x b1) = (b0 != b1) := by
    intro x b0 b1; cases b0 <;> cases b1 <;> simp [vtx]
  unfold w3 sumBits3 isC3
  simp only [skewDouble_adj_vtx, hne, hne', ↓reduceIte, hasym,
    hlt, hlt_same, hne_ij, hne_ji, hne_same]
  cases A.adj i j <;> rfl

theorem w3_fiber3_eq {k : Nat} (A : Tour k) (i j l : Fin k)
    (hij : i.val < j.val) (hjl : j.val < l.val) :
    w3 A i j l + w3 A i l j = 2 := by
  have hil : i.val < l.val := Nat.lt_trans hij hjl
  have hne_ij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
  have hne_ji : j ≠ i := Ne.symm hne_ij
  have hne_il : i ≠ l := fun h => by have := congrArg Fin.val h; omega
  have hne_li : l ≠ i := Ne.symm hne_il
  have hne_jl : j ≠ l := fun h => by have := congrArg Fin.val h; omega
  have hne_lj : l ≠ j := Ne.symm hne_jl
  have ha_ji : A.adj j i = !A.adj i j := A.asym j i hne_ji
  have ha_li : A.adj l i = !A.adj i l := A.asym l i hne_li
  have ha_lj : A.adj l j = !A.adj j l := A.asym l j hne_lj
  have hlt : ∀ {x y : Fin k}, x.val < y.val → ∀ b0 b1 : Bool,
      decide ((vtx x b0).val < (vtx y b1).val) = true := by
    intro x y hxy b0 b1; cases b0 <;> cases b1 <;> simp [vtx] <;> omega
  have hne_v : ∀ {x y : Fin k}, x ≠ y → ∀ b0 b1 : Bool,
      decide (vtx x b0 ≠ vtx y b1) = true := by
    intro x y hxy b0 b1; simp only [decide_eq_true_eq]
    intro heq; apply hxy; apply Fin.ext
    have := congrArg Fin.val heq; cases b0 <;> cases b1 <;> dsimp [vtx] at this <;> omega
  unfold w3 sumBits3 isC3
  simp only [skewDouble_adj_vtx, hne_ij, hne_ji, hne_il, hne_li, hne_jl, hne_lj,
    ↓reduceIte, ha_ji, ha_li, ha_lj,
    hlt hij, hlt hil, hne_v hne_jl, hne_v hne_lj]
  cases A.adj i j <;> cases A.adj i l <;> cases A.adj j l <;> rfl

/-- Exact `c3`-invariance of skew-doubling: `c3(D(A)) = 2 * C(k + 1, 3)`. -/
theorem c3_skewDouble_exact {k : Nat} (A : Tour k) :
    c3 (skewDouble A) = 2 * binom (k + 1) 3 := by
  rw [c3_skewDouble_as_w3]
  have hpart :
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => w3 A i0 i1 i2) =
      (sumFin k fun i => sumFin k fun j => if i.val < j.val then w3 A i i j else 0) +
      (sumFin k fun i => sumFin k fun j => if i.val < j.val then w3 A i j i else 0) +
      (sumFin k fun i => sumFin k fun j => if i.val < j.val then w3 A i j j else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l =>
        if i.val < j.val ∧ j.val < l.val then w3 A i j l else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l =>
        if i.val < j.val ∧ j.val < l.val then w3 A i l j else 0) := by
    have hpw :
        (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => w3 A i0 i1 i2) =
        (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 =>
          if i1 = i0 ∧ i0.val < i2.val then w3 A i0 i1 i2 else 0) +
        (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 =>
          if i0.val < i1.val ∧ i2 = i0 then w3 A i0 i1 i2 else 0) +
        (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 =>
          if i0.val < i1.val ∧ i2 = i1 then w3 A i0 i1 i2 else 0) +
        (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 =>
          if i0.val < i1.val ∧ i1.val < i2.val then w3 A i0 i1 i2 else 0) +
        (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 =>
          if i0.val < i2.val ∧ i2.val < i1.val then w3 A i0 i1 i2 else 0) := by
      simp only [← sumFin_add]
      apply sumFin_congr; intro i0
      apply sumFin_congr; intro i1
      apply sumFin_congr; intro i2
      exact w3_partition A i0 i1 i2
    rw [hpw]
    have t1 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 =>
        if i1 = i0 ∧ i0.val < i2.val then w3 A i0 i1 i2 else 0) =
        (sumFin k fun i => sumFin k fun j => if i.val < j.val then w3 A i i j else 0) := by
      apply sumFin_congr; intro i0
      rw [sumFin_comm]
      apply sumFin_congr; intro i2
      have hcongr : (sumFin k fun i1 => if i1 = i0 ∧ i0.val < i2.val then w3 A i0 i1 i2 else 0) =
          (sumFin k fun i1 => if i1 = i0 then (if i0.val < i2.val then w3 A i0 i1 i2 else 0) else 0) := by
        apply sumFin_congr; intro i1
        by_cases h1 : i1 = i0 <;> by_cases h2 : i0.val < i2.val <;> simp [h1, h2]
      rw [hcongr, sumFin_ite_eq]
    have t2 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 =>
        if i0.val < i1.val ∧ i2 = i0 then w3 A i0 i1 i2 else 0) =
        (sumFin k fun i => sumFin k fun j => if i.val < j.val then w3 A i j i else 0) := by
      apply sumFin_congr; intro i0
      apply sumFin_congr; intro i1
      have hcongr : (sumFin k fun i2 => if i0.val < i1.val ∧ i2 = i0 then w3 A i0 i1 i2 else 0) =
          (sumFin k fun i2 => if i2 = i0 then (if i0.val < i1.val then w3 A i0 i1 i2 else 0) else 0) := by
        apply sumFin_congr; intro i2
        by_cases h1 : i2 = i0 <;> by_cases h2 : i0.val < i1.val <;> simp [h1, h2]
      rw [hcongr, sumFin_ite_eq]
    have t3 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 =>
        if i0.val < i1.val ∧ i2 = i1 then w3 A i0 i1 i2 else 0) =
        (sumFin k fun i => sumFin k fun j => if i.val < j.val then w3 A i j j else 0) := by
      apply sumFin_congr; intro i0
      apply sumFin_congr; intro i1
      have hcongr : (sumFin k fun i2 => if i0.val < i1.val ∧ i2 = i1 then w3 A i0 i1 i2 else 0) =
          (sumFin k fun i2 => if i2 = i1 then (if i0.val < i1.val then w3 A i0 i1 i2 else 0) else 0) := by
        apply sumFin_congr; intro i2
        by_cases h1 : i2 = i1 <;> by_cases h2 : i0.val < i1.val <;> simp [h1, h2]
      rw [hcongr, sumFin_ite_eq]
    have t5 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 =>
        if i0.val < i2.val ∧ i2.val < i1.val then w3 A i0 i1 i2 else 0) =
        (sumFin k fun i => sumFin k fun j => sumFin k fun l =>
          if i.val < j.val ∧ j.val < l.val then w3 A i l j else 0) := by
      apply sumFin_congr; intro i0
      rw [sumFin_comm]
    rw [t1, t2, t3, t5]
  rw [hpart]
  have hs2 :
      (sumFin k fun i => sumFin k fun j => if i.val < j.val then w3 A i i j else 0) +
      (sumFin k fun i => sumFin k fun j => if i.val < j.val then w3 A i j i else 0) +
      (sumFin k fun i => sumFin k fun j => if i.val < j.val then w3 A i j j else 0) =
      2 * binom k 2 := by
    rw [← sumFin_lt2 k, ← sumFin_mul_left]
    simp only [← sumFin_add, ← sumFin_mul_left]
    apply sumFin_congr; intro i
    apply sumFin_congr; intro j
    by_cases h : i.val < j.val
    · simp only [ite_eq_left h, Nat.mul_one]
      exact w3_fiber2_eq A i j h
    · simp [h]
  have hs3 :
      (sumFin k fun i => sumFin k fun j => sumFin k fun l =>
        if i.val < j.val ∧ j.val < l.val then w3 A i j l else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l =>
        if i.val < j.val ∧ j.val < l.val then w3 A i l j else 0) =
      2 * binom k 3 := by
    rw [← sumFin_lt3 k, ← sumFin_mul_left]
    simp only [← sumFin_add, ← sumFin_mul_left]
    apply sumFin_congr; intro i
    apply sumFin_congr; intro j
    apply sumFin_congr; intro l
    by_cases h : i.val < j.val ∧ j.val < l.val
    · simp only [h]
      exact w3_fiber3_eq A i j l h.1 h.2
    · simp [h]
  rw [binom_pascal]
  omega

/-! ### Part 2: Exact Finite-Fiber Decomposition of `c4(D(A))` -/

def w4 {k : Nat} (A : Tour k) (i0 i1 i2 i3 : Fin k) : Nat :=
  sumBits4 fun b0 b1 b2 b3 =>
    if isC4 (skewDouble A) (vtx i0 b0) (vtx i1 b1) (vtx i2 b2) (vtx i3 b3) then 1 else 0

theorem c4_skewDouble_as_w4 {k : Nat} (A : Tour k) :
    c4 (skewDouble A) =
    sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      w4 A i0 i1 i2 i3 := by
  unfold c4
  rw [sumFin_double_bool]
  apply sumFin_congr; intro i0
  rw [sumFin_double_bool, sumFin_double_bool, ← sumFin_add]
  apply sumFin_congr; intro i1
  rw [sumFin_double_bool, sumFin_double_bool, sumFin_double_bool, sumFin_double_bool]
  rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
  apply sumFin_congr; intro i2
  rw [sumFin_double_bool, sumFin_double_bool, sumFin_double_bool, sumFin_double_bool,
      sumFin_double_bool, sumFin_double_bool, sumFin_double_bool, sumFin_double_bool]
  simp only [← sumFin_add]
  apply sumFin_congr; intro i3
  unfold w4 sumBits4 sumBits3
  dsimp only
  omega

theorem w4_eq_zero_of_bad {k : Nat} (A : Tour k) (i0 i1 i2 i3 : Fin k)
    (hbad : i1.val < i0.val ∨ i2.val < i0.val ∨ i3.val < i0.val ∨
            (i0 = i1 ∧ i1 = i2) ∨ (i0 = i1 ∧ i1 = i3) ∨
            (i0 = i2 ∧ i2 = i3) ∨ (i1 = i2 ∧ i2 = i3)) :
    w4 A i0 i1 i2 i3 = 0 := by
  have hzero : ∀ b0 b1 b2 b3 : Bool,
      isC4 (skewDouble A) (vtx i0 b0) (vtx i1 b1) (vtx i2 b2) (vtx i3 b3) = false := by
    intro b0 b1 b2 b3
    unfold isC4
    rcases hbad with h1 | h2 | h3 | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have : ¬ (vtx i0 b0).val < (vtx i1 b1).val := by cases b0 <;> cases b1 <;> dsimp [vtx] <;> omega
      simp [this]
    · have : ¬ (vtx i0 b0).val < (vtx i2 b2).val := by cases b0 <;> cases b2 <;> dsimp [vtx] <;> omega
      simp [this]
    · have : ¬ (vtx i0 b0).val < (vtx i3 b3).val := by cases b0 <;> cases b3 <;> dsimp [vtx] <;> omega
      simp [this]
    · subst ha; subst hb; cases b0 <;> cases b1 <;> cases b2 <;> simp [vtx]
    · subst ha; subst hb; cases b0 <;> cases b1 <;> cases b3 <;> simp [vtx]
    · subst ha; subst hb; cases b0 <;> cases b2 <;> cases b3 <;> simp [vtx]
    · subst ha; subst hb; cases b1 <;> cases b2 <;> cases b3 <;> simp [vtx]
  unfold w4 sumBits4 sumBits3
  simp [hzero]

local macro "solve_leaf" : tactic =>
  `(tactic| (
    repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
    omega))

/-- Fast 21-leaf partition lemma on natural numbers `(a, b, c, d)` with `a ≤ b, c, d` and no triple equal. -/
theorem nat4_partition (a b c d val : Nat)
    (hab : a ≤ b) (hac : a ≤ c) (had : a ≤ d)
    (h1 : ¬ (a = b ∧ b = c)) (h2 : ¬ (a = b ∧ b = d))
    (h3 : ¬ (a = c ∧ c = d)) (h4 : ¬ (b = c ∧ c = d)) :
    val =
    (if b = a ∧ a < c ∧ d = c then val else 0) +
    (if a < b ∧ c = a ∧ d = b then val else 0) +
    (if a < b ∧ c = b ∧ d = a then val else 0) +
    (if b = a ∧ a < c ∧ c < d then val else 0) +
    (if b = a ∧ a < d ∧ d < c then val else 0) +
    (if c = a ∧ a < b ∧ b < d then val else 0) +
    (if c = a ∧ a < d ∧ d < b then val else 0) +
    (if d = a ∧ a < b ∧ b < c then val else 0) +
    (if d = a ∧ a < c ∧ c < b then val else 0) +
    (if a < b ∧ c = b ∧ b < d then val else 0) +
    (if a < b ∧ b < c ∧ d = b then val else 0) +
    (if a < c ∧ c < b ∧ d = c then val else 0) +
    (if a < b ∧ b < c ∧ d = c then val else 0) +
    (if a < c ∧ c < b ∧ d = b then val else 0) +
    (if a < d ∧ d < b ∧ c = b then val else 0) +
    (if a < b ∧ b < c ∧ c < d then val else 0) +
    (if a < b ∧ b < d ∧ d < c then val else 0) +
    (if a < c ∧ c < b ∧ b < d then val else 0) +
    (if a < c ∧ c < d ∧ d < b then val else 0) +
    (if a < d ∧ d < b ∧ b < c then val else 0) +
    (if a < d ∧ d < c ∧ c < b then val else 0) := by
  by_cases hba : b = a
  · by_cases hcd : c = d
    · solve_leaf
    · by_cases hlt : c < d
      · solve_leaf
      · solve_leaf
  · by_cases hca : c = a
    · by_cases hdb : d = b
      · solve_leaf
      · by_cases hlt : b < d
        · solve_leaf
        · solve_leaf
    · by_cases hda : d = a
      · by_cases hcb : c = b
        · solve_leaf
        · by_cases hlt : b < c
          · solve_leaf
          · solve_leaf
      · by_cases hcb : c = b
        · by_cases hbd : b < d
          · solve_leaf
          · solve_leaf
        · by_cases hbc : b < c
          · by_cases hdb : d = b
            · solve_leaf
            · by_cases hdc : d = c
              · solve_leaf
              · by_cases hcd : c < d
                · solve_leaf
                · by_cases hbd : b < d
                  · solve_leaf
                  · solve_leaf
          · by_cases hdc : d = c
            · solve_leaf
            · by_cases hdb : d = b
              · solve_leaf
              · by_cases hbd : b < d
                · solve_leaf
                · by_cases hcd : c < d
                  · solve_leaf
                  · solve_leaf

theorem w4_partition {k : Nat} (A : Tour k) (i0 i1 i2 i3 : Fin k) :
    w4 A i0 i1 i2 i3 =
    (if i1 = i0 ∧ i0.val < i2.val ∧ i3 = i2 then w4 A i0 i1 i2 i3 else 0) +
    (if i0.val < i1.val ∧ i2 = i0 ∧ i3 = i1 then w4 A i0 i1 i2 i3 else 0) +
    (if i0.val < i1.val ∧ i2 = i1 ∧ i3 = i0 then w4 A i0 i1 i2 i3 else 0) +
    (if i1 = i0 ∧ i0.val < i2.val ∧ i2.val < i3.val then w4 A i0 i1 i2 i3 else 0) +
    (if i1 = i0 ∧ i0.val < i3.val ∧ i3.val < i2.val then w4 A i0 i1 i2 i3 else 0) +
    (if i2 = i0 ∧ i0.val < i1.val ∧ i1.val < i3.val then w4 A i0 i1 i2 i3 else 0) +
    (if i2 = i0 ∧ i0.val < i3.val ∧ i3.val < i1.val then w4 A i0 i1 i2 i3 else 0) +
    (if i3 = i0 ∧ i0.val < i1.val ∧ i1.val < i2.val then w4 A i0 i1 i2 i3 else 0) +
    (if i3 = i0 ∧ i0.val < i2.val ∧ i2.val < i1.val then w4 A i0 i1 i2 i3 else 0) +
    (if i0.val < i1.val ∧ i2 = i1 ∧ i1.val < i3.val then w4 A i0 i1 i2 i3 else 0) +
    (if i0.val < i1.val ∧ i1.val < i2.val ∧ i3 = i1 then w4 A i0 i1 i2 i3 else 0) +
    (if i0.val < i2.val ∧ i2.val < i1.val ∧ i3 = i2 then w4 A i0 i1 i2 i3 else 0) +
    (if i0.val < i1.val ∧ i1.val < i2.val ∧ i3 = i2 then w4 A i0 i1 i2 i3 else 0) +
    (if i0.val < i2.val ∧ i2.val < i1.val ∧ i3 = i1 then w4 A i0 i1 i2 i3 else 0) +
    (if i0.val < i3.val ∧ i3.val < i1.val ∧ i2 = i1 then w4 A i0 i1 i2 i3 else 0) +
    (if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val then w4 A i0 i1 i2 i3 else 0) +
    (if i0.val < i1.val ∧ i1.val < i3.val ∧ i3.val < i2.val then w4 A i0 i1 i2 i3 else 0) +
    (if i0.val < i2.val ∧ i2.val < i1.val ∧ i1.val < i3.val then w4 A i0 i1 i2 i3 else 0) +
    (if i0.val < i2.val ∧ i2.val < i3.val ∧ i3.val < i1.val then w4 A i0 i1 i2 i3 else 0) +
    (if i0.val < i3.val ∧ i3.val < i1.val ∧ i1.val < i2.val then w4 A i0 i1 i2 i3 else 0) +
    (if i0.val < i3.val ∧ i3.val < i2.val ∧ i2.val < i1.val then w4 A i0 i1 i2 i3 else 0) := by
  by_cases hbad : i1.val < i0.val ∨ i2.val < i0.val ∨ i3.val < i0.val ∨
      (i0 = i1 ∧ i1 = i2) ∨ (i0 = i1 ∧ i1 = i3) ∨
      (i0 = i2 ∧ i2 = i3) ∨ (i1 = i2 ∧ i2 = i3)
  · rw [w4_eq_zero_of_bad A i0 i1 i2 i3 hbad]; simp
  · have hfin : ∀ (x y : Fin k), (x = y) ↔ (x.val = y.val) := fun x y => ⟨congrArg Fin.val, Fin.ext⟩
    simp only [hfin]
    exact nat4_partition i0.val i1.val i2.val i3.val (w4 A i0 i1 i2 i3)
      (by omega) (by omega) (by omega)
      (fun ⟨a, b⟩ => hbad (Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext a, Fin.ext b⟩)))))
      (fun ⟨a, b⟩ => hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext a, Fin.ext b⟩))))))
      (fun ⟨a, b⟩ => hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext a, Fin.ext b⟩)))))))
      (fun ⟨a, b⟩ => hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Fin.ext a, Fin.ext b⟩)))))))

/-! ### Exact Finite-Fiber Evaluations for `s = 2, 3, 4` -/

/-- Size-2 fiber count of `c4(D(A))`: every 2-subset `{i < j}` contributes exactly `1`. -/
def c4Fiber2 {k : Nat} (A : Tour k) (i j : Fin k) : Nat :=
  w4 A i i j j + w4 A i j i j + w4 A i j j i

theorem c4Fiber2_eq_one {k : Nat} (A : Tour k) (i j : Fin k) (hij : i.val < j.val) :
    c4Fiber2 A i j = 1 := by
  have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
  have hne' : j ≠ i := Ne.symm hne
  have hasym : A.adj j i = !A.adj i j := A.asym j i hne'
  have hlt : ∀ b0 b1 : Bool, decide ((vtx i b0).val < (vtx j b1).val) = true := by
    intro b0 b1; cases b0 <;> cases b1 <;> simp [vtx] <;> omega
  have hlt_same : ∀ (x : Fin k) (b0 b1 : Bool),
      decide ((vtx x b0).val < (vtx x b1).val) = ((!b0) && b1) := by
    intro x b0 b1; cases b0 <;> cases b1 <;> simp [vtx]
  have hne_ij : ∀ b0 b1 : Bool, decide (vtx i b0 ≠ vtx j b1) = true := by
    intro b0 b1; simp only [decide_eq_true_eq]
    intro heq; have := congrArg Fin.val heq; cases b0 <;> cases b1 <;> dsimp [vtx] at this <;> omega
  have hne_ji : ∀ b0 b1 : Bool, decide (vtx j b0 ≠ vtx i b1) = true := by
    intro b0 b1; simp only [decide_eq_true_eq]
    intro heq; have := congrArg Fin.val heq; cases b0 <;> cases b1 <;> dsimp [vtx] at this <;> omega
  have hne_same : ∀ (x : Fin k) (b0 b1 : Bool),
      decide (vtx x b0 ≠ vtx x b1) = (b0 != b1) := by
    intro x b0 b1; cases b0 <;> cases b1 <;> simp [vtx]
  unfold c4Fiber2 w4 sumBits4 sumBits3 isC4
  simp only [skewDouble_adj_vtx, hne, hne', ↓reduceIte, hasym,
    hlt, hlt_same, hne_ij, hne_ji, hne_same]
  cases A.adj i j <;> rfl

/-- Size-3 fiber count of `c4(D(A))`: every 3-subset `{i < j < l}` contributes exactly `9`. -/
def c4Fiber3 {k : Nat} (A : Tour k) (i j l : Fin k) : Nat :=
  w4 A i i j l + w4 A i i l j + w4 A i j i l + w4 A i l i j + w4 A i j l i + w4 A i l j i +
  w4 A i j j l + w4 A i j l j + w4 A i l j j +
  w4 A i j l l + w4 A i l j l + w4 A i l l j

theorem c4Fiber3_eq_nine {k : Nat} (A : Tour k) (i j l : Fin k)
    (hij : i.val < j.val) (hjl : j.val < l.val) :
    c4Fiber3 A i j l = 9 := by
  have hil : i.val < l.val := Nat.lt_trans hij hjl
  have hne_ij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
  have hne_ji : j ≠ i := Ne.symm hne_ij
  have hne_il : i ≠ l := fun h => by have := congrArg Fin.val h; omega
  have hne_li : l ≠ i := Ne.symm hne_il
  have hne_jl : j ≠ l := fun h => by have := congrArg Fin.val h; omega
  have hne_lj : l ≠ j := Ne.symm hne_jl
  have ha_ji : A.adj j i = !A.adj i j := A.asym j i hne_ji
  have ha_li : A.adj l i = !A.adj i l := A.asym l i hne_li
  have ha_lj : A.adj l j = !A.adj j l := A.asym l j hne_lj
  have hlt : ∀ {x y : Fin k}, x.val < y.val → ∀ b0 b1 : Bool,
      decide ((vtx x b0).val < (vtx y b1).val) = true := by
    intro x y hxy b0 b1; cases b0 <;> cases b1 <;> simp [vtx] <;> omega
  have hlt_same : ∀ (x : Fin k) (b0 b1 : Bool),
      decide ((vtx x b0).val < (vtx x b1).val) = ((!b0) && b1) := by
    intro x b0 b1; cases b0 <;> cases b1 <;> simp [vtx]
  have hne_v : ∀ {x y : Fin k}, x ≠ y → ∀ b0 b1 : Bool,
      decide (vtx x b0 ≠ vtx y b1) = true := by
    intro x y hxy b0 b1; simp only [decide_eq_true_eq]
    intro heq; apply hxy; apply Fin.ext
    have := congrArg Fin.val heq; cases b0 <;> cases b1 <;> dsimp [vtx] at this <;> omega
  have hne_same : ∀ (x : Fin k) (b0 b1 : Bool),
      decide (vtx x b0 ≠ vtx x b1) = (b0 != b1) := by
    intro x b0 b1; cases b0 <;> cases b1 <;> simp [vtx]
  unfold c4Fiber3 w4 sumBits4 sumBits3 isC4
  simp only [skewDouble_adj_vtx, hne_ij, hne_ji, hne_il, hne_li, hne_jl, hne_lj,
    ↓reduceIte, ha_ji, ha_li, ha_lj,
    hlt hij, hlt hil, hlt_same,
    hne_v hne_ij, hne_v hne_ji, hne_v hne_il, hne_v hne_li, hne_v hne_jl, hne_v hne_lj, hne_same]
  cases A.adj i j <;> cases A.adj i l <;> cases A.adj j l <;> rfl

/-- Size-4 fiber count of `c4(D(A))` over `{i < j < l < m}`. -/
def c4Fiber4 {k : Nat} (A : Tour k) (i j l m : Fin k) : Nat :=
  w4 A i j l m + w4 A i j m l + w4 A i l j m + w4 A i l m j + w4 A i m j l + w4 A i m l j

/-- Number of directed 3-cycles in the induced 3-subtournament on `{a < b < c}`. -/
def c3Tri {k : Nat} (A : Tour k) (a b c : Fin k) : Nat :=
  (if A.adj a b && A.adj b c && A.adj c a then 1 else 0) +
  (if A.adj a c && A.adj c b && A.adj b a then 1 else 0)

/-- Number of directed 3-cycles in the induced 4-subtournament on `{i < j < l < m}`. -/
def c3Sub4 {k : Nat} (A : Tour k) (i j l m : Fin k) : Nat :=
  c3Tri A i j l + c3Tri A i j m + c3Tri A i l m + c3Tri A j l m

/-- Number of directed 4-cycles in the induced 4-subtournament on `{i < j < l < m}`. -/
def c4Sub4 {k : Nat} (A : Tour k) (i j l m : Fin k) : Nat :=
  (if A.adj i j && A.adj j l && A.adj l m && A.adj m i then 1 else 0) +
  (if A.adj i j && A.adj j m && A.adj m l && A.adj l i then 1 else 0) +
  (if A.adj i l && A.adj l j && A.adj j m && A.adj m i then 1 else 0) +
  (if A.adj i l && A.adj l m && A.adj m j && A.adj j i then 1 else 0) +
  (if A.adj i m && A.adj m j && A.adj j l && A.adj l i then 1 else 0) +
  (if A.adj i m && A.adj m l && A.adj l j && A.adj j i then 1 else 0)

/-- Pure boolean evaluation of a single 4-distinct-fiber cycle permutation. -/
def perm4Bool (a01 a12 a23 a30 : Bool) : Nat :=
  sumBits4 fun b0 b1 b2 b3 =>
    if (if b0 == b1 then a01 else !a01) &&
       (if b1 == b2 then a12 else !a12) &&
       (if b2 == b3 then a23 else !a23) &&
       (if b3 == b0 then a30 else !a30) then 1 else 0

theorem w4_distinct_eq {k : Nat} (A : Tour k) (i x y z : Fin k)
    (hix : i.val < x.val) (hiy : i.val < y.val) (hiz : i.val < z.val)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    w4 A i x y z = perm4Bool (A.adj i x) (A.adj x y) (A.adj y z) (A.adj z i) := by
  have hne_ix : i ≠ x := fun h => by have := congrArg Fin.val h; omega
  have hne_zi : z ≠ i := fun h => by have := congrArg Fin.val h; omega
  have hlt : ∀ {p q : Fin k}, p.val < q.val → ∀ b0 b1 : Bool,
      decide ((vtx p b0).val < (vtx q b1).val) = true := by
    intro p q hpq b0 b1; cases b0 <;> cases b1 <;> simp [vtx] <;> omega
  have hne_v : ∀ {p q : Fin k}, p ≠ q → ∀ b0 b1 : Bool,
      decide (vtx p b0 ≠ vtx q b1) = true := by
    intro p q hpq b0 b1; simp only [decide_eq_true_eq]
    intro heq; apply hpq; apply Fin.ext
    have := congrArg Fin.val heq; cases b0 <;> cases b1 <;> dsimp [vtx] at this <;> omega
  unfold w4 perm4Bool sumBits4 sumBits3 isC4
  simp only [skewDouble_adj_vtx, hne_ix, hxy, hyz, hne_zi, ↓reduceIte,
    hlt hix, hlt hiy, hlt hiz, hne_v hxy, hne_v hxz, hne_v hyz, Bool.true_and]

/-- Pure boolean evaluation of `c4Fiber4` on the 6 arcs of a 4-tournament. -/
def fiber4Bool (e01 e02 e03 e12 e13 e23 : Bool) : Nat :=
  perm4Bool e01 e12 e23 (!e03) +
  perm4Bool e01 e13 (!e23) (!e02) +
  perm4Bool e02 (!e12) e13 (!e03) +
  perm4Bool e02 e23 (!e13) (!e01) +
  perm4Bool e03 (!e13) e12 (!e02) +
  perm4Bool e03 (!e23) (!e12) (!e01)

def c3Sub4Bool (e01 e02 e03 e12 e13 e23 : Bool) : Nat :=
  let tri (x y z : Bool) : Nat :=
    (if x && y && !z then 1 else 0) + (if z && !y && !x then 1 else 0)
  tri e01 e12 e02 + tri e01 e13 e03 + tri e02 e23 e03 + tri e12 e23 e13

def c4Sub4Bool (e01 e02 e03 e12 e13 e23 : Bool) : Nat :=
  (if e01 && e12 && e23 && !e03 then 1 else 0) +
  (if e01 && e13 && !e23 && !e02 then 1 else 0) +
  (if e02 && !e12 && e13 && !e03 then 1 else 0) +
  (if e02 && e23 && !e13 && !e01 then 1 else 0) +
  (if e03 && !e13 && e12 && !e02 then 1 else 0) +
  (if e03 && !e23 && !e12 && !e01 then 1 else 0)

theorem fiber4Bool_exact (e01 e02 e03 e12 e13 e23 : Bool) :
    (fiber4Bool e01 e02 e03 e12 e13 e23 : Int) =
    8 - 8 * (c3Sub4Bool e01 e02 e03 e12 e13 e23 : Int) +
    16 * (c4Sub4Bool e01 e02 e03 e12 e13 e23 : Int) := by
  cases e01 <;> cases e02 <;> cases e03 <;> cases e12 <;> cases e13 <;> cases e23 <;> rfl

theorem fiber4Bool_le_eight (e01 e02 e03 e12 e13 e23 : Bool) :
    fiber4Bool e01 e02 e03 e12 e13 e23 ≤ 8 := by
  cases e01 <;> cases e02 <;> cases e03 <;> cases e12 <;> cases e13 <;> cases e23 <;> decide

theorem fiber4Bool_eq_eight_iff (e01 e02 e03 e12 e13 e23 : Bool) :
    fiber4Bool e01 e02 e03 e12 e13 e23 = 8 ↔
    (c3Sub4Bool e01 e02 e03 e12 e13 e23 = 0 ∨ c3Sub4Bool e01 e02 e03 e12 e13 e23 = 2) := by
  cases e01 <;> cases e02 <;> cases e03 <;> cases e12 <;> cases e13 <;> cases e23 <;> decide

theorem c4Fiber4_eq_bool {k : Nat} (A : Tour k) (i j l m : Fin k)
    (hij : i.val < j.val) (hjl : j.val < l.val) (hlm : l.val < m.val) :
    c4Fiber4 A i j l m = fiber4Bool (A.adj i j) (A.adj i l) (A.adj i m) (A.adj j l) (A.adj j m) (A.adj l m) ∧
    c3Sub4 A i j l m = c3Sub4Bool (A.adj i j) (A.adj i l) (A.adj i m) (A.adj j l) (A.adj j m) (A.adj l m) ∧
    c4Sub4 A i j l m = c4Sub4Bool (A.adj i j) (A.adj i l) (A.adj i m) (A.adj j l) (A.adj j m) (A.adj l m) := by
  have hil : i.val < l.val := Nat.lt_trans hij hjl
  have him : i.val < m.val := Nat.lt_trans hil hlm
  have hne_ji : j ≠ i := fun h => by have := congrArg Fin.val h; omega
  have hne_li : l ≠ i := fun h => by have := congrArg Fin.val h; omega
  have hne_mi : m ≠ i := fun h => by have := congrArg Fin.val h; omega
  have hne_jl : j ≠ l := fun h => by have := congrArg Fin.val h; omega
  have hne_lj : l ≠ j := Ne.symm hne_jl
  have hne_jm : j ≠ m := fun h => by have := congrArg Fin.val h; omega
  have hne_mj : m ≠ j := Ne.symm hne_jm
  have hne_lm : l ≠ m := fun h => by have := congrArg Fin.val h; omega
  have hne_ml : m ≠ l := Ne.symm hne_lm
  have ha_ji : A.adj j i = !A.adj i j := A.asym j i hne_ji
  have ha_li : A.adj l i = !A.adj i l := A.asym l i hne_li
  have ha_mi : A.adj m i = !A.adj i m := A.asym m i hne_mi
  have ha_lj : A.adj l j = !A.adj j l := A.asym l j hne_lj
  have ha_mj : A.adj m j = !A.adj j m := A.asym m j hne_mj
  have ha_ml : A.adj m l = !A.adj l m := A.asym m l hne_ml
  refine ⟨?_, ?_, ?_⟩
  · unfold c4Fiber4 fiber4Bool
    rw [w4_distinct_eq A i j l m hij hil him hne_jl hne_jm hne_lm,
        w4_distinct_eq A i j m l hij him hil hne_jm hne_jl hne_ml,
        w4_distinct_eq A i l j m hil hij him hne_lj hne_lm hne_jm,
        w4_distinct_eq A i l m j hil him hij hne_lm hne_lj hne_mj,
        w4_distinct_eq A i m j l him hij hil hne_mj hne_ml hne_jl,
        w4_distinct_eq A i m l j him hil hij hne_ml hne_mj hne_lj,
        ha_ji, ha_li, ha_mi, ha_lj, ha_mj, ha_ml]
  · unfold c3Sub4 c3Tri c3Sub4Bool
    simp only [ha_ji, ha_li, ha_mi, ha_lj, ha_mj, ha_ml]
  · unfold c4Sub4 c4Sub4Bool
    simp only [ha_ji, ha_li, ha_mi, ha_lj, ha_mj, ha_ml]

theorem c4Fiber4_exact {k : Nat} (A : Tour k) (i j l m : Fin k)
    (hij : i.val < j.val) (hjl : j.val < l.val) (hlm : l.val < m.val) :
    (c4Fiber4 A i j l m : Int) = 8 - 8 * (c3Sub4 A i j l m : Int) + 16 * (c4Sub4 A i j l m : Int) := by
  have ⟨h1, h2, h3⟩ := c4Fiber4_eq_bool A i j l m hij hjl hlm
  rw [h1, h2, h3]
  exact fiber4Bool_exact _ _ _ _ _ _

theorem c4Fiber4_le_eight {k : Nat} (A : Tour k) (i j l m : Fin k)
    (hij : i.val < j.val) (hjl : j.val < l.val) (hlm : l.val < m.val) :
    c4Fiber4 A i j l m ≤ 8 := by
  have ⟨h1, _, _⟩ := c4Fiber4_eq_bool A i j l m hij hjl hlm
  rw [h1]
  exact fiber4Bool_le_eight _ _ _ _ _ _

theorem c4Fiber4_eq_eight_iff {k : Nat} (A : Tour k) (i j l m : Fin k)
    (hij : i.val < j.val) (hjl : j.val < l.val) (hlm : l.val < m.val) :
    c4Fiber4 A i j l m = 8 ↔ (c3Sub4 A i j l m = 0 ∨ c3Sub4 A i j l m = 2) := by
  have ⟨h1, h2, _⟩ := c4Fiber4_eq_bool A i j l m hij hjl hlm
  rw [h1, h2]
  exact fiber4Bool_eq_eight_iff _ _ _ _ _ _

/-! ### Double-Counting Sums over `4`-Subsets -/

/-- `c3 A` equals the sum of `c3Tri A a b c` over `a < b < c`. -/
theorem c3_eq_sum_c3Tri {k : Nat} (A : Tour k) :
    c3 A = sumFin k fun a => sumFin k fun b => sumFin k fun c =>
      if a.val < b.val ∧ b.val < c.val then c3Tri A a b c else 0 := by
  unfold c3
  have hsplit :
      (sumFin k fun u0 => sumFin k fun u1 => sumFin k fun u2 =>
        if isC3 A u0 u1 u2 then 1 else 0) =
      (sumFin k fun u0 => sumFin k fun u1 => sumFin k fun u2 =>
        if u0.val < u1.val ∧ u1.val < u2.val then (if isC3 A u0 u1 u2 then 1 else 0) else 0) +
      (sumFin k fun u0 => sumFin k fun u1 => sumFin k fun u2 =>
        if u0.val < u2.val ∧ u2.val < u1.val then (if isC3 A u0 u1 u2 then 1 else 0) else 0) := by
    rw [← sumFin_add]; apply sumFin_congr; intro u0
    rw [← sumFin_add]; apply sumFin_congr; intro u1
    rw [← sumFin_add]; apply sumFin_congr; intro u2
    unfold isC3
    by_cases h1 : u0.val < u1.val ∧ u1.val < u2.val
    · have h2 : ¬ (u0.val < u2.val ∧ u2.val < u1.val) := by omega
      simp [h1, h2]
    · by_cases h2 : u0.val < u2.val ∧ u2.val < u1.val
      · simp [h1, h2]
      · have hzero : (decide (u0.val < u1.val) && decide (u0.val < u2.val) && decide (u1 ≠ u2)) = false := by
          by_cases h01 : u0.val < u1.val
          · by_cases h02 : u0.val < u2.val
            · have heq : u1 = u2 := Fin.ext (by omega)
              simp [heq]
            · simp [h02]
          · simp [h01]
        rw [ite_eq_right h1, ite_eq_right h2, hzero]; rfl
  rw [hsplit]
  have hswap :
      (sumFin k fun u0 => sumFin k fun u1 => sumFin k fun u2 =>
        if u0.val < u2.val ∧ u2.val < u1.val then (if isC3 A u0 u1 u2 then 1 else 0) else 0) =
      (sumFin k fun u0 => sumFin k fun u2 => sumFin k fun u1 =>
        if u0.val < u2.val ∧ u2.val < u1.val then (if isC3 A u0 u1 u2 then 1 else 0) else 0) := by
    apply sumFin_congr; intro u0
    exact sumFin_comm _
  rw [hswap, ← sumFin_add]
  apply sumFin_congr; intro a
  rw [← sumFin_add]; apply sumFin_congr; intro b
  rw [← sumFin_add]; apply sumFin_congr; intro c
  by_cases h : a.val < b.val ∧ b.val < c.val
  · simp only [ite_eq_left h]
    have hac : a.val < c.val := Nat.lt_trans h.1 h.2
    have hbc : b ≠ c := fun heq => by have := congrArg Fin.val heq; omega
    have hcb : c ≠ b := Ne.symm hbc
    unfold isC3 c3Tri
    simp [h.1, hac, hbc, hcb]
  · simp [h]

/-- Helper: number of indices `d ∈ Fin k` distinct from `a < b < c` is `k - 3`. -/
theorem count_other_than_3 {k : Nat} (a b c : Fin k) (hab : a.val < b.val) (hbc : b.val < c.val) :
    (sumFin k fun d => if d.val < a.val ∨ (a.val < d.val ∧ d.val < b.val) ∨
                          (b.val < d.val ∧ d.val < c.val) ∨ c.val < d.val then 1 else 0) + 3 = k := by
  have htot :
      (sumFin k fun d => if d.val < a.val ∨ (a.val < d.val ∧ d.val < b.val) ∨
                            (b.val < d.val ∧ d.val < c.val) ∨ c.val < d.val then 1 else 0) +
      (sumFin k fun d => if d = a then 1 else 0) +
      (sumFin k fun d => if d = b then 1 else 0) +
      (sumFin k fun d => if d = c then 1 else 0) = k := by
    rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
    refine Eq.trans (b := sumFin k fun _ => 1) ?_ (by rw [sumFin_const, Nat.mul_one])
    apply sumFin_congr; intro d
    by_cases hda : d = a
    · rw [hda]
      have hnb : a ≠ b := fun h => by have := congrArg Fin.val h; omega
      have hnc : a ≠ c := fun h => by have := congrArg Fin.val h; omega
      have hnot : ¬ (a.val < a.val ∨ (a.val < a.val ∧ a.val < b.val) ∨ (b.val < a.val ∧ a.val < c.val) ∨ c.val < a.val) := by omega
      simp [hnb, hnc]; omega
    · by_cases hdb : d = b
      · rw [hdb]
        have hna : b ≠ a := fun h => by have := congrArg Fin.val h; omega
        have hnc : b ≠ c := fun h => by have := congrArg Fin.val h; omega
        have hnot : ¬ (b.val < a.val ∨ (a.val < b.val ∧ b.val < b.val) ∨ (b.val < b.val ∧ b.val < c.val) ∨ c.val < b.val) := by omega
        simp [hna, hnc]; omega
      · by_cases hdc : d = c
        · rw [hdc]
          have hna : c ≠ a := fun h => by have := congrArg Fin.val h; omega
          have hnb : c ≠ b := fun h => by have := congrArg Fin.val h; omega
          have hnot : ¬ (c.val < a.val ∨ (a.val < c.val ∧ c.val < b.val) ∨ (b.val < c.val ∧ c.val < c.val) ∨ c.val < c.val) := by omega
          simp [hna, hnb]; omega
        · have hda' : d.val ≠ a.val := fun h => hda (Fin.ext h)
          have hdb' : d.val ≠ b.val := fun h => hdb (Fin.ext h)
          have hdc' : d.val ≠ c.val := fun h => hdc (Fin.ext h)
          have hyes : d.val < a.val ∨ (a.val < d.val ∧ d.val < b.val) ∨ (b.val < d.val ∧ d.val < c.val) ∨ c.val < d.val := by omega
          simp [hda, hdb, hdc, hyes]
  rw [sumFin_ite_eq a (fun _ => 1), sumFin_ite_eq b (fun _ => 1), sumFin_ite_eq c (fun _ => 1)] at htot
  omega

/-- Double-counting `c3Sub4` over all 4-subsets equals `(k - 3) * c3 A` (over `Int`, valid for all `k`). -/
theorem sum_c3Sub4_exact {k : Nat} (A : Tour k) :
    ((sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
      if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c3Sub4 A i j l m else 0) : Int) =
    ((k : Int) - 3) * (c3 A : Int) := by
  have hnat :
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c3Sub4 A i j l m else 0) =
      (k - 3) * c3 A := by
    have hsplit :
        (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
          if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c3Sub4 A i j l m else 0) =
        (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
          if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c3Tri A i j l else 0) +
        (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
          if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c3Tri A i j m else 0) +
        (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
          if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c3Tri A i l m else 0) +
        (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
          if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c3Tri A j l m else 0) := by
      simp only [← sumFin_add]
      apply sumFin_congr; intro i
      apply sumFin_congr; intro j
      apply sumFin_congr; intro l
      apply sumFin_congr; intro m
      by_cases h : i.val < j.val ∧ j.val < l.val ∧ l.val < m.val
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h]; unfold c3Sub4; omega
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h]
    rw [hsplit]
    -- Reindex each of the 4 sums so the 3 triangle vertices are (a, b, c) and the 4th vertex is d
    have s2 :
        (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
          if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c3Tri A i j m else 0) =
        (sumFin k fun a => sumFin k fun b => sumFin k fun c => sumFin k fun d =>
          if a.val < b.val ∧ b.val < d.val ∧ d.val < c.val then c3Tri A a b c else 0) := by
      apply sumFin_congr; intro a
      apply sumFin_congr; intro b
      exact sumFin_comm _
    have s3 :
        (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
          if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c3Tri A i l m else 0) =
        (sumFin k fun a => sumFin k fun b => sumFin k fun c => sumFin k fun d =>
          if a.val < d.val ∧ d.val < b.val ∧ b.val < c.val then c3Tri A a b c else 0) := by
      apply sumFin_congr; intro a
      rw [sumFin_comm]
      apply sumFin_congr; intro b
      exact sumFin_comm _
    have s4 :
        (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
          if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c3Tri A j l m else 0) =
        (sumFin k fun a => sumFin k fun b => sumFin k fun c => sumFin k fun d =>
          if d.val < a.val ∧ a.val < b.val ∧ b.val < c.val then c3Tri A a b c else 0) := by
      rw [sumFin_comm]
      apply sumFin_congr; intro a
      rw [sumFin_comm]
      apply sumFin_congr; intro b
      exact sumFin_comm _
    rw [s2, s3, s4]
    rw [c3_eq_sum_c3Tri, ← sumFin_mul_left]
    simp only [← sumFin_add, ← sumFin_mul_left]
    apply sumFin_congr; intro a
    apply sumFin_congr; intro b
    apply sumFin_congr; intro c
    by_cases h : a.val < b.val ∧ b.val < c.val
    · rw [ite_eq_left h]
      have hcnt := count_other_than_3 a b c h.1 h.2
      have hcomb :
          (sumFin k fun d =>
            (if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then c3Tri A a b c else 0) +
            (if a.val < b.val ∧ b.val < d.val ∧ d.val < c.val then c3Tri A a b c else 0) +
            (if a.val < d.val ∧ d.val < b.val ∧ b.val < c.val then c3Tri A a b c else 0) +
            (if d.val < a.val ∧ a.val < b.val ∧ b.val < c.val then c3Tri A a b c else 0)) =
          (sumFin k fun d =>
            (if d.val < a.val ∨ (a.val < d.val ∧ d.val < b.val) ∨
                (b.val < d.val ∧ d.val < c.val) ∨ c.val < d.val then 1 else 0) * c3Tri A a b c) := by
        apply sumFin_congr; intro d
        by_cases h1 : d.val < a.val
        · have h2 : ¬ (a.val < d.val ∧ d.val < b.val) := by omega
          have h3 : ¬ (b.val < d.val ∧ d.val < c.val) := by omega
          have h4 : ¬ c.val < d.val := by omega
          simp [h.1, h.2, h1, h2, h3, h4]
        · by_cases h2 : a.val < d.val ∧ d.val < b.val
          · have h3 : ¬ (b.val < d.val ∧ d.val < c.val) := by omega
            have h4 : ¬ c.val < d.val := by omega
            simp [h.1, h.2, h1, h2.1, h2.2, h3, h4]
          · by_cases h3 : b.val < d.val ∧ d.val < c.val
            · have h4 : ¬ c.val < d.val := by omega
              simp [h.1, h.2, h1, h2, h3.1, h3.2, h4]
            · by_cases h4 : c.val < d.val
              · simp [h.1, h.2, h1, h2, h3, h4]
              · have n1 : ¬ (a.val < b.val ∧ b.val < c.val ∧ c.val < d.val) := by omega
                have n2 : ¬ (a.val < b.val ∧ b.val < d.val ∧ d.val < c.val) := by omega
                have n3 : ¬ (a.val < d.val ∧ d.val < b.val ∧ b.val < c.val) := by omega
                have n4 : ¬ (d.val < a.val ∧ a.val < b.val ∧ b.val < c.val) := by omega
                simp [n3, h1, h2, h3, h4]
      rw [hcomb]
      have hmul_r : ∀ (n : Nat) (f : Fin n → Nat) (c : Nat),
          sumFin n (fun i => f i * c) = sumFin n f * c := by
        intro n f c; induction n with
        | zero => simp [sumFin]
        | succ n ih => simp only [sumFin, ih, Nat.add_mul]
      rw [hmul_r]
      have hsub : (sumFin k fun d => if d.val < a.val ∨ (a.val < d.val ∧ d.val < b.val) ∨
          (b.val < d.val ∧ d.val < c.val) ∨ c.val < d.val then 1 else 0) = k - 3 := by omega
      rw [hsub]
    · simp only [h, ↓reduceIte, Nat.mul_zero]
      apply sumFin_eq_zero; intro d
      have h1 : ¬ (a.val < b.val ∧ b.val < c.val ∧ c.val < d.val) := fun hx => h ⟨hx.1, hx.2.1⟩
      have h2 : ¬ (a.val < b.val ∧ b.val < d.val ∧ d.val < c.val) := fun hx => h ⟨hx.1, Nat.lt_trans hx.2.1 hx.2.2⟩
      have h3 : ¬ (a.val < d.val ∧ d.val < b.val ∧ b.val < c.val) := fun hx => h ⟨Nat.lt_trans hx.1 hx.2.1, hx.2.2⟩
      have h4 : ¬ (d.val < a.val ∧ a.val < b.val ∧ b.val < c.val) := fun hx => h ⟨hx.2.1, hx.2.2⟩
      simp [h1, h2, h3]
  rw [hnat]
  by_cases hk : 3 ≤ k
  · have hsub : ((k - 3 : Nat) : Int) = (k : Int) - 3 := by omega
    rw [Int.natCast_mul, hsub]
  · have hc3_zero : c3 A = 0 := by
      rw [c3_eq_sum_c3Tri]
      apply sumFin_eq_zero; intro a
      apply sumFin_eq_zero; intro b
      apply sumFin_eq_zero; intro c
      have hnot : ¬ (a.val < b.val ∧ b.val < c.val) := by omega
      simp [hnot]
    rw [hc3_zero]
    simp

/-- Double-counting `c4Sub4` over all 4-subsets equals `c4 A`. -/
theorem sum_c4Sub4_exact {k : Nat} (A : Tour k) :
    (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
      if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c4Sub4 A i j l m else 0) = c4 A := by
  symm
  unfold c4
  have hpart :
      (sumFin k fun u0 => sumFin k fun u1 => sumFin k fun u2 => sumFin k fun u3 =>
        if isC4 A u0 u1 u2 u3 then 1 else 0) =
      (sumFin k fun u0 => sumFin k fun u1 => sumFin k fun u2 => sumFin k fun u3 =>
        if u0.val < u1.val ∧ u1.val < u2.val ∧ u2.val < u3.val then (if isC4 A u0 u1 u2 u3 then 1 else 0) else 0) +
      (sumFin k fun u0 => sumFin k fun u1 => sumFin k fun u2 => sumFin k fun u3 =>
        if u0.val < u1.val ∧ u1.val < u3.val ∧ u3.val < u2.val then (if isC4 A u0 u1 u2 u3 then 1 else 0) else 0) +
      (sumFin k fun u0 => sumFin k fun u1 => sumFin k fun u2 => sumFin k fun u3 =>
        if u0.val < u2.val ∧ u2.val < u1.val ∧ u1.val < u3.val then (if isC4 A u0 u1 u2 u3 then 1 else 0) else 0) +
      (sumFin k fun u0 => sumFin k fun u1 => sumFin k fun u2 => sumFin k fun u3 =>
        if u0.val < u2.val ∧ u2.val < u3.val ∧ u3.val < u1.val then (if isC4 A u0 u1 u2 u3 then 1 else 0) else 0) +
      (sumFin k fun u0 => sumFin k fun u1 => sumFin k fun u2 => sumFin k fun u3 =>
        if u0.val < u3.val ∧ u3.val < u1.val ∧ u1.val < u2.val then (if isC4 A u0 u1 u2 u3 then 1 else 0) else 0) +
      (sumFin k fun u0 => sumFin k fun u1 => sumFin k fun u2 => sumFin k fun u3 =>
        if u0.val < u3.val ∧ u3.val < u2.val ∧ u2.val < u1.val then (if isC4 A u0 u1 u2 u3 then 1 else 0) else 0) := by
    simp only [← sumFin_add]
    apply sumFin_congr; intro u0
    apply sumFin_congr; intro u1
    apply sumFin_congr; intro u2
    apply sumFin_congr; intro u3
    by_cases hvalid : u0.val < u1.val ∧ u0.val < u2.val ∧ u0.val < u3.val ∧
                      u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3
    · have h12 : u1.val ≠ u2.val := fun h => hvalid.2.2.2.1 (Fin.ext h)
      have h13 : u1.val ≠ u3.val := fun h => hvalid.2.2.2.2.1 (Fin.ext h)
      have h23 : u2.val ≠ u3.val := fun h => hvalid.2.2.2.2.2 (Fin.ext h)
      by_cases a1 : u1.val < u2.val <;> by_cases a2 : u2.val < u3.val <;> by_cases a3 : u1.val < u3.val
      · have n1 : ¬ u3.val < u2.val := by omega
        have n2 : ¬ u2.val < u1.val := by omega
        have n3 : ¬ u3.val < u1.val := by omega
        simp [hvalid.1, a1, a2, n1, n2, n3]
      · omega
      · have b1 : u3.val < u2.val := by omega
        have n2 : ¬ u2.val < u1.val := by omega
        have n3 : ¬ u3.val < u1.val := by omega
        simp [hvalid.1, a1, a2, a3, b1, n2, n3]
      · have b1 : u3.val < u1.val := by omega
        have n1 : ¬ u2.val < u1.val := by omega
        simp [hvalid.2.2.1, b1, a1, a2, a3, n1]
      · have b1 : u2.val < u1.val := by omega
        have n1 : ¬ u3.val < u1.val := by omega
        have n2 : ¬ u3.val < u2.val := by omega
        simp [hvalid.2.1, b1, a1, a3, n1, n2]
      · have b1 : u3.val < u1.val := by omega
        have b2 : u2.val < u3.val := a2
        have n2 : ¬ u3.val < u2.val := by omega
        simp [hvalid.2.1, b2, b1, a1, a3, n2]
      · omega
      · have b1 : u3.val < u2.val := by omega
        have b2 : u2.val < u1.val := by omega
        simp [hvalid.2.2.1, b1, b2, a1, a2, a3]
    · have hzero : isC4 A u0 u1 u2 u3 = false := by
        unfold isC4
        by_cases h1 : u0.val < u1.val
        · by_cases h2 : u0.val < u2.val
          · by_cases h3 : u0.val < u3.val
            · by_cases h4 : u1 ≠ u2
              · by_cases h5 : u1 ≠ u3
                · have h6 : ¬ u2 ≠ u3 := fun hx => hvalid ⟨h1, h2, h3, h4, h5, hx⟩
                  simp [h6]
                · simp [h5]
              · simp [h4]
            · simp [h3]
          · simp [h2]
        · simp [h1]
      simp [hzero]
  rw [hpart]
  -- Permute each of the 5 non-identity terms to `(i, j, l, m)` with `i < j < l < m`
  have p2 :
      (sumFin k fun u0 => sumFin k fun u1 => sumFin k fun u2 => sumFin k fun u3 =>
        if u0.val < u1.val ∧ u1.val < u3.val ∧ u3.val < u2.val then (if isC4 A u0 u1 u2 u3 then 1 else 0) else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then (if isC4 A i j m l then 1 else 0) else 0) := by
    apply sumFin_congr; intro i; apply sumFin_congr; intro j; exact sumFin_comm _
  have p3 :
      (sumFin k fun u0 => sumFin k fun u1 => sumFin k fun u2 => sumFin k fun u3 =>
        if u0.val < u2.val ∧ u2.val < u1.val ∧ u1.val < u3.val then (if isC4 A u0 u1 u2 u3 then 1 else 0) else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then (if isC4 A i l j m then 1 else 0) else 0) := by
    apply sumFin_congr; intro i; exact sumFin_comm _
  have p4 :
      (sumFin k fun u0 => sumFin k fun u1 => sumFin k fun u2 => sumFin k fun u3 =>
        if u0.val < u2.val ∧ u2.val < u3.val ∧ u3.val < u1.val then (if isC4 A u0 u1 u2 u3 then 1 else 0) else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then (if isC4 A i m j l then 1 else 0) else 0) := by
    apply sumFin_congr; intro i
    rw [sumFin_comm]
    apply sumFin_congr; intro j
    exact sumFin_comm _
  have p5 :
      (sumFin k fun u0 => sumFin k fun u1 => sumFin k fun u2 => sumFin k fun u3 =>
        if u0.val < u3.val ∧ u3.val < u1.val ∧ u1.val < u2.val then (if isC4 A u0 u1 u2 u3 then 1 else 0) else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then (if isC4 A i l m j then 1 else 0) else 0) := by
    apply sumFin_congr; intro i
    have h1 : (sumFin k fun u1 => sumFin k fun u2 => sumFin k fun u3 =>
        if i.val < u3.val ∧ u3.val < u1.val ∧ u1.val < u2.val then (if isC4 A i u1 u2 u3 then 1 else 0) else 0) =
        (sumFin k fun u1 => sumFin k fun u3 => sumFin k fun u2 =>
        if i.val < u3.val ∧ u3.val < u1.val ∧ u1.val < u2.val then (if isC4 A i u1 u2 u3 then 1 else 0) else 0) := by
      apply sumFin_congr; intro u1; exact sumFin_comm _
    rw [h1, sumFin_comm]
  have p6 :
      (sumFin k fun u0 => sumFin k fun u1 => sumFin k fun u2 => sumFin k fun u3 =>
        if u0.val < u3.val ∧ u3.val < u2.val ∧ u2.val < u1.val then (if isC4 A u0 u1 u2 u3 then 1 else 0) else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then (if isC4 A i m l j then 1 else 0) else 0) := by
    apply sumFin_congr; intro i
    have h1 : (sumFin k fun u1 => sumFin k fun u2 => sumFin k fun u3 =>
        if i.val < u3.val ∧ u3.val < u2.val ∧ u2.val < u1.val then (if isC4 A i u1 u2 u3 then 1 else 0) else 0) =
        (sumFin k fun u1 => sumFin k fun u3 => sumFin k fun u2 =>
        if i.val < u3.val ∧ u3.val < u2.val ∧ u2.val < u1.val then (if isC4 A i u1 u2 u3 then 1 else 0) else 0) := by
      apply sumFin_congr; intro u1; exact sumFin_comm _
    rw [h1, sumFin_comm]
    apply sumFin_congr; intro j
    exact sumFin_comm _
  rw [p2, p3, p4, p5, p6]
  simp only [← sumFin_add]
  apply sumFin_congr; intro i
  apply sumFin_congr; intro j
  apply sumFin_congr; intro l
  apply sumFin_congr; intro m
  by_cases h : i.val < j.val ∧ j.val < l.val ∧ l.val < m.val
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h]
    have hij := h.1
    have hjl := h.2.1
    have hlm := h.2.2
    have hil : i.val < l.val := Nat.lt_trans hij hjl
    have him : i.val < m.val := Nat.lt_trans hil hlm
    have hne_jl : decide (j ≠ l) = true := decide_eq_true (fun e => by have := congrArg Fin.val e; omega)
    have hne_lj : decide (l ≠ j) = true := decide_eq_true (fun e => by have := congrArg Fin.val e; omega)
    have hne_jm : decide (j ≠ m) = true := decide_eq_true (fun e => by have := congrArg Fin.val e; omega)
    have hne_mj : decide (m ≠ j) = true := decide_eq_true (fun e => by have := congrArg Fin.val e; omega)
    have hne_lm : decide (l ≠ m) = true := decide_eq_true (fun e => by have := congrArg Fin.val e; omega)
    have hne_ml : decide (m ≠ l) = true := decide_eq_true (fun e => by have := congrArg Fin.val e; omega)
    unfold isC4 c4Sub4
    simp only [hij, hil, him, hne_jl, hne_lj, hne_jm, hne_mj, hne_lm, hne_ml,
      decide_true, Bool.true_and]
    omega
  · simp [h]

/-! ### Exact `c4(D(A))` Fiber Decomposition into `s = 2, 3, 4` Sums -/

/-- Exact decomposition of `c4(D(A))` by projection support cardinality `s ∈ {2, 3, 4}`. -/
theorem c4_skewDouble_fiber_sum {k : Nat} (A : Tour k) :
    c4 (skewDouble A) =
    binom k 2 + 9 * binom k 3 +
    (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
      if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c4Fiber4 A i j l m else 0) := by
  rw [c4_skewDouble_as_w4]
  have hpw :
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 => w4 A i0 i1 i2 i3) =
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i1 = i0 ∧ i0.val < i2.val ∧ i3 = i2 then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i1.val ∧ i2 = i0 ∧ i3 = i1 then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i1.val ∧ i2 = i1 ∧ i3 = i0 then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i1 = i0 ∧ i0.val < i2.val ∧ i2.val < i3.val then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i1 = i0 ∧ i0.val < i3.val ∧ i3.val < i2.val then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i2 = i0 ∧ i0.val < i1.val ∧ i1.val < i3.val then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i2 = i0 ∧ i0.val < i3.val ∧ i3.val < i1.val then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i3 = i0 ∧ i0.val < i1.val ∧ i1.val < i2.val then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i3 = i0 ∧ i0.val < i2.val ∧ i2.val < i1.val then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i1.val ∧ i2 = i1 ∧ i1.val < i3.val then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i1.val ∧ i1.val < i2.val ∧ i3 = i1 then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i2.val ∧ i2.val < i1.val ∧ i3 = i2 then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i1.val ∧ i1.val < i2.val ∧ i3 = i2 then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i2.val ∧ i2.val < i1.val ∧ i3 = i1 then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i3.val ∧ i3.val < i1.val ∧ i2 = i1 then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i1.val ∧ i1.val < i3.val ∧ i3.val < i2.val then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i2.val ∧ i2.val < i1.val ∧ i1.val < i3.val then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i2.val ∧ i2.val < i3.val ∧ i3.val < i1.val then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i3.val ∧ i3.val < i1.val ∧ i1.val < i2.val then w4 A i0 i1 i2 i3 else 0) +
      (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i3.val ∧ i3.val < i2.val ∧ i2.val < i1.val then w4 A i0 i1 i2 i3 else 0) := by
    simp only [← sumFin_add]
    apply sumFin_congr; intro i0
    apply sumFin_congr; intro i1
    apply sumFin_congr; intro i2
    apply sumFin_congr; intro i3
    exact w4_partition A i0 i1 i2 i3
  rw [hpw]
  -- Helper to collapse `if P ∧ x = a then v else 0`
  have collapse : ∀ (a : Fin k) (P : Prop) [Decidable P] (g : Fin k → Nat),
      (sumFin k fun x => if P ∧ x = a then g x else 0) = if P then g a else 0 := by
    intro a P _ g
    have h1 : (sumFin k fun x => if P ∧ x = a then g x else 0) =
              (sumFin k fun x => if x = a then (if P then g x else 0) else 0) := by
      apply sumFin_congr; intro x; by_cases hx : x = a <;> by_cases hp : P <;> simp [hx, hp]
    rw [h1, sumFin_ite_eq]
  have collapse3 : ∀ (a : Fin k) (P Q : Prop) [Decidable P] [Decidable Q] (g : Fin k → Nat),
      (sumFin k fun x => if P ∧ Q ∧ x = a then g x else 0) = if P ∧ Q then g a else 0 := by
    intro a P Q _ _ g
    have h1 : (sumFin k fun x => if P ∧ Q ∧ x = a then g x else 0) =
              (sumFin k fun x => if x = a then (if P ∧ Q then g x else 0) else 0) := by
      apply sumFin_congr; intro x; by_cases hx : x = a <;> by_cases hp : P <;> by_cases hq : Q <;> simp [hx, hp, hq]
    rw [h1, sumFin_ite_eq]
  -- Collapse the 3 size-2 terms
  have s2_1 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i1 = i0 ∧ i0.val < i2.val ∧ i3 = i2 then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => if i.val < j.val then w4 A i i j j else 0) := by
    apply sumFin_congr; intro i0
    have h1 : (sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i1 = i0 ∧ i0.val < i2.val ∧ i3 = i2 then w4 A i0 i1 i2 i3 else 0) =
        (sumFin k fun i1 => if i1 = i0 then (sumFin k fun i2 => if i0.val < i2.val then w4 A i0 i1 i2 i2 else 0) else 0) := by
      apply sumFin_congr; intro i1
      by_cases h : i1 = i0
      · simp only [h, true_and, ↓reduceIte]
        apply sumFin_congr; intro i2; exact collapse i2 (i0.val < i2.val) (fun i3 => w4 A i0 i0 i2 i3)
      · simp only [h, false_and, ↓reduceIte]
        apply sumFin_eq_zero; intro i2; exact sumFin_eq_zero fun _ => rfl
    rw [h1, sumFin_ite_eq]
  have s2_2 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i0.val < i1.val ∧ i2 = i0 ∧ i3 = i1 then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => if i.val < j.val then w4 A i j i j else 0) := by
    apply sumFin_congr; intro i0; apply sumFin_congr; intro i1
    have h1 : (sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i1.val ∧ i2 = i0 ∧ i3 = i1 then w4 A i0 i1 i2 i3 else 0) =
        (sumFin k fun i2 => if i2 = i0 then (if i0.val < i1.val then w4 A i0 i1 i2 i1 else 0) else 0) := by
      apply sumFin_congr; intro i2
      by_cases h : i2 = i0
      · simp only [h, true_and, ↓reduceIte]; exact collapse i1 (i0.val < i1.val) (fun i3 => w4 A i0 i1 i0 i3)
      · simp only [h, false_and, and_false, ↓reduceIte]; exact sumFin_eq_zero fun _ => rfl
    rw [h1, sumFin_ite_eq]
  have s2_3 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i0.val < i1.val ∧ i2 = i1 ∧ i3 = i0 then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => if i.val < j.val then w4 A i j j i else 0) := by
    apply sumFin_congr; intro i0; apply sumFin_congr; intro i1
    have h1 : (sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i1.val ∧ i2 = i1 ∧ i3 = i0 then w4 A i0 i1 i2 i3 else 0) =
        (sumFin k fun i2 => if i2 = i1 then (if i0.val < i1.val then w4 A i0 i1 i2 i0 else 0) else 0) := by
      apply sumFin_congr; intro i2
      by_cases h : i2 = i1
      · simp only [h, true_and, ↓reduceIte]; exact collapse i0 (i0.val < i1.val) (fun i3 => w4 A i0 i1 i1 i3)
      · simp only [h, false_and, and_false, ↓reduceIte]; exact sumFin_eq_zero fun _ => rfl
    rw [h1, sumFin_ite_eq]
  -- Collapse the 12 size-3 terms
  have s3_1 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i1 = i0 ∧ i0.val < i2.val ∧ i2.val < i3.val then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i i j l else 0) := by
    apply sumFin_congr; intro i0
    have h1 : (sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i1 = i0 ∧ i0.val < i2.val ∧ i2.val < i3.val then w4 A i0 i1 i2 i3 else 0) =
        (sumFin k fun i1 => if i1 = i0 then (sumFin k fun i2 => sumFin k fun i3 =>
          if i0.val < i2.val ∧ i2.val < i3.val then w4 A i0 i1 i2 i3 else 0) else 0) := by
      apply sumFin_congr; intro i1
      by_cases h : i1 = i0
      · simp [h]
      · simp only [h, false_and, ↓reduceIte]; apply sumFin_eq_zero; intro i2; exact sumFin_eq_zero fun _ => rfl
    rw [h1, sumFin_ite_eq]
  have s3_2 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i1 = i0 ∧ i0.val < i3.val ∧ i3.val < i2.val then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i i l j else 0) := by
    apply sumFin_congr; intro i0
    have h1 : (sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i1 = i0 ∧ i0.val < i3.val ∧ i3.val < i2.val then w4 A i0 i1 i2 i3 else 0) =
        (sumFin k fun i1 => if i1 = i0 then (sumFin k fun i2 => sumFin k fun i3 =>
          if i0.val < i3.val ∧ i3.val < i2.val then w4 A i0 i1 i2 i3 else 0) else 0) := by
      apply sumFin_congr; intro i1
      by_cases h : i1 = i0
      · simp [h]
      · simp only [h, false_and, ↓reduceIte]; apply sumFin_eq_zero; intro i2; exact sumFin_eq_zero fun _ => rfl
    rw [h1, sumFin_ite_eq, sumFin_comm]
  have s3_3 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i2 = i0 ∧ i0.val < i1.val ∧ i1.val < i3.val then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i j i l else 0) := by
    apply sumFin_congr; intro i0; apply sumFin_congr; intro i1
    have h1 : (sumFin k fun i2 => sumFin k fun i3 =>
        if i2 = i0 ∧ i0.val < i1.val ∧ i1.val < i3.val then w4 A i0 i1 i2 i3 else 0) =
        (sumFin k fun i2 => if i2 = i0 then (sumFin k fun i3 =>
          if i0.val < i1.val ∧ i1.val < i3.val then w4 A i0 i1 i2 i3 else 0) else 0) := by
      apply sumFin_congr; intro i2
      by_cases h : i2 = i0
      · simp [h]
      · simp only [h, false_and, ↓reduceIte]; exact sumFin_eq_zero fun _ => rfl
    rw [h1, sumFin_ite_eq]
  have s3_4 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i2 = i0 ∧ i0.val < i3.val ∧ i3.val < i1.val then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i l i j else 0) := by
    apply sumFin_congr; intro i0
    have h1 : (sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i2 = i0 ∧ i0.val < i3.val ∧ i3.val < i1.val then w4 A i0 i1 i2 i3 else 0) =
        (sumFin k fun i1 => sumFin k fun i3 => if i0.val < i3.val ∧ i3.val < i1.val then w4 A i0 i1 i0 i3 else 0) := by
      apply sumFin_congr; intro i1
      have h2 : (sumFin k fun i2 => sumFin k fun i3 =>
          if i2 = i0 ∧ i0.val < i3.val ∧ i3.val < i1.val then w4 A i0 i1 i2 i3 else 0) =
          (sumFin k fun i2 => if i2 = i0 then (sumFin k fun i3 =>
            if i0.val < i3.val ∧ i3.val < i1.val then w4 A i0 i1 i2 i3 else 0) else 0) := by
        apply sumFin_congr; intro i2
        by_cases h : i2 = i0
        · simp [h]
        · simp only [h, false_and, ↓reduceIte]; exact sumFin_eq_zero fun _ => rfl
      rw [h2, sumFin_ite_eq]
    rw [h1, sumFin_comm]
  have s3_5 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i3 = i0 ∧ i0.val < i1.val ∧ i1.val < i2.val then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i j l i else 0) := by
    apply sumFin_congr; intro i0; apply sumFin_congr; intro i1; apply sumFin_congr; intro i2
    have h1 : (sumFin k fun i3 => if i3 = i0 ∧ i0.val < i1.val ∧ i1.val < i2.val then w4 A i0 i1 i2 i3 else 0) =
              (sumFin k fun i3 => if i3 = i0 then (if i0.val < i1.val ∧ i1.val < i2.val then w4 A i0 i1 i2 i3 else 0) else 0) := by
      apply sumFin_congr; intro i3; by_cases h : i3 = i0 <;> simp [h]
    rw [h1, sumFin_ite_eq]
  have s3_6 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i3 = i0 ∧ i0.val < i2.val ∧ i2.val < i1.val then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i l j i else 0) := by
    apply sumFin_congr; intro i0
    have h1 : (sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i3 = i0 ∧ i0.val < i2.val ∧ i2.val < i1.val then w4 A i0 i1 i2 i3 else 0) =
        (sumFin k fun i1 => sumFin k fun i2 => if i0.val < i2.val ∧ i2.val < i1.val then w4 A i0 i1 i2 i0 else 0) := by
      apply sumFin_congr; intro i1; apply sumFin_congr; intro i2
      have h2 : (sumFin k fun i3 => if i3 = i0 ∧ i0.val < i2.val ∧ i2.val < i1.val then w4 A i0 i1 i2 i3 else 0) =
                (sumFin k fun i3 => if i3 = i0 then (if i0.val < i2.val ∧ i2.val < i1.val then w4 A i0 i1 i2 i3 else 0) else 0) := by
        apply sumFin_congr; intro i3; by_cases h : i3 = i0 <;> simp [h]
      rw [h2, sumFin_ite_eq]
    rw [h1, sumFin_comm]
  have s3_7 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i0.val < i1.val ∧ i2 = i1 ∧ i1.val < i3.val then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i j j l else 0) := by
    apply sumFin_congr; intro i0; apply sumFin_congr; intro i1
    have h1 : (sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i1.val ∧ i2 = i1 ∧ i1.val < i3.val then w4 A i0 i1 i2 i3 else 0) =
        (sumFin k fun i2 => if i2 = i1 then (sumFin k fun i3 =>
          if i0.val < i1.val ∧ i1.val < i3.val then w4 A i0 i1 i2 i3 else 0) else 0) := by
      apply sumFin_congr; intro i2
      by_cases h : i2 = i1
      · simp [h]
      · simp only [h, false_and, and_false, ↓reduceIte]; exact sumFin_eq_zero fun _ => rfl
    rw [h1, sumFin_ite_eq]
  have s3_8 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i0.val < i1.val ∧ i1.val < i2.val ∧ i3 = i1 then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i j l j else 0) := by
    apply sumFin_congr; intro i0; apply sumFin_congr; intro i1; apply sumFin_congr; intro i2
    exact collapse3 i1 (i0.val < i1.val) (i1.val < i2.val) (fun i3 => w4 A i0 i1 i2 i3)
  have s3_9 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i0.val < i2.val ∧ i2.val < i1.val ∧ i3 = i2 then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i l j j else 0) := by
    apply sumFin_congr; intro i0
    have h1 : (sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i2.val ∧ i2.val < i1.val ∧ i3 = i2 then w4 A i0 i1 i2 i3 else 0) =
        (sumFin k fun i1 => sumFin k fun i2 => if i0.val < i2.val ∧ i2.val < i1.val then w4 A i0 i1 i2 i2 else 0) := by
      apply sumFin_congr; intro i1; apply sumFin_congr; intro i2
      exact collapse3 i2 (i0.val < i2.val) (i2.val < i1.val) (fun i3 => w4 A i0 i1 i2 i3)
    rw [h1, sumFin_comm]
  have s3_10 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i0.val < i1.val ∧ i1.val < i2.val ∧ i3 = i2 then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i j l l else 0) := by
    apply sumFin_congr; intro i0; apply sumFin_congr; intro i1; apply sumFin_congr; intro i2
    exact collapse3 i2 (i0.val < i1.val) (i1.val < i2.val) (fun i3 => w4 A i0 i1 i2 i3)
  have s3_11 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i0.val < i2.val ∧ i2.val < i1.val ∧ i3 = i1 then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i l j l else 0) := by
    apply sumFin_congr; intro i0
    have h1 : (sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i2.val ∧ i2.val < i1.val ∧ i3 = i1 then w4 A i0 i1 i2 i3 else 0) =
        (sumFin k fun i1 => sumFin k fun i2 => if i0.val < i2.val ∧ i2.val < i1.val then w4 A i0 i1 i2 i1 else 0) := by
      apply sumFin_congr; intro i1; apply sumFin_congr; intro i2
      exact collapse3 i1 (i0.val < i2.val) (i2.val < i1.val) (fun i3 => w4 A i0 i1 i2 i3)
    rw [h1, sumFin_comm]
  have s3_12 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i0.val < i3.val ∧ i3.val < i1.val ∧ i2 = i1 then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i l l j else 0) := by
    apply sumFin_congr; intro i0
    have h1 : (sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
        if i0.val < i3.val ∧ i3.val < i1.val ∧ i2 = i1 then w4 A i0 i1 i2 i3 else 0) =
        (sumFin k fun i1 => sumFin k fun i3 => if i0.val < i3.val ∧ i3.val < i1.val then w4 A i0 i1 i1 i3 else 0) := by
      apply sumFin_congr; intro i1
      have h2 : (sumFin k fun i2 => sumFin k fun i3 =>
          if i0.val < i3.val ∧ i3.val < i1.val ∧ i2 = i1 then w4 A i0 i1 i2 i3 else 0) =
          (sumFin k fun i2 => if i2 = i1 then (sumFin k fun i3 =>
            if i0.val < i3.val ∧ i3.val < i1.val then w4 A i0 i1 i2 i3 else 0) else 0) := by
        apply sumFin_congr; intro i2
        by_cases h : i2 = i1
        · simp [h]
        · simp only [h, and_false, ↓reduceIte]; exact sumFin_eq_zero fun _ => rfl
      rw [h2, sumFin_ite_eq]
    rw [h1, sumFin_comm]
  -- Permute the 5 non-identity size-4 terms
  have s4_2 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i0.val < i1.val ∧ i1.val < i3.val ∧ i3.val < i2.val then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then w4 A i j m l else 0) := by
    apply sumFin_congr; intro i; apply sumFin_congr; intro j; exact sumFin_comm _
  have s4_3 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i0.val < i2.val ∧ i2.val < i1.val ∧ i1.val < i3.val then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then w4 A i l j m else 0) := by
    apply sumFin_congr; intro i; exact sumFin_comm _
  have s4_4 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i0.val < i2.val ∧ i2.val < i3.val ∧ i3.val < i1.val then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then w4 A i m j l else 0) := by
    apply sumFin_congr; intro i; rw [sumFin_comm]; apply sumFin_congr; intro j; exact sumFin_comm _
  have s4_5 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i0.val < i3.val ∧ i3.val < i1.val ∧ i1.val < i2.val then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then w4 A i l m j else 0) := by
    apply sumFin_congr; intro i
    have h1 : (sumFin k fun u1 => sumFin k fun u2 => sumFin k fun u3 =>
        if i.val < u3.val ∧ u3.val < u1.val ∧ u1.val < u2.val then w4 A i u1 u2 u3 else 0) =
        (sumFin k fun u1 => sumFin k fun u3 => sumFin k fun u2 =>
        if i.val < u3.val ∧ u3.val < u1.val ∧ u1.val < u2.val then w4 A i u1 u2 u3 else 0) := by
      apply sumFin_congr; intro u1; exact sumFin_comm _
    rw [h1, sumFin_comm]
  have s4_6 : (sumFin k fun i0 => sumFin k fun i1 => sumFin k fun i2 => sumFin k fun i3 =>
      if i0.val < i3.val ∧ i3.val < i2.val ∧ i2.val < i1.val then w4 A i0 i1 i2 i3 else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then w4 A i m l j else 0) := by
    apply sumFin_congr; intro i
    have h1 : (sumFin k fun u1 => sumFin k fun u2 => sumFin k fun u3 =>
        if i.val < u3.val ∧ u3.val < u2.val ∧ u2.val < u1.val then w4 A i u1 u2 u3 else 0) =
        (sumFin k fun u1 => sumFin k fun u3 => sumFin k fun u2 =>
        if i.val < u3.val ∧ u3.val < u2.val ∧ u2.val < u1.val then w4 A i u1 u2 u3 else 0) := by
      apply sumFin_congr; intro u1; exact sumFin_comm _
    rw [h1, sumFin_comm]; apply sumFin_congr; intro j; exact sumFin_comm _
  rw [s2_1, s2_2, s2_3,
      s3_1, s3_2, s3_3, s3_4, s3_5, s3_6, s3_7, s3_8, s3_9, s3_10, s3_11, s3_12,
      s4_2, s4_3, s4_4, s4_5, s4_6]
  -- Evaluate the 3 grouped sums
  have hsum2 :
      (sumFin k fun i => sumFin k fun j => if i.val < j.val then w4 A i i j j else 0) +
      (sumFin k fun i => sumFin k fun j => if i.val < j.val then w4 A i j i j else 0) +
      (sumFin k fun i => sumFin k fun j => if i.val < j.val then w4 A i j j i else 0) =
      binom k 2 := by
    rw [← sumFin_lt2 k]
    simp only [← sumFin_add]
    apply sumFin_congr; intro i; apply sumFin_congr; intro j
    by_cases h : i.val < j.val
    · simp only [h, ↓reduceIte]; exact c4Fiber2_eq_one A i j h
    · simp [h]
  have hsum3 :
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i i j l else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i i l j else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i j i l else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i l i j else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i j l i else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i l j i else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i j j l else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i j l j else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i l j j else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i j l l else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i l j l else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => if i.val < j.val ∧ j.val < l.val then w4 A i l l j else 0) =
      9 * binom k 3 := by
    rw [← sumFin_lt3 k, ← sumFin_mul_left]
    simp only [← sumFin_add, ← sumFin_mul_left]
    apply sumFin_congr; intro i; apply sumFin_congr; intro j; apply sumFin_congr; intro l
    by_cases h : i.val < j.val ∧ j.val < l.val
    · simp only [ite_eq_left h, Nat.mul_one]; exact c4Fiber3_eq_nine A i j l h.1 h.2
    · simp [h]
  have hsum4 :
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m => if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then w4 A i j l m else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m => if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then w4 A i j m l else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m => if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then w4 A i l j m else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m => if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then w4 A i m j l else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m => if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then w4 A i l m j else 0) +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m => if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then w4 A i m l j else 0) =
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c4Fiber4 A i j l m else 0) := by
    simp only [← sumFin_add]
    apply sumFin_congr; intro i; apply sumFin_congr; intro j; apply sumFin_congr; intro l; apply sumFin_congr; intro m
    by_cases h : i.val < j.val ∧ j.val < l.val ∧ l.val < m.val
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h]; unfold c4Fiber4; omega
    · simp [h]
  omega

/--
  **Theorem 1 (Exact Finite-Fiber `c4`-Decomposition, over `Int`)**:
  For every `k : Nat` and every labeled `k`-vertex tournament `A`,
  `c4(D(A)) = C(k,2) + 9*C(k,3) + 8*C(k,4) - 8*(k - 3)*c3(A) + 16*c4(A)`.
-/
theorem c4_skewDouble_exact {k : Nat} (A : Tour k) :
    (c4 (skewDouble A) : Int) =
    (binom k 2 : Int) + 9 * (binom k 3 : Int) + 8 * (binom k 4 : Int) -
    8 * ((k : Int) - 3) * (c3 A : Int) + 16 * (c4 A : Int) := by
  have hfib := c4_skewDouble_fiber_sum A
  have hs4 :
      ((sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c4Fiber4 A i j l m else 0) : Int) =
      8 * (binom k 4 : Int) -
      8 * ((sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c3Sub4 A i j l m else 0) : Int) +
      16 * ((sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c4Sub4 A i j l m else 0) : Int) := by
    have hnat_eq :
        (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
          if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c4Fiber4 A i j l m else 0) +
        8 * (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
          if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c3Sub4 A i j l m else 0) =
        8 * binom k 4 +
        16 * (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
          if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c4Sub4 A i j l m else 0) := by
      rw [← sumFin_lt4 k]
      simp only [← sumFin_mul_left, ← sumFin_add]
      apply sumFin_congr; intro i
      apply sumFin_congr; intro j
      apply sumFin_congr; intro l
      apply sumFin_congr; intro m
      by_cases h : i.val < j.val ∧ j.val < l.val ∧ l.val < m.val
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, Nat.mul_one]
        have he := c4Fiber4_exact A i j l m h.1 h.2.1 h.2.2
        omega
      · simp [h]
    omega
  rw [sum_c3Sub4_exact A, sum_c4Sub4_exact A] at hs4
  have hassoc : 8 * (((k : Int) - 3) * (c3 A : Int)) = 8 * ((k : Int) - 3) * (c3 A : Int) := by
    rw [Int.mul_assoc]
  omega

/-- Explicit base value for the transitive tournament `U_k`. -/
theorem c4_skewDouble_transitive (k : Nat) :
    c4 (skewDouble (transitiveTour k)) = binom k 2 + 9 * binom k 3 + 8 * binom k 4 := by
  have h := c4_skewDouble_exact (transitiveTour k)
  rw [c3_transitive k, c4_transitive k] at h
  omega

/--
  **Theorem 4 (Extremal Upper Bound)**:
  For every `k`-vertex tournament `A`, `c4(D(A)) ≤ c4(D(U_k))`.
-/
theorem c4_skewDouble_le_transitive {k : Nat} (A : Tour k) :
    c4 (skewDouble A) ≤ c4 (skewDouble (transitiveTour k)) := by
  rw [c4_skewDouble_fiber_sum A, c4_skewDouble_transitive k]
  have hle :
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c4Fiber4 A i j l m else 0) ≤
      8 * binom k 4 := by
    rw [← sumFin_lt4 k]
    simp only [← sumFin_mul_left]
    apply sumFin_le; intro i
    apply sumFin_le; intro j
    apply sumFin_le; intro l
    apply sumFin_le; intro m
    by_cases h : i.val < j.val ∧ j.val < l.val ∧ l.val < m.val
    · simp only [ite_eq_left h, Nat.mul_one]
      exact c4Fiber4_le_eight A i j l m h.1 h.2.1 h.2.2
    · simp [h]
  omega

/--
  **Theorem 4 (Equality Characterization — Global)**:
  `c4(D(A)) = c4(D(U_k)) ↔ (k - 3) * c3(A) = 2 * c4(A)` (over `Int`).
-/
theorem c4_skewDouble_eq_iff_global {k : Nat} (A : Tour k) :
    c4 (skewDouble A) = c4 (skewDouble (transitiveTour k)) ↔
    ((k : Int) - 3) * (c3 A : Int) = 2 * (c4 A : Int) := by
  have h1 := c4_skewDouble_exact A
  have h2 := c4_skewDouble_transitive k
  have hassoc : 8 * (((k : Int) - 3) * (c3 A : Int)) = 8 * ((k : Int) - 3) * (c3 A : Int) := by
    rw [Int.mul_assoc]
  omega

/--
  **Theorem 4 (Equality Characterization — Local Induced 4-Subtournaments)**:
  `c4(D(A)) = c4(D(U_k))` iff every induced 4-subtournament of `A` is transitive (`c3 = 0`)
  or strong (`c3 = 2`).
-/
theorem c4_skewDouble_eq_iff_local {k : Nat} (A : Tour k) :
    c4 (skewDouble A) = c4 (skewDouble (transitiveTour k)) ↔
    ∀ i j l m : Fin k, i.val < j.val → j.val < l.val → l.val < m.val →
      c3Sub4 A i j l m = 0 ∨ c3Sub4 A i j l m = 2 := by
  rw [c4_skewDouble_fiber_sum A, c4_skewDouble_transitive k]
  have hiff :
      binom k 2 + 9 * binom k 3 +
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c4Fiber4 A i j l m else 0) =
      binom k 2 + 9 * binom k 3 + 8 * binom k 4 ↔
      (sumFin k fun i => sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c4Fiber4 A i j l m else 0) =
      8 * binom k 4 := by omega
  rw [hiff, ← sumFin_lt4 k]
  simp only [← sumFin_mul_left]
  have hle_i : ∀ i : Fin k,
      (sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c4Fiber4 A i j l m else 0) ≤
      (sumFin k fun j => sumFin k fun l => sumFin k fun m =>
        8 * if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then 1 else 0) := by
    intro i; apply sumFin_le; intro j; apply sumFin_le; intro l; apply sumFin_le; intro m
    by_cases h : i.val < j.val ∧ j.val < l.val ∧ l.val < m.val
    · simp only [ite_eq_left h, Nat.mul_one]; exact c4Fiber4_le_eight A i j l m h.1 h.2.1 h.2.2
    · simp [h]
  rw [sumFin_eq_of_le hle_i]
  constructor
  · intro hall i j l m hij hjl hlm
    have hi := hall i
    have hle_j : ∀ j : Fin k,
        (sumFin k fun l => sumFin k fun m =>
          if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c4Fiber4 A i j l m else 0) ≤
        (sumFin k fun l => sumFin k fun m =>
          8 * if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then 1 else 0) := by
      intro j'; apply sumFin_le; intro l'; apply sumFin_le; intro m'
      by_cases h : i.val < j'.val ∧ j'.val < l'.val ∧ l'.val < m'.val
      · simp only [ite_eq_left h, Nat.mul_one]; exact c4Fiber4_le_eight A i j' l' m' h.1 h.2.1 h.2.2
      · simp [h]
    have hj := (sumFin_eq_of_le hle_j).mp hi j
    have hle_l : ∀ l : Fin k,
        (sumFin k fun m =>
          if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c4Fiber4 A i j l m else 0) ≤
        (sumFin k fun m =>
          8 * if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then 1 else 0) := by
      intro l'; apply sumFin_le; intro m'
      by_cases h : i.val < j.val ∧ j.val < l'.val ∧ l'.val < m'.val
      · simp only [ite_eq_left h, Nat.mul_one]; exact c4Fiber4_le_eight A i j l' m' h.1 h.2.1 h.2.2
      · simp [h]
    have hl := (sumFin_eq_of_le hle_l).mp hj l
    have hle_m : ∀ m : Fin k,
        (if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then c4Fiber4 A i j l m else 0) ≤
        (8 * if i.val < j.val ∧ j.val < l.val ∧ l.val < m.val then 1 else 0) := by
      intro m'
      by_cases h : i.val < j.val ∧ j.val < l.val ∧ l.val < m'.val
      · simp only [ite_eq_left h, Nat.mul_one]; exact c4Fiber4_le_eight A i j l m' h.1 h.2.1 h.2.2
      · simp [h]
    have hm := (sumFin_eq_of_le hle_m).mp hl m
    have hcond : i.val < j.val ∧ j.val < l.val ∧ l.val < m.val := ⟨hij, hjl, hlm⟩
    simp only [ite_eq_left hcond, Nat.mul_one] at hm
    exact (c4Fiber4_eq_eight_iff A i j l m hij hjl hlm).mp hm
  · intro hall i
    apply sumFin_congr; intro j; apply sumFin_congr; intro l; apply sumFin_congr; intro m
    by_cases h : i.val < j.val ∧ j.val < l.val ∧ l.val < m.val
    · simp only [ite_eq_left h, Nat.mul_one]
      exact (c4Fiber4_eq_eight_iff A i j l m h.1 h.2.1 h.2.2).mpr (hall i j l m h.1 h.2.1 h.2.2)
    · simp [h]

end SkewDoublingC4
