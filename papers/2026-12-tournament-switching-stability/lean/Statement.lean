/-
  Statement.lean — Core definitions, Seidel switching invariance,
  C_3^\pm-defect identities, and Theorem 4 (exact gap-d single-arc-reversal
  formulas and parity law) in pure-Init Lean 4.37.1 (zero Mathlib).
-/

namespace TournamentSwitchingStability

/-- A labeled tournament on `k` vertices (`Fin k`). -/
structure Tournament (k : Nat) where
  adj : Fin k → Fin k → Bool
  irrefl : ∀ u, adj u u = false
  antisymm : ∀ u v, u ≠ v → adj u v = !adj v u

namespace Tournament

variable {k : Nat}

/-- Seidel switching of `T` at vertex subset `X : Fin k → Bool`. -/
def switch (T : Tournament k) (X : Fin k → Bool) : Tournament k where
  adj u v := if u == v then false else if X u == X v then T.adj u v else !T.adj u v
  irrefl u := by simp
  antisymm u v huv := by
    have hvu : v ≠ u := huv.symm
    have h1 : (u == v) = false := beq_false_of_ne huv
    have h2 : (v == u) = false := beq_false_of_ne hvu
    rw [h1, h2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have heq : (X u == X v) = (X v == X u) := by
      cases X u <;> cases X v <;> rfl
    rw [heq]
    cases X v == X u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [T.antisymm u v huv]
    · simp only [↓reduceIte]
      rw [T.antisymm u v huv]

/-- Switching is an involution: `switch (switch T X) X = T`. -/
theorem switch_involutive (T : Tournament k) (X : Fin k → Bool) :
    (T.switch X).switch X = T := by
  cases T with | mk adj irrefl antisymm =>
  simp only [switch, Tournament.mk.injEq]
  funext u v
  by_cases huv : u = v
  · subst huv; simp [irrefl]
  · have h1 : (u == v) = false := beq_false_of_ne huv
    rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases X u == X v <;> simp

/-- Composition of two switchings is switching by XOR. -/
theorem switch_comp (T : Tournament k) (X Y : Fin k → Bool) :
    (T.switch X).switch Y = T.switch (fun u => xor (X u) (Y u)) := by
  cases T with | mk adj irrefl antisymm =>
  simp only [switch, Tournament.mk.injEq]
  funext u v
  by_cases huv : u = v
  · subst huv; simp
  · have h1 : (u == v) = false := beq_false_of_ne huv
    rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases X u <;> cases X v <;> cases Y u <;> cases Y v <;> simp

/-- Switching by the complement subset yields the identical tournament. -/
theorem switch_compl (T : Tournament k) (X : Fin k → Bool) :
    T.switch (fun u => !X u) = T.switch X := by
  cases T with | mk adj irrefl antisymm =>
  simp only [switch, Tournament.mk.injEq]
  funext u v
  by_cases huv : u = v
  · subst huv; simp
  · have h1 : (u == v) = false := beq_false_of_ne huv
    rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases X u <;> cases X v <;> simp

/-- Switching by the empty set is the identity. -/
theorem switch_false (T : Tournament k) :
    T.switch (fun _ => false) = T := by
  cases T with | mk adj irrefl antisymm =>
  simp only [switch, Tournament.mk.injEq]
  funext u v
  by_cases huv : u = v
  · subst huv; simp [irrefl]
  · have h1 : (u == v) = false := beq_false_of_ne huv
    rw [h1]; simp

/-- Seidel switching equivalence between two tournaments on `k` vertices. -/
def SwitchingEquiv (A B : Tournament k) : Prop :=
  ∃ X : Fin k → Bool, A.switch X = B

theorem SwitchingEquiv.refl (A : Tournament k) : SwitchingEquiv A A :=
  ⟨fun _ => false, A.switch_false⟩

theorem SwitchingEquiv.symm {A B : Tournament k} (h : SwitchingEquiv A B) :
    SwitchingEquiv B A := by
  rcases h with ⟨X, rfl⟩
  exact ⟨X, A.switch_involutive X⟩

theorem SwitchingEquiv.trans {A B C : Tournament k}
    (h1 : SwitchingEquiv A B) (h2 : SwitchingEquiv B C) :
    SwitchingEquiv A C := by
  rcases h1 with ⟨X, rfl⟩
  rcases h2 with ⟨Y, rfl⟩
  exact ⟨fun u => xor (X u) (Y u), (A.switch_comp X Y).symm⟩

/-- Transitivity of a tournament. -/
def IsTransitive (T : Tournament k) : Prop :=
  ∀ a b c : Fin k, T.adj a b = true → T.adj b c = true → T.adj a c = true

/-- Directed 3-cycle predicate on a triple `(a, b, c)`. -/
def isC3 (T : Tournament k) (a b c : Fin k) : Bool :=
  (T.adj a b && T.adj b c && T.adj c a) ||
  (T.adj b a && T.adj c b && T.adj a c)

/-- Number of directed 3-cycles on a 4-tuple `(a, b, c, d)`. -/
def c3On4 (T : Tournament k) (a b c d : Fin k) : Nat :=
  (if T.isC3 a b c then 1 else 0) +
  (if T.isC3 a b d then 1 else 0) +
  (if T.isC3 a c d then 1 else 0) +
  (if T.isC3 b c d then 1 else 0)

/-- A 4-subset `{a, b, c, d}` is strong (`S_4`) iff it contains exactly 2 directed 3-cycles. -/
def isStrong4 (T : Tournament k) (a b c d : Fin k) : Bool :=
  T.c3On4 a b c d == 2

/-- A 4-subset `{a, b, c, d}` is isomorphic to `C_3^+` or `C_3^-` iff it contains 1 directed 3-cycle. -/
def isC3pm4 (T : Tournament k) (a b c d : Fin k) : Bool :=
  T.c3On4 a b c d == 1

/-- Sum `f` over all `i : Fin n`. -/
def sumFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Number of directed 3-cycles in `T` (counted over ordered triples `a < b < c`). -/
def c3 (T : Tournament k) : Nat :=
  sumFin (fun a : Fin k =>
    sumFin (fun b : Fin k =>
      sumFin (fun c : Fin k =>
        if a.val < b.val ∧ b.val < c.val then
          if T.isC3 a b c then 1 else 0
        else 0)))

/-- Number of directed 4-cycles in `T` (each strong 4-subset has a unique directed 4-cycle). -/
def c4 (T : Tournament k) : Nat :=
  sumFin (fun a : Fin k =>
    sumFin (fun b : Fin k =>
      sumFin (fun c : Fin k =>
        sumFin (fun d : Fin k =>
          if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then
            if T.isStrong4 a b c d then 1 else 0
          else 0))))

/-- Direct count of `C_3^\pm` 4-subtournaments in `T`. -/
def deltaDirect (T : Tournament k) : Nat :=
  sumFin (fun a : Fin k =>
    sumFin (fun b : Fin k =>
      sumFin (fun c : Fin k =>
        sumFin (fun d : Fin k =>
          if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then
            if T.isC3pm4 a b c d then 1 else 0
          else 0))))

/-- Algebraic `C_3^\pm`-defect `Delta(T) = (k - 3) * c3(T) - 2 * c4(T)`. -/
def delta (T : Tournament k) : Nat :=
  (k - 3) * T.c3 - 2 * T.c4

/-! ### `sumFin` algebraic helpers -/

theorem sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_const {n : Nat} (c : Nat) :
    sumFin (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.succ_mul]

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.mul_add]

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero n).symm
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j), ← sumFin_add]

theorem sumFin_eq_zero_iff {n : Nat} (f : Fin n → Nat) :
    sumFin f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ n ih =>
    simp only [sumFin, Nat.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i.val < n
      · exact h1 ⟨i.val, hi⟩
      · have hi' : i.val = n := by have := i.isLt; omega
        have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi'
        rw [heq]; exact h2
    · intro h
      exact ⟨fun i => h i.castSucc, h ⟨n, Nat.lt_succ_self n⟩⟩

theorem sumFin_ge_of_witness {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    f i ≤ sumFin f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [sumFin]
    by_cases hi : i.val < n
    · have h := ih (fun j => f j.castSucc) ⟨i.val, hi⟩
      exact Nat.le_trans h (Nat.le_add_right _ _)
    · have hi' : i.val = n := by have := i.isLt; omega
      have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi'
      rw [heq]
      exact Nat.le_add_left _ _

theorem sumFin_le_sumFin {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    exact Nat.add_le_add (ih _ _ (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFin_single {n : Nat} (target : Fin n) (v : Nat) :
    sumFin (fun i : Fin n => if i = target then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 target
  | succ n ih =>
    simp only [sumFin]
    by_cases ht : target.val < n
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ target := by
        intro h; rw [← h] at ht; exact Nat.lt_irrefl n ht
      simp only [hne, ↓reduceIte, Nat.add_zero]
      have hcongr : ∀ i : Fin n,
          (if i.castSucc = target then v else 0) =
          (if i = ⟨target.val, ht⟩ then v else 0) := by
        intro i
        by_cases hi : i.val = target.val
        · have h1 : i.castSucc = target := Fin.ext hi
          have h2 : i = ⟨target.val, ht⟩ := Fin.ext hi
          simp [h2]
        · have h1 : i.castSucc ≠ target := by intro h; exact hi (congrArg Fin.val h)
          have h2 : i ≠ ⟨target.val, ht⟩ := by intro h; exact hi (congrArg Fin.val h)
          simp [h1, h2]
      rw [sumFin_congr hcongr, ih]
    · have ht' : target.val = n := by have := target.isLt; omega
      have heq : target = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext ht'
      subst heq
      simp only [↓reduceIte]
      have hz : sumFin (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then v else 0) = 0 := by
        rw [sumFin_eq_zero_iff]
        intro i
        have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro h
          have hv : i.val = n := congrArg Fin.val h
          have := i.isLt
          omega
        simp [hne]
      rw [hz, Nat.zero_add]

/-! ### Local 4-vertex tournament classification & switching invariance -/

/-- Exact 4-vertex tournament classification: `c3On4` is always 0, 1, or 2,
    so `c3On4 = 2 * isStrong4 + isC3pm4` identically on any 4 distinct vertices. -/
theorem c3On4_decomp (T : Tournament k) (a b c d : Fin k)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    T.c3On4 a b c d =
      2 * (if T.isStrong4 a b c d then 1 else 0) +
      (if T.isC3pm4 a b c d then 1 else 0) := by
  have hba := T.antisymm b a hab.symm
  have hca := T.antisymm c a hac.symm
  have hda := T.antisymm d a had.symm
  have hcb := T.antisymm c b hbc.symm
  have hdb := T.antisymm d b hbd.symm
  have hdc := T.antisymm d c hcd.symm
  unfold isStrong4 isC3pm4 c3On4 isC3
  rw [hba, hca, hda, hcb, hdb, hdc]
  cases T.adj a b <;> cases T.adj a c <;> cases T.adj a d <;>
    cases T.adj b c <;> cases T.adj b d <;> cases T.adj c d <;> rfl

/-- Local Seidel switching invariance of `isC3pm4` on any 4 distinct vertices. -/
theorem isC3pm4_switch (T : Tournament k) (X : Fin k → Bool) (a b c d : Fin k)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (T.switch X).isC3pm4 a b c d = T.isC3pm4 a b c d := by
  have hba := T.antisymm b a hab.symm
  have hca := T.antisymm c a hac.symm
  have hda := T.antisymm d a had.symm
  have hcb := T.antisymm c b hbc.symm
  have hdb := T.antisymm d b hbd.symm
  have hdc := T.antisymm d c hcd.symm
  have h_ab : (a == b) = false := beq_false_of_ne hab
  have h_ba : (b == a) = false := beq_false_of_ne hab.symm
  have h_ac : (a == c) = false := beq_false_of_ne hac
  have h_ca : (c == a) = false := beq_false_of_ne hac.symm
  have h_ad : (a == d) = false := beq_false_of_ne had
  have h_da : (d == a) = false := beq_false_of_ne had.symm
  have h_bc : (b == c) = false := beq_false_of_ne hbc
  have h_cb : (c == b) = false := beq_false_of_ne hbc.symm
  have h_bd : (b == d) = false := beq_false_of_ne hbd
  have h_db : (d == b) = false := beq_false_of_ne hbd.symm
  have h_cd : (c == d) = false := beq_false_of_ne hcd
  have h_dc : (d == c) = false := beq_false_of_ne hcd.symm
  unfold isC3pm4 c3On4 isC3 switch
  simp only [h_ab, h_ba, h_ac, h_ca, h_ad, h_da, h_bc, h_cb, h_bd, h_db, h_cd, h_dc,
    Bool.false_eq_true, ↓reduceIte]
  rw [hba, hca, hda, hcb, hdb, hdc]
  cases X a <;> cases X b <;> cases X c <;> cases X d <;>
    cases T.adj a b <;> cases T.adj a c <;> cases T.adj a d <;>
    cases T.adj b c <;> cases T.adj b d <;> cases T.adj c d <;> rfl

/-- Global Seidel switching invariance of `deltaDirect`. -/
theorem deltaDirect_switch (T : Tournament k) (X : Fin k → Bool) :
    (T.switch X).deltaDirect = T.deltaDirect := by
  unfold deltaDirect
  refine sumFin_congr fun a => sumFin_congr fun b => sumFin_congr fun c => sumFin_congr fun d => ?_
  by_cases h : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val
  · simp only [h.1, h.2.1, h.2.2, and_self, ↓reduceIte]
    have hab : a ≠ b := fun e => by subst e; omega
    have hac : a ≠ c := fun e => by subst e; omega
    have had : a ≠ d := fun e => by subst e; omega
    have hbc : b ≠ c := fun e => by subst e; omega
    have hbd : b ≠ d := fun e => by subst e; omega
    have hcd : c ≠ d := fun e => by subst e; omega
    rw [isC3pm4_switch T X a b c d hab hac had hbc hbd hcd]
  · simp [h]

/-- Count of vertices `x : Fin k` outside an ordered triple `a < b < c`. -/
private theorem sumFin_count_ne3 (a b c : Fin k) (hab : a.val < b.val) (hbc : b.val < c.val) :
    sumFin (fun x : Fin k => if x.val < a.val then 1 else 0) +
    sumFin (fun x : Fin k => if a.val < x.val ∧ x.val < b.val then 1 else 0) +
    sumFin (fun x : Fin k => if b.val < x.val ∧ x.val < c.val then 1 else 0) +
    sumFin (fun x : Fin k => if c.val < x.val then 1 else 0) = k - 3 := by
  have hcomb :
      sumFin (fun x : Fin k => if x.val < a.val then 1 else 0) +
      sumFin (fun x : Fin k => if a.val < x.val ∧ x.val < b.val then 1 else 0) +
      sumFin (fun x : Fin k => if b.val < x.val ∧ x.val < c.val then 1 else 0) +
      sumFin (fun x : Fin k => if c.val < x.val then 1 else 0) +
      sumFin (fun x : Fin k => if x = a then 1 else 0) +
      sumFin (fun x : Fin k => if x = b then 1 else 0) +
      sumFin (fun x : Fin k => if x = c then 1 else 0) =
      sumFin (fun _ : Fin k => 1) := by
    repeat rw [← sumFin_add]
    refine sumFin_congr fun x => ?_
    by_cases h1 : x = a
    · subst h1
      have hne1 : x ≠ b := fun e => by subst e; exact Nat.lt_irrefl _ hab
      have hne2 : x ≠ c := fun e => by subst e; omega
      have h1' : ¬(x.val < x.val) := Nat.lt_irrefl _
      have h2' : ¬(x.val < x.val ∧ x.val < b.val) := by omega
      have h3' : ¬(b.val < x.val ∧ x.val < c.val) := by omega
      have h4' : ¬(c.val < x.val) := by omega
      simp [hne1, hne2, h1', h3', h4']
    · by_cases h2 : x = b
      · subst h2
        have hne2 : x ≠ c := fun e => by subst e; exact Nat.lt_irrefl _ hbc
        have h1' : ¬(x.val < a.val) := by omega
        have h2' : ¬(a.val < x.val ∧ x.val < x.val) := by omega
        have h3' : ¬(x.val < x.val ∧ x.val < c.val) := by omega
        have h4' : ¬(c.val < x.val) := by omega
        simp [h1, hne2, h1', h4']
      · by_cases h3 : x = c
        · subst h3
          have h1' : ¬(x.val < a.val) := by omega
          have h2' : ¬(a.val < x.val ∧ x.val < b.val) := by omega
          have h3' : ¬(b.val < x.val ∧ x.val < x.val) := by omega
          have h4' : ¬(x.val < x.val) := Nat.lt_irrefl _
          simp [h1, h2, h1', h2', h4']
        · have hx1 : x.val ≠ a.val := fun e => h1 (Fin.ext e)
          have hx2 : x.val ≠ b.val := fun e => h2 (Fin.ext e)
          have hx3 : x.val ≠ c.val := fun e => h3 (Fin.ext e)
          simp only [h1, h2, h3, ↓reduceIte, Nat.add_zero]
          by_cases lt1 : x.val < a.val
          · have h2' : ¬(a.val < x.val ∧ x.val < b.val) := by omega
            have h3' : ¬(b.val < x.val ∧ x.val < c.val) := by omega
            have h4' : ¬(c.val < x.val) := by omega
            simp [lt1, h2', h3', h4']
          · by_cases lt2 : x.val < b.val
            · have h2' : a.val < x.val ∧ x.val < b.val := by omega
              have h3' : ¬(b.val < x.val ∧ x.val < c.val) := by omega
              have h4' : ¬(c.val < x.val) := by omega
              simp [lt1, h2'.1, h2'.2, h3', h4']
            · by_cases lt3 : x.val < c.val
              · have h2' : ¬(a.val < x.val ∧ x.val < b.val) := by omega
                have h3' : b.val < x.val ∧ x.val < c.val := by omega
                have h4' : ¬(c.val < x.val) := by omega
                simp [lt1, h2', h3'.1, h3'.2, h4']
              · have h2' : ¬(a.val < x.val ∧ x.val < b.val) := by omega
                have h3' : ¬(b.val < x.val ∧ x.val < c.val) := by omega
                have h4' : c.val < x.val := by omega
                simp [lt1, h2', h3', h4']
  rw [sumFin_single a 1, sumFin_single b 1, sumFin_single c 1, sumFin_const 1, Nat.mul_one] at hcomb
  omega

/-- Double-counting identity: `(k - 3) * c3(T) = 2 * c4(T) + deltaDirect(T)` for all `k` and `T`. -/
theorem delta_identity_add (T : Tournament k) :
    (k - 3) * T.c3 = 2 * T.c4 + T.deltaDirect := by
  have hsum4 :
      sumFin (fun a : Fin k =>
        sumFin (fun b : Fin k =>
          sumFin (fun c : Fin k =>
            sumFin (fun d : Fin k =>
              if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then
                T.c3On4 a b c d
              else 0)))) =
      2 * T.c4 + T.deltaDirect := by
    unfold c4 deltaDirect
    rw [← sumFin_mul_left 2]
    have hpull : ∀ f : Fin k → Fin k → Fin k → Fin k → Nat,
        sumFin (fun a => 2 * sumFin (fun b => sumFin (fun c => sumFin (fun d => f a b c d)))) =
        sumFin (fun a => sumFin (fun b => sumFin (fun c => sumFin (fun d => 2 * f a b c d)))) := by
      intro f
      refine sumFin_congr fun a => ?_
      rw [← sumFin_mul_left 2]; refine sumFin_congr fun b => ?_
      rw [← sumFin_mul_left 2]; refine sumFin_congr fun c => ?_
      rw [← sumFin_mul_left 2]
    rw [hpull]
    have hadd4 : ∀ f g : Fin k → Fin k → Fin k → Fin k → Nat,
        sumFin (fun a => sumFin (fun b => sumFin (fun c => sumFin (fun d => f a b c d)))) +
        sumFin (fun a => sumFin (fun b => sumFin (fun c => sumFin (fun d => g a b c d)))) =
        sumFin (fun a => sumFin (fun b => sumFin (fun c => sumFin (fun d => f a b c d + g a b c d)))) := by
      intro f g
      rw [← sumFin_add]; refine sumFin_congr fun a => ?_
      rw [← sumFin_add]; refine sumFin_congr fun b => ?_
      rw [← sumFin_add]; refine sumFin_congr fun c => ?_
      rw [← sumFin_add]
    rw [hadd4]
    refine sumFin_congr fun a => sumFin_congr fun b => sumFin_congr fun c => sumFin_congr fun d => ?_
    by_cases h : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val
    · simp only [h.1, h.2.1, h.2.2, and_self, ↓reduceIte]
      have hab : a ≠ b := fun e => by subst e; omega
      have hac : a ≠ c := fun e => by subst e; omega
      have had : a ≠ d := fun e => by subst e; omega
      have hbc : b ≠ c := fun e => by subst e; omega
      have hbd : b ≠ d := fun e => by subst e; omega
      have hcd : c ≠ d := fun e => by subst e; omega
      exact c3On4_decomp T a b c d hab hac had hbc hbd hcd
    · simp [h]
  rw [← hsum4]
  have hsplit :
      sumFin (fun a : Fin k => sumFin (fun b : Fin k => sumFin (fun c : Fin k => sumFin (fun d : Fin k =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then T.c3On4 a b c d else 0)))) =
      sumFin (fun a : Fin k => sumFin (fun b : Fin k => sumFin (fun c : Fin k => sumFin (fun d : Fin k =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (if T.isC3 a b c then 1 else 0) else 0)))) +
      sumFin (fun a : Fin k => sumFin (fun b : Fin k => sumFin (fun c : Fin k => sumFin (fun d : Fin k =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (if T.isC3 a b d then 1 else 0) else 0)))) +
      sumFin (fun a : Fin k => sumFin (fun b : Fin k => sumFin (fun c : Fin k => sumFin (fun d : Fin k =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (if T.isC3 a c d then 1 else 0) else 0)))) +
      sumFin (fun a : Fin k => sumFin (fun b : Fin k => sumFin (fun c : Fin k => sumFin (fun d : Fin k =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (if T.isC3 b c d then 1 else 0) else 0)))) := by
    have hadd4 : ∀ f g : Fin k → Fin k → Fin k → Fin k → Nat,
        sumFin (fun a => sumFin (fun b => sumFin (fun c => sumFin (fun d => f a b c d)))) +
        sumFin (fun a => sumFin (fun b => sumFin (fun c => sumFin (fun d => g a b c d)))) =
        sumFin (fun a => sumFin (fun b => sumFin (fun c => sumFin (fun d => f a b c d + g a b c d)))) := by
      intro f g
      rw [← sumFin_add]; refine sumFin_congr fun a => ?_
      rw [← sumFin_add]; refine sumFin_congr fun b => ?_
      rw [← sumFin_add]; refine sumFin_congr fun c => ?_
      rw [← sumFin_add]
    repeat rw [hadd4]
    refine sumFin_congr fun a => sumFin_congr fun b => sumFin_congr fun c => sumFin_congr fun d => ?_
    by_cases h : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val
    · simp only [h.1, h.2.1, h.2.2, and_self, ↓reduceIte]; rfl
    · simp [h]
  rw [hsplit]
  have s1 :
      sumFin (fun a : Fin k => sumFin (fun b : Fin k => sumFin (fun c : Fin k => sumFin (fun d : Fin k =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (if T.isC3 a b c then 1 else 0) else 0)))) =
      sumFin (fun x : Fin k => sumFin (fun y : Fin k => sumFin (fun z : Fin k =>
        if x.val < y.val ∧ y.val < z.val then
          (if T.isC3 x y z then 1 else 0) * sumFin (fun w : Fin k => if z.val < w.val then 1 else 0)
        else 0))) := by
    refine sumFin_congr fun x => sumFin_congr fun y => sumFin_congr fun z => ?_
    by_cases hxy : x.val < y.val ∧ y.val < z.val
    · simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
      by_cases hc : T.isC3 x y z = true
      · simp only [hc, ↓reduceIte, Nat.one_mul]
        refine sumFin_congr fun w => ?_
        by_cases hzw : z.val < w.val <;> simp [hzw]
      · have hcf : T.isC3 x y z = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
        exact (sumFin_eq_zero_iff _).mpr fun w => by simp
    · simp only [hxy, ↓reduceIte]
      exact (sumFin_eq_zero_iff _).mpr fun w => by
        have hn : ¬(x.val < y.val ∧ y.val < z.val ∧ z.val < w.val) := by omega
        simp [hn]
  have s2 :
      sumFin (fun a : Fin k => sumFin (fun b : Fin k => sumFin (fun c : Fin k => sumFin (fun d : Fin k =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (if T.isC3 a b d then 1 else 0) else 0)))) =
      sumFin (fun x : Fin k => sumFin (fun y : Fin k => sumFin (fun z : Fin k =>
        if x.val < y.val ∧ y.val < z.val then
          (if T.isC3 x y z then 1 else 0) * sumFin (fun w : Fin k => if y.val < w.val ∧ w.val < z.val then 1 else 0)
        else 0))) := by
    refine sumFin_congr fun x => sumFin_congr fun y => ?_
    rw [sumFin_comm (fun w z => if x.val < y.val ∧ y.val < w.val ∧ w.val < z.val then (if T.isC3 x y z then 1 else 0) else 0)]
    refine sumFin_congr fun z => ?_
    by_cases hxy : x.val < y.val ∧ y.val < z.val
    · simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
      by_cases hc : T.isC3 x y z = true
      · simp only [hc, ↓reduceIte, Nat.one_mul]
        refine sumFin_congr fun w => ?_
        by_cases hmw : y.val < w.val ∧ w.val < z.val <;> simp [hmw]
      · have hcf : T.isC3 x y z = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
        exact (sumFin_eq_zero_iff _).mpr fun w => by simp
    · simp only [hxy, ↓reduceIte]
      exact (sumFin_eq_zero_iff _).mpr fun w => by
        have hn : ¬(x.val < y.val ∧ y.val < w.val ∧ w.val < z.val) := by omega
        simp [hn]
  have s3 :
      sumFin (fun a : Fin k => sumFin (fun b : Fin k => sumFin (fun c : Fin k => sumFin (fun d : Fin k =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (if T.isC3 a c d then 1 else 0) else 0)))) =
      sumFin (fun x : Fin k => sumFin (fun y : Fin k => sumFin (fun z : Fin k =>
        if x.val < y.val ∧ y.val < z.val then
          (if T.isC3 x y z then 1 else 0) * sumFin (fun w : Fin k => if x.val < w.val ∧ w.val < y.val then 1 else 0)
        else 0))) := by
    refine sumFin_congr fun x => ?_
    rw [sumFin_comm (fun w y => sumFin (fun z => if x.val < w.val ∧ w.val < y.val ∧ y.val < z.val then (if T.isC3 x y z then 1 else 0) else 0))]
    refine sumFin_congr fun y => ?_
    rw [sumFin_comm (fun w z => if x.val < w.val ∧ w.val < y.val ∧ y.val < z.val then (if T.isC3 x y z then 1 else 0) else 0)]
    refine sumFin_congr fun z => ?_
    by_cases hxy : x.val < y.val ∧ y.val < z.val
    · simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
      by_cases hc : T.isC3 x y z = true
      · simp only [hc, ↓reduceIte, Nat.one_mul]
        refine sumFin_congr fun w => ?_
        by_cases hmw : x.val < w.val ∧ w.val < y.val <;> simp [hmw]
      · have hcf : T.isC3 x y z = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
        exact (sumFin_eq_zero_iff _).mpr fun w => by simp
    · simp only [hxy, ↓reduceIte]
      exact (sumFin_eq_zero_iff _).mpr fun w => by
        have hn : ¬(x.val < w.val ∧ w.val < y.val ∧ y.val < z.val) := by omega
        simp [hn]
  have s4 :
      sumFin (fun a : Fin k => sumFin (fun b : Fin k => sumFin (fun c : Fin k => sumFin (fun d : Fin k =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (if T.isC3 b c d then 1 else 0) else 0)))) =
      sumFin (fun x : Fin k => sumFin (fun y : Fin k => sumFin (fun z : Fin k =>
        if x.val < y.val ∧ y.val < z.val then
          (if T.isC3 x y z then 1 else 0) * sumFin (fun w : Fin k => if w.val < x.val then 1 else 0)
        else 0))) := by
    rw [sumFin_comm (fun w x => sumFin (fun y => sumFin (fun z => if w.val < x.val ∧ x.val < y.val ∧ y.val < z.val then (if T.isC3 x y z then 1 else 0) else 0)))]
    refine sumFin_congr fun x => ?_
    rw [sumFin_comm (fun w y => sumFin (fun z => if w.val < x.val ∧ x.val < y.val ∧ y.val < z.val then (if T.isC3 x y z then 1 else 0) else 0))]
    refine sumFin_congr fun y => ?_
    rw [sumFin_comm (fun w z => if w.val < x.val ∧ x.val < y.val ∧ y.val < z.val then (if T.isC3 x y z then 1 else 0) else 0)]
    refine sumFin_congr fun z => ?_
    by_cases hxy : x.val < y.val ∧ y.val < z.val
    · simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
      by_cases hc : T.isC3 x y z = true
      · simp only [hc, ↓reduceIte, Nat.one_mul]
        refine sumFin_congr fun w => ?_
        by_cases hmw : w.val < x.val <;> simp [hmw]
      · have hcf : T.isC3 x y z = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
        exact (sumFin_eq_zero_iff _).mpr fun w => by simp
    · simp only [hxy, ↓reduceIte]
      exact (sumFin_eq_zero_iff _).mpr fun w => by
        simp
  rw [s1, s2, s3, s4]
  have hadd3 : ∀ f g : Fin k → Fin k → Fin k → Nat,
      sumFin (fun x => sumFin (fun y => sumFin (fun z => f x y z))) +
      sumFin (fun x => sumFin (fun y => sumFin (fun z => g x y z))) =
      sumFin (fun x => sumFin (fun y => sumFin (fun z => f x y z + g x y z))) := by
    intro f g
    rw [← sumFin_add]; refine sumFin_congr fun x => ?_
    rw [← sumFin_add]; refine sumFin_congr fun y => ?_
    rw [← sumFin_add]
  repeat rw [hadd3]
  unfold c3
  rw [← sumFin_mul_left (k - 3)]
  refine sumFin_congr fun x => ?_
  rw [← sumFin_mul_left (k - 3)]
  refine sumFin_congr fun y => ?_
  rw [← sumFin_mul_left (k - 3)]
  refine sumFin_congr fun z => ?_
  by_cases hxy : x.val < y.val ∧ y.val < z.val
  · simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
    have hcnt := sumFin_count_ne3 x y z hxy.1 hxy.2
    have hfactor :
        (if T.isC3 x y z then 1 else 0) * sumFin (fun w : Fin k => if z.val < w.val then 1 else 0) +
        (if T.isC3 x y z then 1 else 0) * sumFin (fun w : Fin k => if y.val < w.val ∧ w.val < z.val then 1 else 0) +
        (if T.isC3 x y z then 1 else 0) * sumFin (fun w : Fin k => if x.val < w.val ∧ w.val < y.val then 1 else 0) +
        (if T.isC3 x y z then 1 else 0) * sumFin (fun w : Fin k => if w.val < x.val then 1 else 0) =
        (if T.isC3 x y z then 1 else 0) * (k - 3) := by
      have h1 : ∀ a b c d e : Nat, a * b + a * c + a * d + a * e = a * (e + d + c + b) := by
        intro a b c d e; rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
      rw [h1, hcnt]
    rw [hfactor, Nat.mul_comm]
  · simp only [hxy, ↓reduceIte, Nat.mul_zero, Nat.add_zero]

/-- Exact equivalence `T.delta = T.deltaDirect`. -/
theorem delta_eq_deltaDirect (T : Tournament k) :
    T.delta = T.deltaDirect := by
  unfold delta
  have h := delta_identity_add T
  omega

/-- Global Seidel switching invariance of `Delta(T)`. -/
theorem delta_switch (T : Tournament k) (X : Fin k → Bool) :
    (T.switch X).delta = T.delta := by
  rw [delta_eq_deltaDirect, delta_eq_deltaDirect]
  exact deltaDirect_switch T X

/-- Universal parity law (Theorem 4, Part 2): `Delta(T) ≡ (k - 3) * c3(T) (mod 2)`. -/
theorem delta_parity (T : Tournament k) :
    T.delta % 2 = ((k - 3) * T.c3) % 2 := by
  have h := delta_identity_add T
  rw [delta_eq_deltaDirect]
  omega

/-! ### Transitivity equivalence (`c3 = 0 ↔ IsTransitive`) -/

theorem isC3_symm_perm (T : Tournament k) (a b c : Fin k) :
    T.isC3 a b c = T.isC3 b c a ∧ T.isC3 a b c = T.isC3 a c b := by
  unfold isC3
  constructor
  · cases T.adj a b <;> cases T.adj b c <;> cases T.adj c a <;>
      cases T.adj b a <;> cases T.adj c b <;> cases T.adj a c <;> rfl
  · cases T.adj a b <;> cases T.adj b c <;> cases T.adj c a <;>
      cases T.adj b a <;> cases T.adj c b <;> cases T.adj a c <;> rfl

theorem isC3_eq_false_of_isTransitive (T : Tournament k) (ht : T.IsTransitive) (a b c : Fin k) :
    T.isC3 a b c = false := by
  unfold isC3
  by_cases h1 : T.adj a b = true ∧ T.adj b c = true
  · have hac := ht a b c h1.1 h1.2
    have hca : T.adj c a = false := by
      by_cases heq : c = a
      · subst heq; exact T.irrefl c
      · rw [T.antisymm c a heq, hac]; rfl
    have hba : T.adj b a = false := by
      by_cases heq : b = a
      · subst heq; exact T.irrefl b
      · rw [T.antisymm b a heq, h1.1]; rfl
    simp [h1.1, h1.2, hca, hba]
  · by_cases h2 : T.adj b a = true ∧ T.adj c b = true
    · have hca := ht c b a h2.2 h2.1
      have hac : T.adj a c = false := by
        by_cases heq : a = c
        · subst heq; exact T.irrefl a
        · rw [T.antisymm a c heq, hca]; rfl
      have hab : T.adj a b = false := by
        by_cases heq : a = b
        · subst heq; exact T.irrefl a
        · rw [T.antisymm a b heq, h2.1]; rfl
      simp [h2.1, h2.2, hac, hab]
    · cases hab : T.adj a b <;> cases hbc : T.adj b c <;>
        cases hba : T.adj b a <;> cases hcb : T.adj c b <;> simp_all

theorem c3_eq_zero_iff_isTransitive (T : Tournament k) :
    T.c3 = 0 ↔ T.IsTransitive := by
  constructor
  · intro hc a b c hab hbc
    have hne_ab : a ≠ b := fun e => by subst e; rw [T.irrefl] at hab; exact Bool.noConfusion hab
    have hne_bc : b ≠ c := fun e => by subst e; rw [T.irrefl] at hbc; exact Bool.noConfusion hbc
    have hne_ac : a ≠ c := by
      intro e; subst e
      rw [T.antisymm b a hne_ab.symm, hab] at hbc
      exact Bool.noConfusion hbc
    have hc3_all : ∀ x y z : Fin k, x.val < y.val → y.val < z.val → T.isC3 x y z = false := by
      intro x y z hxy hyz
      have h0 := (sumFin_eq_zero_iff _).mp hc x
      have h1 := (sumFin_eq_zero_iff _).mp h0 y
      have h2 := (sumFin_eq_zero_iff _).mp h1 z
      simp only [hxy, hyz, and_self, ↓reduceIte] at h2
      cases hc3 : T.isC3 x y z
      · rfl
      · simp [hc3] at h2
    have hc3_abc : T.isC3 a b c = false := by
      have hperm := isC3_symm_perm T
      have h1 : a.val ≠ b.val := fun e => hne_ab (Fin.ext e)
      have h2 : b.val ≠ c.val := fun e => hne_bc (Fin.ext e)
      have h3 : a.val ≠ c.val := fun e => hne_ac (Fin.ext e)
      by_cases lt_ab : a.val < b.val
      · by_cases lt_bc : b.val < c.val
        · exact hc3_all a b c lt_ab lt_bc
        · by_cases lt_ac : a.val < c.val
          · rw [(hperm a b c).2]; exact hc3_all a c b lt_ac (by omega)
          · rw [(hperm a b c).1, (hperm b c a).1]; exact hc3_all c a b (by omega) lt_ab
      · by_cases lt_ac : a.val < c.val
        · rw [(hperm a b c).1, (hperm b c a).2]; exact hc3_all b a c (by omega) lt_ac
        · by_cases lt_bc : b.val < c.val
          · rw [(hperm a b c).1]; exact hc3_all b c a lt_bc (by omega)
          · rw [(hperm a b c).2, (hperm a c b).1, (hperm c b a).2]
            have hcab : T.isC3 c a b = T.isC3 c b a := (hperm c a b).2
            rw [hcab]
            exact hc3_all c b a (by omega) (by omega)
    cases hac : T.adj a c
    · have hca : T.adj c a = true := by
        rw [T.antisymm c a hne_ac.symm, hac]; rfl
      unfold isC3 at hc3_abc
      simp [hab, hbc, hca] at hc3_abc
    · rfl
  · intro ht
    unfold c3
    rw [sumFin_eq_zero_iff]; intro a
    rw [sumFin_eq_zero_iff]; intro b
    rw [sumFin_eq_zero_iff]; intro c
    by_cases h : a.val < b.val ∧ b.val < c.val
    · simp [h, isC3_eq_false_of_isTransitive T ht a b c]
    · simp [h]

/-! ### Canonical transitive tournament `U_k` and single-arc-reversed `U_k^{(i,j)}` (Theorem 4) -/

/-- Canonical transitive tournament `U_k` where `u → v` iff `u < v`. -/
def transitiveTournament (k : Nat) : Tournament k where
  adj u v := decide (u.val < v.val)
  irrefl u := by simp
  antisymm u v huv := by
    have hne : u.val ≠ v.val := fun e => huv (Fin.ext e)
    by_cases h : u.val < v.val
    · have h2 : ¬(v.val < u.val) := by omega
      simp [h, h2]
    · have h2 : v.val < u.val := by omega
      simp [h, h2]

theorem transitiveTournament_isTransitive (k : Nat) :
    (transitiveTournament k).IsTransitive := by
  intro a b c hab hbc
  simp only [transitiveTournament, decide_eq_true_eq] at hab hbc ⊢
  omega

/-- Single-arc-reversed transitive tournament `U_k^{(i,j)}` (`i < j`). -/
def singleArcRev (k : Nat) (i j : Fin k) (_hij : i.val < j.val) : Tournament k where
  adj u v :=
    if u == i && v == j then false
    else if u == j && v == i then true
    else decide (u.val < v.val)
  irrefl u := by
    have hne : i ≠ j := fun e => by subst e; omega
    by_cases hu1 : u = i
    · have h1 : (u == i) = true := by rw [hu1]; simp
      have h2 : (u == j) = false := by rw [hu1]; exact beq_false_of_ne hne
      simp [h1, h2]
    · by_cases hu2 : u = j
      · have h1 : (u == j) = true := by rw [hu2]; simp
        have h2 : (u == i) = false := by rw [hu2]; exact beq_false_of_ne hne.symm
        simp [h1, h2]
      · simp [beq_false_of_ne hu1, beq_false_of_ne hu2]
  antisymm u v huv := by
    have hne_uv : u.val ≠ v.val := fun e => huv (Fin.ext e)
    by_cases h1 : u = i ∧ v = j
    · rcases h1 with ⟨rfl, rfl⟩
      have hne : u ≠ v := huv
      simp [beq_false_of_ne hne, beq_false_of_ne hne.symm]
    · by_cases h2 : u = j ∧ v = i
      · rcases h2 with ⟨rfl, rfl⟩
        have hne : u ≠ v := huv
        simp [beq_false_of_ne hne, beq_false_of_ne hne.symm]
      · have hc1 : (u == i && v == j) = false := by
          cases hui : u == i
          · rfl
          · cases hvj : v == j
            · rfl
            · exfalso; exact h1 ⟨eq_of_beq hui, eq_of_beq hvj⟩
        have hc2 : (u == j && v == i) = false := by
          cases huj : u == j
          · rfl
          · cases hvi : v == i
            · rfl
            · exfalso; exact h2 ⟨eq_of_beq huj, eq_of_beq hvi⟩
        have hc3 : (v == i && u == j) = false := by
          cases hvi : v == i
          · rfl
          · cases huj : u == j
            · rfl
            · exfalso; exact h2 ⟨eq_of_beq huj, eq_of_beq hvi⟩
        have hc4 : (v == j && u == i) = false := by
          cases hvj : v == j
          · rfl
          · cases hui : u == i
            · rfl
            · exfalso; exact h1 ⟨eq_of_beq hui, eq_of_beq hvj⟩
        simp only [hc1, hc2, hc3, hc4, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : u.val < v.val
        · have h2' : ¬(v.val < u.val) := by omega
          simp [hlt, h2']
        · have h2' : v.val < u.val := by omega
          simp [hlt, h2']

/-- Characterization of directed 3-cycles in `U_k^{(i,j)}`: for `a < b < c`,
    `isC3 a b c = true ↔ a = i ∧ c = j` (so `i < b < j`). -/
theorem singleArcRev_isC3_iff (k : Nat) (i j : Fin k) (hij : i.val < j.val)
    (a b c : Fin k) (hab : a.val < b.val) (hbc : b.val < c.val) :
    (singleArcRev k i j hij).isC3 a b c = decide (a = i ∧ c = j) := by
  have hac : a.val < c.val := Nat.lt_trans hab hbc
  have h_adj_lt : ∀ u v : Fin k, u.val < v.val →
      (singleArcRev k i j hij).adj u v = !(decide (u = i ∧ v = j)) := by
    intro u v huv
    unfold singleArcRev
    by_cases h : u = i ∧ v = j
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h1 : (u == i && v == j) = false := by
        cases hui : u == i
        · rfl
        · cases hvj : v == j
          · rfl
          · exfalso; exact h ⟨eq_of_beq hui, eq_of_beq hvj⟩
      have h2 : (u == j && v == i) = false := by
        cases huj : u == j
        · rfl
        · cases hvi : v == i
          · rfl
          · have hu := eq_of_beq huj; have hv := eq_of_beq hvi; subst hu; subst hv; omega
      simp [h1, h2, huv, h]
  have h_adj_gt : ∀ u v : Fin k, v.val < u.val →
      (singleArcRev k i j hij).adj u v = decide (v = i ∧ u = j) := by
    intro u v hvu
    have hne : u ≠ v := fun e => by subst e; omega
    rw [(singleArcRev k i j hij).antisymm u v hne, h_adj_lt v u hvu]
    simp
  unfold isC3
  rw [h_adj_lt a b hab, h_adj_lt b c hbc, h_adj_gt c a hac,
      h_adj_gt b a hab, h_adj_gt c b hbc, h_adj_lt a c hac]
  by_cases ha : a = i
  · by_cases hc : c = j
    · have hbj : b ≠ j := fun e => by rw [e, ← hc] at hbc; exact Nat.lt_irrefl _ hbc
      have hbi : b ≠ i := fun e => by rw [e, ← ha] at hab; exact Nat.lt_irrefl _ hab
      simp [ha, hc, hbj, hbi]
    · have hbi : b ≠ i := fun e => by rw [e, ← ha] at hab; exact Nat.lt_irrefl _ hab
      by_cases hbj : b = j <;> simp [ha, hc, hbi, hbj]
  · by_cases hbi : b = i
    · by_cases hcj : c = j <;> simp [ha, hbi, hcj]
    · simp [ha, hbi]

private theorem sumFin_gt_count (b a : Nat) (hab : a < b) :
    sumFin (fun x : Fin b => if a < x.val then 1 else 0) = b - a - 1 := by
  induction b with
  | zero => omega
  | succ b ih =>
    simp only [sumFin]
    by_cases h : a < b
    · simp only [h, ↓reduceIte]
      have hc : ∀ x : Fin b, (if a < x.castSucc.val then 1 else 0) = (if a < x.val then 1 else 0) :=
        fun _ => rfl
      rw [sumFin_congr hc, ih h]; omega
    · have heq : a = b := by omega
      subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero]
      have hz : sumFin (fun x : Fin a => if a < x.castSucc.val then 1 else 0) = 0 := by
        rw [sumFin_eq_zero_iff]
        intro x; simp
      rw [hz]; omega

private theorem sumFin_interval_count (k a b : Nat) (hab : a < b) (hbk : b < k) :
    sumFin (fun x : Fin k => if a < x.val ∧ x.val < b then 1 else 0) = b - a - 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [sumFin]
    by_cases hlt : b < k
    · have h0 : ¬(a < k ∧ k < b) := by omega
      simp only [h0, ↓reduceIte, Nat.add_zero]
      exact ih hlt
    · have hbk' : b = k := by omega
      subst hbk'
      have h0 : ¬(a < b ∧ b < b) := by omega
      simp only [h0, ↓reduceIte, Nat.add_zero]
      have hc : ∀ x : Fin b, (if a < x.castSucc.val ∧ x.castSucc.val < b then 1 else 0) =
          (if a < x.val then 1 else 0) := by
        intro x; simp [x.isLt]
      rw [sumFin_congr hc]
      exact sumFin_gt_count b a hab

private theorem sumFin_gt_linear (b a : Nat) (hab : a < b) :
    2 * sumFin (fun y : Fin b => if a < y.val then y.val - a - 1 else 0) =
    (b - a - 1) * (b - a - 2) := by
  induction b with
  | zero => omega
  | succ b ih =>
    simp only [sumFin, Nat.mul_add]
    by_cases h : a < b
    · simp only [h, ↓reduceIte]
      have hc : ∀ y : Fin b,
          (if a < y.castSucc.val then y.castSucc.val - a - 1 else 0) =
          (if a < y.val then y.val - a - 1 else 0) := fun _ => rfl
      rw [sumFin_congr hc, ih h]
      have hstep : (b + 1 - a - 1) * (b + 1 - a - 2) =
          (b - a - 1) * (b - a - 2) + 2 * (b - a - 1) := by
        have h1' : b + 1 - a - 1 = (b - a - 1) + 1 := by omega
        have h2' : b + 1 - a - 2 = b - a - 1 := by omega
        have h3' : b - a - 2 = (b - a - 1) - 1 := by omega
        rw [h1', h2', h3']
        clear h1' h2' h3' ih h hab
        generalize b - a - 1 = m
        cases m with
        | zero => simp
        | succ m =>
          have hsub : m + 1 - 1 = m := by omega
          rw [hsub, Nat.add_mul, Nat.one_mul, Nat.mul_succ]; omega
      omega
    · have heq : a = b := by omega
      subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
      have hz : sumFin (fun y : Fin a => if a < y.castSucc.val then y.castSucc.val - a - 1 else 0) = 0 := by
        rw [sumFin_eq_zero_iff]
        intro y; simp
      rw [hz]; simp

private theorem sumFin_interval_linear (k a b : Nat) (hab : a < b) (hbk : b < k) :
    2 * sumFin (fun y : Fin k => if a < y.val ∧ y.val < b then y.val - a - 1 else 0) =
    (b - a - 1) * (b - a - 2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [sumFin]
    by_cases hlt : b < k
    · have h0 : ¬(a < k ∧ k < b) := by omega
      simp only [h0, ↓reduceIte, Nat.add_zero]
      exact ih hlt
    · have hbk' : b = k := by omega
      subst hbk'
      have h0 : ¬(a < b ∧ b < b) := by omega
      simp only [h0, ↓reduceIte, Nat.add_zero]
      have hc : ∀ y : Fin b,
          (if a < y.castSucc.val ∧ y.castSucc.val < b then y.castSucc.val - a - 1 else 0) =
          (if a < y.val then y.val - a - 1 else 0) := by
        intro y; simp [y.isLt]
      rw [sumFin_congr hc]
      exact sumFin_gt_linear b a hab

private theorem sumFin_pair_interval_count (k a b : Nat) (hab : a < b) (hbk : b < k) :
    2 * sumFin (fun x : Fin k =>
      sumFin (fun y : Fin k =>
        if a < x.val ∧ x.val < y.val ∧ y.val < b then 1 else 0)) =
    (b - a - 1) * (b - a - 2) := by
  rw [sumFin_comm]
  have hinner : ∀ y : Fin k,
      sumFin (fun x : Fin k => if a < x.val ∧ x.val < y.val ∧ y.val < b then 1 else 0) =
      if a < y.val ∧ y.val < b then y.val - a - 1 else 0 := by
    intro y
    by_cases hy : a < y.val ∧ y.val < b
    · have hc : ∀ x : Fin k,
          (if a < x.val ∧ x.val < y.val ∧ y.val < b then 1 else 0) =
          (if a < x.val ∧ x.val < y.val then 1 else 0) := by
        intro x; simp [hy.2]
      rw [sumFin_congr hc]
      simp only [hy.1, hy.2, and_self, ↓reduceIte]
      exact sumFin_interval_count k a y.val hy.1 y.isLt
    · simp only [hy, ↓reduceIte]
      rw [sumFin_eq_zero_iff]; intro x
      have hn : ¬(a < x.val ∧ x.val < y.val ∧ y.val < b) := by omega
      simp [hn]
  rw [sumFin_congr hinner]
  exact sumFin_interval_linear k a b hab hbk

/-- Theorem 4 (Part 1a): `c3(U_k^{(i,j)}) = j - i - 1`. -/
theorem singleArcRev_c3 (k : Nat) (i j : Fin k) (hij : i.val < j.val) :
    (singleArcRev k i j hij).c3 = j.val - i.val - 1 := by
  unfold c3
  have hcongr : ∀ a b c : Fin k,
      (if a.val < b.val ∧ b.val < c.val then
        if (singleArcRev k i j hij).isC3 a b c then 1 else 0
       else 0) =
      (if a = i then
        if c = j then
          if i.val < b.val ∧ b.val < j.val then 1 else 0
        else 0
       else 0) := by
    intro a b c
    by_cases hord : a.val < b.val ∧ b.val < c.val
    · simp only [hord.1, hord.2, and_self, ↓reduceIte]
      rw [singleArcRev_isC3_iff k i j hij a b c hord.1 hord.2]
      by_cases ha : a = i
      · subst ha
        by_cases hc : c = j
        · subst hc; simp [hord]
        · simp [hc]
      · simp [ha]
    · simp only [hord, ↓reduceIte]
      by_cases ha : a = i
      · subst ha
        by_cases hc : c = j
        · subst hc; simp [hord]
        · simp [hc]
      · simp [ha]
  have hstep1 :
      sumFin (fun a : Fin k => sumFin (fun b : Fin k => sumFin (fun c : Fin k =>
        if a.val < b.val ∧ b.val < c.val then
          if (singleArcRev k i j hij).isC3 a b c then 1 else 0
        else 0))) =
      sumFin (fun a : Fin k => if a = i then
        sumFin (fun b : Fin k => if i.val < b.val ∧ b.val < j.val then 1 else 0)
        else 0) := by
    refine sumFin_congr fun a => ?_
    by_cases ha : a = i
    · subst ha
      simp only [↓reduceIte]
      refine sumFin_congr fun b => ?_
      have hc : ∀ c : Fin k,
          (if a.val < b.val ∧ b.val < c.val then
            if (singleArcRev k a j hij).isC3 a b c then 1 else 0
           else 0) =
          (if c = j then (if a.val < b.val ∧ b.val < j.val then 1 else 0) else 0) := by
        intro c; rw [hcongr a b c]; simp
      rw [sumFin_congr hc, sumFin_single j]
    · simp only [ha, ↓reduceIte]
      exact (sumFin_eq_zero_iff _).mpr fun b =>
        (sumFin_eq_zero_iff _).mpr fun c => by rw [hcongr a b c]; simp [ha]
  rw [hstep1, sumFin_single i]
  exact sumFin_interval_count k i.val j.val hij j.isLt

/-- Theorem 4 (Part 1b): `2 * c4(U_k^{(i,j)}) = (d - 1) * (d - 2)` where `d = j - i`. -/
theorem singleArcRev_c4 (k : Nat) (i j : Fin k) (hij : i.val < j.val) :
    2 * (singleArcRev k i j hij).c4 = (j.val - i.val - 1) * (j.val - i.val - 2) := by
  have hc4_eq : (singleArcRev k i j hij).c4 =
      sumFin (fun b : Fin k => sumFin (fun c : Fin k =>
        if i.val < b.val ∧ b.val < c.val ∧ c.val < j.val then 1 else 0)) := by
    unfold c4
    have hcongr : ∀ a b c d : Fin k,
        (if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then
          if (singleArcRev k i j hij).isStrong4 a b c d then 1 else 0
         else 0) =
        (if a = i then
          if d = j then
            if i.val < b.val ∧ b.val < c.val ∧ c.val < j.val then 1 else 0
          else 0
         else 0) := by
      intro a b c d
      by_cases hord : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val
      · simp only [hord.1, hord.2.1, hord.2.2, and_self, ↓reduceIte]
        have hab := hord.1
        have hbc := hord.2.1
        have hcd := hord.2.2
        have hac : a.val < c.val := Nat.lt_trans hab hbc
        have hbd : b.val < d.val := Nat.lt_trans hbc hcd
        unfold isStrong4 c3On4
        rw [singleArcRev_isC3_iff k i j hij a b c hab hbc,
            singleArcRev_isC3_iff k i j hij a b d hab hbd,
            singleArcRev_isC3_iff k i j hij a c d hac hcd,
            singleArcRev_isC3_iff k i j hij b c d hbc hcd]
        by_cases ha : a = i
        · subst ha
          by_cases hd : d = j
          · subst hd
            have hne_c : c ≠ d := fun e => by subst e; omega
            have hne_b : b ≠ a := fun e => by subst e; omega
            simp [hne_c, hne_b, hab, hcd]
          · have hne_b : b ≠ a := fun e => by subst e; omega
            by_cases hc : c = j
            · subst hc; simp [hd, hne_b]
            · simp [hd, hc, hne_b]
        · by_cases hb : b = i
          · subst hb
            by_cases hd : d = j
            · subst hd; simp [ha]
            · simp [ha, hd]
          · simp [ha, hb]
      · simp only [hord, ↓reduceIte]
        by_cases ha : a = i
        · subst ha
          by_cases hd : d = j
          · subst hd; simp [hord]
          · simp [hd]
        · simp [ha]
    have hstep :
        sumFin (fun a : Fin k => sumFin (fun b : Fin k => sumFin (fun c : Fin k => sumFin (fun d : Fin k =>
          if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then
            if (singleArcRev k i j hij).isStrong4 a b c d then 1 else 0
          else 0)))) =
        sumFin (fun a : Fin k => if a = i then
          sumFin (fun b : Fin k => sumFin (fun c : Fin k =>
            if i.val < b.val ∧ b.val < c.val ∧ c.val < j.val then 1 else 0))
          else 0) := by
      refine sumFin_congr fun a => ?_
      by_cases ha : a = i
      · subst ha
        simp only [↓reduceIte]
        refine sumFin_congr fun b => sumFin_congr fun c => ?_
        have hd : ∀ d : Fin k,
            (if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then
              if (singleArcRev k a j hij).isStrong4 a b c d then 1 else 0
             else 0) =
            (if d = j then (if a.val < b.val ∧ b.val < c.val ∧ c.val < j.val then 1 else 0) else 0) := by
          intro d; rw [hcongr a b c d]; simp
        rw [sumFin_congr hd, sumFin_single j]
      · simp only [ha, ↓reduceIte]
        exact (sumFin_eq_zero_iff _).mpr fun b =>
          (sumFin_eq_zero_iff _).mpr fun c =>
            (sumFin_eq_zero_iff _).mpr fun d => by rw [hcongr a b c d]; simp [ha]
    rw [hstep, sumFin_single i]
  rw [hc4_eq]
  exact sumFin_pair_interval_count k i.val j.val hij j.isLt

/-- Theorem 4 (Part 1c): `Delta(U_k^{(i,j)}) = (d - 1) * (k - 1 - d)` where `d = j - i`. -/
theorem singleArcRev_delta (k : Nat) (i j : Fin k) (hij : i.val < j.val) :
    (singleArcRev k i j hij).delta = (j.val - i.val - 1) * (k - 1 - (j.val - i.val)) := by
  unfold delta
  rw [singleArcRev_c3 k i j hij, singleArcRev_c4 k i j hij]
  have h1 : j.val - i.val ≤ k - 1 := by
    have := j.isLt; omega
  generalize hd_eq : j.val - i.val = d at h1 ⊢
  by_cases hd : d = 1
  · simp [hd]
  · by_cases hk : k ≤ 3
    · have : k - 3 = 0 := by omega
      have : k - 1 - d = 0 := by omega
      simp [*]
    · have hsub : (k - 3) * (d - 1) - (d - 1) * (d - 2) = (d - 1) * ((k - 3) - (d - 2)) := by
        rw [Nat.mul_comm (k - 3) (d - 1), ← Nat.mul_sub_left_distrib]
      rw [hsub]
      congr 1
      omega

/-- Theorem 4 (Part 1d): `Delta(U_k^{(i,j)}) = 0 ↔ j - i ∈ {1, k - 1}`. -/
theorem singleArcRev_delta_eq_zero_iff (k : Nat) (hk : 4 ≤ k) (i j : Fin k) (hij : i.val < j.val) :
    (singleArcRev k i j hij).delta = 0 ↔ j.val - i.val = 1 ∨ j.val - i.val = k - 1 := by
  rw [singleArcRev_delta k i j hij, Nat.mul_eq_zero]
  have hj := j.isLt
  omega

/-- Theorem 4 (Part 1e): `Delta(U_k^{(i,j)}) = k - 3 ↔ j - i ∈ {2, k - 2}`. -/
theorem singleArcRev_delta_eq_gap_iff (k : Nat) (hk : 4 ≤ k) (i j : Fin k) (hij : i.val < j.val) :
    (singleArcRev k i j hij).delta = k - 3 ↔ j.val - i.val = 2 ∨ j.val - i.val = k - 2 := by
  rw [singleArcRev_delta k i j hij]
  have hd_lo : 1 ≤ j.val - i.val := by omega
  have hd_hi : j.val - i.val ≤ k - 1 := by have := j.isLt; omega
  generalize hd_eq : j.val - i.val = d at hd_lo hd_hi ⊢
  constructor
  · intro h
    by_cases h1 : d = 1
    · rw [h1] at h; simp at h; omega
    · by_cases h2 : d = 2
      · exact Or.inl h2
      · by_cases h3 : d = k - 1
        · rw [h3] at h; simp at h; omega
        · by_cases h4 : d = k - 2
          · exact Or.inr h4
          · have hexp : (d - 1) * (k - 1 - d) = (d - 2) * (k - 2 - d) + (k - 3) := by
              have ha : d - 1 = (d - 2) + 1 := by omega
              have hb : k - 1 - d = (k - 2 - d) + 1 := by omega
              rw [ha, hb, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
              omega
            have hpos : 1 ≤ (d - 2) * (k - 2 - d) := by
              have h1' : 1 ≤ d - 2 := by omega
              have h2' : 1 ≤ k - 2 - d := by omega
              exact Nat.mul_le_mul h1' h2'
            omega
  · rintro (h | h) <;> rw [h]
    · have : 2 - 1 = 1 := rfl
      rw [this, Nat.one_mul]; omega
    · have : k - 1 - (k - 2) = 1 := by omega
      rw [this, Nat.mul_one]; omega

end Tournament
end TournamentSwitchingStability
