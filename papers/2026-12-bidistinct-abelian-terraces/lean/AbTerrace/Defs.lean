/-!
# Core Definitions for Bi-Distinct Directed Terraces in Finite Abelian Groups
Pure `Init`-only Lean 4.37.1 definitions:
- `CMon α`: commutative monoid with `zero`, `add`, associativity, commutativity, and right identity.
- `AbGroup n`: finite abelian group of order `n` on `Fin n`.
- `cSum`: commutative monoid summation over `Fin k` with universal permutation invariance `cSum_perm`.
- `IsBiDistinctTerrace`: bi-distinct directed terrace predicate (distinct vertices, distinct consecutive
  differences `a(i+1) - a(i)`, and distinct consecutive sums `a(i+1) + a(i)`).
-/

namespace AbTerrace

/-- A commutative monoid `(α, zero, add)`. -/
structure CMon (α : Type) where
  zero : α
  add : α → α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a

/-- A finite abelian group of order `n` on carrier `Fin n`. -/
structure AbGroup (n : Nat) where
  zero : Fin n
  add : Fin n → Fin n → Fin n
  neg : Fin n → Fin n
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero

namespace AbGroup

def toCMon {n : Nat} (G : AbGroup n) : CMon (Fin n) :=
  ⟨G.zero, G.add, G.add_assoc, G.add_comm, G.add_zero⟩

def sub {n : Nat} (G : AbGroup n) (x y : Fin n) : Fin n :=
  G.add x (G.neg y)

theorem zero_add {n : Nat} (G : AbGroup n) (a : Fin n) : G.add G.zero a = a := by
  rw [G.add_comm, G.add_zero]

theorem add_right_neg {n : Nat} (G : AbGroup n) (a : Fin n) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

theorem add_left_cancel {n : Nat} (G : AbGroup n) {a b c : Fin n}
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h1
  exact h1

theorem add_right_cancel {n : Nat} (G : AbGroup n) {a b c : Fin n}
    (h : G.add a c = G.add b c) : a = b := by
  rw [G.add_comm a c, G.add_comm b c] at h
  exact G.add_left_cancel h

theorem neg_zero {n : Nat} (G : AbGroup n) : G.neg G.zero = G.zero := by
  apply G.add_right_cancel (c := G.zero)
  rw [G.add_left_neg, G.add_zero]

theorem neg_neg {n : Nat} (G : AbGroup n) (a : Fin n) : G.neg (G.neg a) = a := by
  apply G.add_left_cancel (a := G.neg a)
  rw [G.add_right_neg, G.add_left_neg]

theorem neg_add {n : Nat} (G : AbGroup n) (a b : Fin n) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply G.add_right_cancel (c := G.add a b)
  rw [G.add_left_neg]; symm
  calc G.add (G.add (G.neg a) (G.neg b)) (G.add a b)
      = G.add (G.neg a) (G.add (G.neg b) (G.add b a)) := by rw [G.add_assoc, G.add_comm a b]
    _ = G.add (G.neg a) (G.add (G.add (G.neg b) b) a) := by rw [← G.add_assoc (G.neg b) b a]
    _ = G.add (G.neg a) a := by rw [G.add_left_neg, G.zero_add]
    _ = G.zero := G.add_left_neg a

theorem sub_self {n : Nat} (G : AbGroup n) (a : Fin n) : G.sub a a = G.zero :=
  G.add_right_neg a

theorem sub_eq_zero_iff {n : Nat} (G : AbGroup n) (a b : Fin n) :
    G.sub a b = G.zero ↔ a = b := by
  constructor
  · intro h
    apply G.add_right_cancel (c := G.neg b)
    rw [G.add_right_neg]; exact h
  · intro h; subst h; exact G.sub_self a

theorem sub_add_cancel {n : Nat} (G : AbGroup n) (a b : Fin n) :
    G.add (G.sub a b) b = a := by
  unfold sub
  rw [G.add_assoc, G.add_left_neg, G.add_zero]

theorem sub_shift {n : Nat} (G : AbGroup n) (x y c : Fin n) :
    G.sub (G.sub x c) (G.sub y c) = G.sub x y := by
  unfold sub
  rw [G.neg_add, G.neg_neg]
  calc G.add (G.add x (G.neg c)) (G.add (G.neg y) c)
      = G.add (G.add x (G.neg c)) (G.add c (G.neg y)) := by rw [G.add_comm (G.neg y) c]
    _ = G.add x (G.add (G.neg c) (G.add c (G.neg y))) := by rw [G.add_assoc]
    _ = G.add x (G.add (G.add (G.neg c) c) (G.neg y)) := by rw [← G.add_assoc (G.neg c) c]
    _ = G.add x (G.neg y) := by rw [G.add_left_neg, G.zero_add]

end AbGroup

/-- Natural-number addition as a `CMon Nat`. -/
def natCMon : CMon Nat :=
  ⟨0, Nat.add, Nat.add_assoc, Nat.add_comm, Nat.add_zero⟩

/-- Recursive summation over `{0, ..., k - 1}` in any commutative monoid `M`. -/
def cSum {α : Type} (M : CMon α) : (k : Nat) → (Fin k → α) → α
  | 0, _ => M.zero
  | k + 1, f => M.add (cSum M k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨k, Nat.lt_succ_self k⟩)

theorem cSum_congr {α : Type} (M : CMon α) {k : Nat} {f g : Fin k → α}
    (h : ∀ i, f i = g i) : cSum M k f = cSum M k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold cSum
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem cSum_add {α : Type} (M : CMon α) (k : Nat) (f g : Fin k → α) :
    cSum M k (fun i => M.add (f i) (g i)) = M.add (cSum M k f) (cSum M k g) := by
  induction k with
  | zero =>
    unfold cSum
    exact (M.add_zero M.zero).symm
  | succ k ih =>
    unfold cSum
    rw [ih]
    have h1 := M.add_assoc
    have h2 := M.add_comm
    rw [h1, ← h1 (cSum M k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        h2 (cSum M k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        h1 (f ⟨k, Nat.lt_succ_self k⟩), ← h1]

theorem cSum_const_zero {α : Type} (M : CMon α) (k : Nat) :
    cSum M k (fun _ => M.zero) = M.zero := by
  induction k with
  | zero => rfl
  | succ k ih => unfold cSum; rw [ih, M.add_zero]

/-- Swap two indices `p` and `q` in `Fin k`. -/
def finSwap {k : Nat} (p q : Fin k) (i : Fin k) : Fin k :=
  if i = p then q else if i = q then p else i

theorem finSwap_invol {k : Nat} (p q i : Fin k) : finSwap p q (finSwap p q i) = i := by
  unfold finSwap
  by_cases h1 : i = p
  · subst h1; simp
  · by_cases h2 : i = q
    · subst h2; simp
    · simp [h1, h2]

theorem finSwap_inj {k : Nat} (p q : Fin k) : ∀ i j, finSwap p q i = finSwap p q j → i = j := by
  intro i j h
  have h1 := congrArg (finSwap p q) h
  rw [finSwap_invol, finSwap_invol] at h1
  exact h1

/-- Replacing the value at index `p` with `M.zero` and adding `f p` recovers `cSum`. -/
theorem cSum_extract {α : Type} (M : CMon α) {k : Nat} (p : Fin k) (f : Fin k → α) :
    cSum M k f = M.add (cSum M k (fun i => if i = p then M.zero else f i)) (f p) := by
  induction k with
  | zero => exact Fin.elim0 p
  | succ k ih =>
    unfold cSum
    dsimp only
    by_cases hp : p.val = k
    · have hpEq : p = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hp
      subst hpEq
      simp only [↓reduceIte, M.add_zero]
      have hne : ∀ i : Fin k, (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
        intro i h
        have hv : i.val = k := congrArg Fin.val h
        omega
      have hcongr : cSum M k (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩
          then M.zero else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          cSum M k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply cSum_congr; intro i; simp [hne i]
      rw [hcongr]
    · have hplt : p.val < k := by omega
      let p' : Fin k := ⟨p.val, hplt⟩
      have hne_last : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ p := by
        intro h
        have hv : k = p.val := congrArg Fin.val h
        omega
      simp only [hne_last, ↓reduceIte]
      have ihp := ih p' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have hcongr : cSum M k (fun i => if i = p' then M.zero else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          cSum M k (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = p
            then M.zero else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply cSum_congr; intro i
        by_cases hi : i = p'
        · subst hi
          have hp' : (⟨p'.val, Nat.lt_succ_of_lt p'.isLt⟩ : Fin (k + 1)) = p := Fin.ext rfl
          simp [hp']
        · have hi' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ p := by
            intro h
            have hv : i.val = p.val := congrArg Fin.val h
            exact hi (Fin.ext hv)
          simp [hi, hi']
      rw [← hcongr, ihp]
      have hfp : f ⟨p'.val, Nat.lt_succ_of_lt p'.isLt⟩ = f p := rfl
      rw [hfp, M.add_assoc, M.add_comm (f p), ← M.add_assoc]

/-- Swapping `p` with the last element preserves `cSum`. -/
theorem cSum_swap_last {α : Type} (M : CMon α) {k : Nat} (p : Fin (k + 1)) (f : Fin (k + 1) → α) :
    cSum M (k + 1) (fun i => f (finSwap p ⟨k, Nat.lt_succ_self k⟩ i)) = cSum M (k + 1) f := by
  by_cases hp : p = ⟨k, Nat.lt_succ_self k⟩
  · subst hp
    apply cSum_congr; intro i; unfold finSwap; split <;> simp_all
  · rw [cSum_extract M p f]
    unfold cSum
    dsimp only
    have hlast : finSwap p ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩ = p := by
      unfold finSwap; simp [Ne.symm hp]
    rw [hlast]
    congr 1
    have hplt : p.val < k := by
      have := p.isLt
      have : p.val ≠ k := fun h => hp (Fin.ext h)
      omega
    let p' : Fin k := ⟨p.val, hplt⟩
    rw [cSum_extract M p' (fun i => f (finSwap p ⟨k, Nat.lt_succ_self k⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))]
    have hfp' : finSwap p ⟨k, Nat.lt_succ_self k⟩ ⟨p'.val, Nat.lt_succ_of_lt p'.isLt⟩ = ⟨k, Nat.lt_succ_self k⟩ := by
      unfold finSwap
      have : (⟨p'.val, Nat.lt_succ_of_lt p'.isLt⟩ : Fin (k + 1)) = p := Fin.ext rfl
      simp [this]
    rw [hfp']
    have hne_last : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ p := Ne.symm hp
    simp only [hne_last, ↓reduceIte]
    congr 1
    apply cSum_congr; intro i
    by_cases hi : i = p'
    · subst hi
      have hp' : (⟨p'.val, Nat.lt_succ_of_lt p'.isLt⟩ : Fin (k + 1)) = p := Fin.ext rfl
      simp [hp']
    · have hi' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ p := by
        intro h
        have hv : i.val = p.val := congrArg Fin.val h
        exact hi (Fin.ext hv)
      have hilast : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
        intro h
        have hv : i.val = k := congrArg Fin.val h
        omega
      simp [hi, hi', finSwap, hilast]

private theorem search_hit_or_lt {k : Nat} (σ' : Fin (k + 1) → Fin (k + 1)) (m : Nat) (hm : m ≤ k) :
    (∃ x : Fin (k + 1), σ' x = ⟨k, Nat.lt_succ_self k⟩) ∨
    (∀ i : Fin m, (σ' ⟨i.val, by omega⟩).val < k) := by
  induction m with
  | zero => exact Or.inr (fun i => Fin.elim0 i)
  | succ m ih =>
    by_cases hhit : σ' ⟨m, by omega⟩ = ⟨k, Nat.lt_succ_self k⟩
    · exact Or.inl ⟨⟨m, by omega⟩, hhit⟩
    · rcases ih (by omega) with hex | hall
      · exact Or.inl hex
      · refine Or.inr (fun i => ?_)
        by_cases him : i.val = m
        · have hlt := (σ' ⟨m, by omega⟩).isLt
          have hne : (σ' ⟨m, by omega⟩).val ≠ k := fun h => hhit (Fin.ext h)
          have hcast : (⟨i.val, by omega⟩ : Fin (k + 1)) = ⟨m, by omega⟩ := Fin.ext him
          rw [hcast]; omega
        · exact hall ⟨i.val, by omega⟩

/-- Pigeonhole on `Fin k`: every injective `σ : Fin k → Fin k` is surjective. -/
theorem fin_inj_surj {k : Nat} (σ : Fin k → Fin k) (hinj : ∀ i j, σ i = σ j → i = j) :
    ∀ y : Fin k, ∃ x : Fin k, σ x = y := by
  induction k with
  | zero => intro y; exact Fin.elim0 y
  | succ k ih =>
    intro y
    by_cases hlast : σ ⟨k, Nat.lt_succ_self k⟩ = y
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩
    · let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
      let σ' : Fin (k + 1) → Fin (k + 1) := fun i => finSwap y last (σ i)
      have hσ'_inj : ∀ i j, σ' i = σ' j → i = j := fun i j h => hinj i j (finSwap_inj y last _ _ h)
      have hσ'_last : σ' last ≠ last := by
        intro h
        have h1 := congrArg (finSwap y last) h
        rw [finSwap_invol] at h1
        have h2 : finSwap y last last = y := by
          unfold finSwap; by_cases hy : last = y <;> simp [hy]
        rw [h2] at h1
        exact hlast h1
      rcases search_hit_or_lt σ' k (Nat.le_refl k) with ⟨x, hx⟩ | hall
      · refine ⟨x, ?_⟩
        have h1 := congrArg (finSwap y last) hx
        rw [finSwap_invol] at h1
        have h2 : finSwap y last last = y := by
          unfold finSwap; by_cases hy : last = y <;> simp [hy]
        rw [h2] at h1
        exact h1
      · let ρ : Fin k → Fin k := fun i => ⟨(σ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hall i⟩
        have hρ_inj : ∀ i j, ρ i = ρ j → i = j := by
          intro i j h
          have hv : (σ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val =
                    (σ' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := congrArg (Fin.val (n := k)) h
          have h1 : σ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = σ' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ :=
            Fin.ext hv
          have h2 := hσ'_inj _ _ h1
          have hv2 : i.val = j.val := congrArg (Fin.val (n := k + 1)) h2
          exact Fin.ext hv2
        have hlt_last : (σ' last).val < k := by
          have := (σ' last).isLt
          have : (σ' last).val ≠ k := fun h => hσ'_last (Fin.ext h)
          omega
        obtain ⟨x, hx⟩ := ih ρ hρ_inj ⟨(σ' last).val, hlt_last⟩
        have hv : (σ' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val = (σ' last).val := congrArg (Fin.val (n := k)) hx
        have heq : σ' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = σ' last := Fin.ext hv
        have hbad := hσ'_inj _ _ heq
        have hv2 : x.val = k := congrArg Fin.val hbad
        omega

/-- Universal permutation invariance of `cSum` for any injective `σ : Fin k → Fin k`. -/
theorem cSum_perm {α : Type} (M : CMon α) {k : Nat} (σ : Fin k → Fin k)
    (hinj : ∀ i j, σ i = σ j → i = j) (f : Fin k → α) :
    cSum M k (fun i => f (σ i)) = cSum M k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    obtain ⟨p, hp⟩ := fin_inj_surj σ hinj last
    rw [← cSum_swap_last M p (fun i => f (σ i))]
    let σ' : Fin (k + 1) → Fin (k + 1) := fun i => σ (finSwap p last i)
    have hσ'_last : σ' last = last := by
      show σ (finSwap p last last) = last
      have : finSwap p last last = p := by
        unfold finSwap; by_cases h : last = p <;> simp [h]
      rw [this, hp]
    have hσ'_lt : ∀ i : Fin k, (σ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < k := by
      intro i
      have hlt := (σ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
      have hne : σ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := by
        intro h
        rw [← hσ'_last] at h
        have h1 := finSwap_inj p last _ _ (hinj _ _ h)
        have hv : i.val = k := congrArg Fin.val h1
        omega
      have : (σ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ k := fun h => hne (Fin.ext h)
      omega
    let ρ : Fin k → Fin k := fun i => ⟨(σ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hσ'_lt i⟩
    have hρ_inj : ∀ i j, ρ i = ρ j → i = j := by
      intro i j h
      have hv : (σ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val =
                (σ' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := congrArg (Fin.val (n := k)) h
      have h1 : σ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = σ' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ :=
        Fin.ext hv
      have h2 := finSwap_inj p last _ _ (hinj _ _ h1)
      have hv2 : i.val = j.val := congrArg (Fin.val (n := k + 1)) h2
      exact Fin.ext hv2
    unfold cSum
    dsimp only
    rw [show f (σ (finSwap p last last)) = f last from congrArg f hσ'_last]
    congr 1
    exact ih ρ hρ_inj (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Sum of all elements of `G`. -/
def sumAll {n : Nat} (G : AbGroup n) : Fin n :=
  cSum G.toCMon n (fun i => i)

/-- A permutation `a : Fin n → Fin n` is a bi-distinct directed terrace of `G`
    if both consecutive differences `a(i+1) - a(i)` and consecutive sums `a(i+1) + a(i)`
    are pairwise distinct across `0 ≤ i < n - 1`. -/
def IsBiDistinctTerrace {n : Nat} (G : AbGroup n) (a : Fin n → Fin n) : Prop :=
  (∀ i j : Fin n, a i = a j → i = j) ∧
  (∀ i j : Fin (n - 1),
    G.sub (a ⟨i.val + 1, by omega⟩) (a ⟨i.val, by omega⟩) =
    G.sub (a ⟨j.val + 1, by omega⟩) (a ⟨j.val, by omega⟩) → i = j) ∧
  (∀ i j : Fin (n - 1),
    G.add (a ⟨i.val + 1, by omega⟩) (a ⟨i.val, by omega⟩) =
    G.add (a ⟨j.val + 1, by omega⟩) (a ⟨j.val, by omega⟩) → i = j)

end AbTerrace
