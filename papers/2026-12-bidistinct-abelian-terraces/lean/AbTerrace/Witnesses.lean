import AbTerrace.CyclicMod12

/-!
# Theorem 3: Sharp Order-18 Group-Structure Separation & Kernel-Checked Witnesses
1. Defines a pure kernel-reducible `Bool` verifier `checkTerrace` and proves its soundness
   (`checkTerrace_sound : checkTerrace G a = true → IsBiDistinctTerrace G a`).
2. Explicitly constructs `z2z3z3Group : AbGroup 18` via mixed-radix encoding
   `x ↦ (x / 9, (x / 3) % 3, x % 3)` for `Z_2 × Z_3 × Z_3`.
3. Certifies by kernel `decide` (no `native_decide`) explicit bi-distinct directed terraces for
   `Z_2`, `Z_10`, `Z_14`, `Z_22`, `Z_26`, and `Z_2 × Z_3 × Z_3`.
4. Combines `cyclic_mod12_obstruction` with `witness_z2z3z3` to prove
   `order18_group_structure_separation`.
-/

namespace AbTerrace

/-- Inner loop checking `f i' ≠ f j` for all `j < m`. -/
def checkRowDistinct {k n : Nat} (f : Fin k → Fin n) (i' : Nat) (hi' : i' < k) : (m : Nat) → m ≤ i' → Bool
  | 0, _ => true
  | j' + 1, hj =>
    if (f ⟨i', hi'⟩).val == (f ⟨j', by omega⟩).val then false
    else checkRowDistinct f i' hi' j' (by omega)

/-- Outer loop checking `f i ≠ f j` for all `j < i < m`. -/
def checkAllDistinct {k n : Nat} (f : Fin k → Fin n) : (m : Nat) → m ≤ k → Bool
  | 0, _ => true
  | i' + 1, hi =>
    if checkRowDistinct f i' (by omega) i' (Nat.le_refl i') then
      checkAllDistinct f i' (by omega)
    else false

/-- Boolean decidability check that `f : Fin k → Fin n` is injective on `[0, k)`. -/
def isInjFin {k n : Nat} (f : Fin k → Fin n) : Bool :=
  checkAllDistinct f k (Nat.le_refl k)

private theorem checkRowDistinct_sound {k n : Nat} (f : Fin k → Fin n) (i' : Nat) (hi' : i' < k) :
    ∀ (m : Nat) (hm : m ≤ i'),
      checkRowDistinct f i' hi' m hm = true →
      ∀ (j : Nat) (hj : j < m), f ⟨i', hi'⟩ ≠ f ⟨j, by omega⟩ := by
  intro m hm htrue
  induction m with
  | zero => intro j hj; omega
  | succ j' ih =>
    unfold checkRowDistinct at htrue
    split at htrue
    · cases htrue
    · rename_i hne
      intro j hj
      by_cases hjj : j = j'
      · subst hjj
        intro heq
        have hval : (f ⟨i', hi'⟩).val = (f ⟨j, by omega⟩).val := congrArg Fin.val heq
        have hbeq : ((f ⟨i', hi'⟩).val == (f ⟨j, by omega⟩).val) = true := beq_iff_eq.mpr hval
        exact hne hbeq
      · exact ih (by omega) htrue j (by omega)

private theorem checkAllDistinct_sound {k n : Nat} (f : Fin k → Fin n) :
    ∀ (m : Nat) (hm : m ≤ k),
      checkAllDistinct f m hm = true →
      ∀ (i j : Nat) (hi : i < m) (hj : j < i), f ⟨i, by omega⟩ ≠ f ⟨j, by omega⟩ := by
  intro m hm htrue
  induction m with
  | zero => intro i j hi; omega
  | succ i' ih =>
    unfold checkAllDistinct at htrue
    split at htrue
    · rename_i hJ
      intro i j hi hj
      by_cases hii : i = i'
      · subst hii
        exact checkRowDistinct_sound f i (by omega) i (Nat.le_refl i) hJ j hj
      · exact ih (by omega) htrue i j (by omega) hj
    · cases htrue

theorem isInjFin_sound {k n : Nat} (f : Fin k → Fin n) (h : isInjFin f = true) :
    ∀ i j : Fin k, f i = f j → i = j := by
  have hlt := checkAllDistinct_sound f k (Nat.le_refl k) h
  intro i j heq
  apply Fin.ext
  by_cases h1 : j.val < i.val
  · exact False.elim (hlt i.val j.val i.isLt h1 heq)
  · by_cases h2 : i.val < j.val
    · exact False.elim (hlt j.val i.val j.isLt h2 heq.symm)
    · omega

/-- Kernel-reducible checker for `IsBiDistinctTerrace G a`. -/
def checkTerrace {n : Nat} (G : AbGroup n) (a : Fin n → Fin n) : Bool :=
  isInjFin a &&
  isInjFin (fun i : Fin (n - 1) => G.sub (a ⟨i.val + 1, by omega⟩) (a ⟨i.val, by omega⟩)) &&
  isInjFin (fun i : Fin (n - 1) => G.add (a ⟨i.val + 1, by omega⟩) (a ⟨i.val, by omega⟩))

theorem checkTerrace_sound {n : Nat} (G : AbGroup n) (a : Fin n → Fin n)
    (h : checkTerrace G a = true) : IsBiDistinctTerrace G a := by
  unfold checkTerrace at h
  have h12 : (isInjFin a &&
      isInjFin (fun i : Fin (n - 1) => G.sub (a ⟨i.val + 1, by omega⟩) (a ⟨i.val, by omega⟩))) = true :=
    (Bool.and_eq_true _ _).mp h |>.1
  have h3 : isInjFin (fun i : Fin (n - 1) => G.add (a ⟨i.val + 1, by omega⟩) (a ⟨i.val, by omega⟩)) = true :=
    (Bool.and_eq_true _ _).mp h |>.2
  have h1 : isInjFin a = true := (Bool.and_eq_true _ _).mp h12 |>.1
  have h2 : isInjFin (fun i : Fin (n - 1) => G.sub (a ⟨i.val + 1, by omega⟩) (a ⟨i.val, by omega⟩)) = true :=
    (Bool.and_eq_true _ _).mp h12 |>.2
  exact ⟨isInjFin_sound _ h1, isInjFin_sound _ h2, isInjFin_sound _ h3⟩

/-- Helper to convert a `List Nat` into `Fin n → Fin n` (total, wrapping mod `n`). -/
def listToFin {n : Nat} (hn : 0 < n) (xs : List Nat) (i : Fin n) : Fin n :=
  ⟨xs.getD i.val 0 % n, Nat.mod_lt _ hn⟩

-- =========================================================================
-- Cyclic group witnesses: Z_2, Z_10, Z_14, Z_22, Z_26
-- =========================================================================

def witnessZ2 : Fin 2 → Fin 2 :=
  listToFin (by omega) [0, 1]

theorem exists_terrace_z2 : IsBiDistinctTerrace (zmodGroup 2 (by omega)) witnessZ2 :=
  checkTerrace_sound _ _ (by decide)

def witnessZ10 : Fin 10 → Fin 10 :=
  listToFin (by omega) [0, 1, 4, 3, 9, 7, 2, 6, 8, 5]

theorem exists_terrace_z10 : IsBiDistinctTerrace (zmodGroup 10 (by omega)) witnessZ10 :=
  checkTerrace_sound _ _ (by decide)

def witnessZ14 : Fin 14 → Fin 14 :=
  listToFin (by omega) [0, 1, 4, 3, 8, 2, 11, 9, 13, 10, 6, 12, 5, 7]

theorem exists_terrace_z14 : IsBiDistinctTerrace (zmodGroup 14 (by omega)) witnessZ14 :=
  checkTerrace_sound _ _ (by decide)

def witnessZ22 : Fin 22 → Fin 22 :=
  listToFin (by omega) [0, 1, 3, 2, 6, 13, 7, 10, 5, 16, 8, 17, 14, 4, 9, 19, 15, 21, 12, 20, 18, 11]

theorem exists_terrace_z22 : IsBiDistinctTerrace (zmodGroup 22 (by omega)) witnessZ22 :=
  checkTerrace_sound _ _ (by decide)

def witnessZ26 : Fin 26 → Fin 26 :=
  listToFin (by omega) [0, 1, 3, 2, 5, 9, 6, 14, 10, 19, 4, 17, 8, 20, 15, 7, 12, 22, 16, 23, 21, 11, 25, 18, 24, 13]

theorem exists_terrace_z26 : IsBiDistinctTerrace (zmodGroup 26 (by omega)) witnessZ26 :=
  checkTerrace_sound _ _ (by decide)

-- =========================================================================
-- Non-cyclic abelian group Z_2 × Z_3 × Z_3 (order 18) via mixed-radix encoding
-- x ↦ (x / 9, (x / 3) % 3, x % 3)
-- =========================================================================

def z2z3z3Add (x y : Fin 18) : Fin 18 :=
  let a := (x.val / 9 + y.val / 9) % 2
  let b := ((x.val / 3) % 3 + (y.val / 3) % 3) % 3
  let c := (x.val % 3 + y.val % 3) % 3
  ⟨9 * a + 3 * b + c, by omega⟩

def z2z3z3Neg (x : Fin 18) : Fin 18 :=
  let a := (2 - x.val / 9) % 2
  let b := (3 - (x.val / 3) % 3) % 3
  let c := (3 - x.val % 3) % 3
  ⟨9 * a + 3 * b + c, by omega⟩

private theorem z2z3z3_coord0 (a b c : Nat) (_ha : a < 2) (hb : b < 3) (hc : c < 3) :
    (9 * a + 3 * b + c) / 9 = a := by omega

private theorem z2z3z3_coord1 (a b c : Nat) (_ha : a < 2) (hb : b < 3) (hc : c < 3) :
    ((9 * a + 3 * b + c) / 3) % 3 = b := by omega

private theorem z2z3z3_coord2 (a b c : Nat) (_ha : a < 2) (_hb : b < 3) (hc : c < 3) :
    (9 * a + 3 * b + c) % 3 = c := by omega

private theorem z2z3z3_add_assoc (x y z : Fin 18) :
    z2z3z3Add (z2z3z3Add x y) z = z2z3z3Add x (z2z3z3Add y z) := by
  apply Fin.ext
  unfold z2z3z3Add; dsimp only
  rw [z2z3z3_coord0 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      z2z3z3_coord1 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      z2z3z3_coord2 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      z2z3z3_coord0 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      z2z3z3_coord1 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      z2z3z3_coord2 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
  simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem z2z3z3_add_comm (x y : Fin 18) :
    z2z3z3Add x y = z2z3z3Add y x := by
  apply Fin.ext; unfold z2z3z3Add; dsimp only
  simp only [Nat.add_comm]

private theorem z2z3z3_add_zero (x : Fin 18) :
    z2z3z3Add x ⟨0, by omega⟩ = x := by
  apply Fin.ext; unfold z2z3z3Add; dsimp only; omega

private theorem z2z3z3_add_left_neg (x : Fin 18) :
    z2z3z3Add (z2z3z3Neg x) x = ⟨0, by omega⟩ := by
  apply Fin.ext
  unfold z2z3z3Add z2z3z3Neg; dsimp only
  rw [z2z3z3_coord0 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      z2z3z3_coord1 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      z2z3z3_coord2 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
  have hx := x.isLt
  omega

/-- The finite abelian group `Z_2 × Z_3 × Z_3` of order 18. -/
def z2z3z3Group : AbGroup 18 where
  zero := ⟨0, by omega⟩
  add := z2z3z3Add
  neg := z2z3z3Neg
  add_assoc := z2z3z3_add_assoc
  add_comm := z2z3z3_add_comm
  add_zero := z2z3z3_add_zero
  add_left_neg := z2z3z3_add_left_neg

def witnessZ2Z3Z3 : Fin 18 → Fin 18 :=
  listToFin (by omega) [0, 1, 3, 2, 6, 11, 5, 15, 10, 8, 14, 13, 16, 7, 17, 4, 12, 9]

theorem exists_terrace_z2z3z3 : IsBiDistinctTerrace z2z3z3Group witnessZ2Z3Z3 :=
  checkTerrace_sound _ _ (by decide)

/-- Non-existence in `Z_18` as an immediate corollary of Theorem 2 (`18 % 12 = 6`). -/
theorem no_terrace_zmod18 : ¬ ∃ a : Fin 18 → Fin 18, IsBiDistinctTerrace (zmodGroup 18 (by omega)) a := by
  rintro ⟨a, ha⟩
  have h := cyclic_mod12_obstruction 18 (by omega) a ha
  omega

/-- **Theorem 3 (Sharp Order-18 Group-Structure Separation)**:
    At order 18, `Z_18` admits no bi-distinct directed terrace, while the non-cyclic
    abelian group `Z_2 × Z_3 × Z_3` of the same order admits an explicit one. -/
theorem order18_group_structure_separation :
    (¬ ∃ a : Fin 18 → Fin 18, IsBiDistinctTerrace (zmodGroup 18 (by omega)) a) ∧
    (∃ a : Fin 18 → Fin 18, IsBiDistinctTerrace z2z3z3Group a) :=
  ⟨no_terrace_zmod18, ⟨witnessZ2Z3Z3, exists_terrace_z2z3z3⟩⟩

end AbTerrace
