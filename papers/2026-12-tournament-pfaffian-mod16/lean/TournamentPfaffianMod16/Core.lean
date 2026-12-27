namespace TournamentPfaffianMod16

/-- Square integer matrix of order `n`. -/
abbrev Mat (n : Nat) := Fin n → Fin n → Int

/-- Identity matrix of order `n`. -/
def idMat (n : Nat) : Mat n := fun i j => if i = j then 1 else 0

/-- Finite sum `∑_{i < n} f i` over `Int`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Finite sum `∑_{i < n} f i` over `Nat`. -/
def finSumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSumNat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Matrix multiplication over `Int`. -/
def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => finSum n (fun k => A i k * B k j)

/-- Alternating sign `(-1)^m`. -/
def signPow (m : Nat) : Int := if m % 2 = 0 then 1 else -1

/-- Predicate that `S` is the skew-symmetric Seidel matrix of a tournament on `n` vertices. -/
def IsTournament (n : Nat) (S : Mat n) : Prop :=
  (∀ i, S i i = 0) ∧
  (∀ i j, S i j = - S j i) ∧
  (∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1)

/-- Transitive tournament Seidel matrix `U_n` (`+1` above diagonal, `-1` below). -/
def transMat (n : Nat) : Mat n :=
  fun i j => if i.val < j.val then 1 else if j.val < i.val then -1 else 0

/-- Flip the single arc `(u, v)` in `S` (and its symmetric entry `(v, u)`). -/
def flipMat {n : Nat} (S : Mat n) (u v : Fin n) : Mat n :=
  fun i j => if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then - S i j else S i j

/-- Order-preserving injection skipping index `p : Fin (n + 1)`. -/
def skipIdx {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

/-- Delete row/col `0` and row/col `j.succ` from an `(n+2) × (n+2)` matrix. -/
def subMat {n : Nat} (S : Mat (n + 2)) (j : Fin (n + 1)) : Mat n :=
  fun r c => S (skipIdx j r).succ (skipIdx j c).succ

/-- Delete rows/cols `u` and `v` (`u < v`) from an `(n+2) × (n+2)` matrix. -/
def delTwo {n : Nat} (S : Mat (n + 2)) (u v : Fin (n + 2)) : Mat n :=
  let lift (i : Fin n) : Fin (n + 2) :=
    if i.val < u.val then ⟨i.val, by omega⟩
    else if i.val + 1 < v.val then ⟨i.val + 1, by omega⟩
    else ⟨i.val + 2, by omega⟩
  fun r c => S (lift r) (lift c)

/-- Recursive row-0 Laplace expansion of the Pfaffian for even order `2*k`. -/
def pf : (k : Nat) → Mat (2 * k) → Int
  | 0, _ => 1
  | k + 1, S =>
    finSum (2 * k + 1) (fun j =>
      signPow j.val * S ⟨0, by omega⟩ j.succ * pf k (subMat S j))

/-- Out-degree of vertex `i` in tournament `S`. -/
def outDeg (n : Nat) (S : Mat n) (i : Fin n) : Nat :=
  finSumNat n (fun j => if S i j = 1 then 1 else 0)

/-- Near-regular tournament on `2*k` vertices: every out-degree is `k - 1` or `k`. -/
def IsNearRegular (k : Nat) (S : Mat (2 * k)) : Prop :=
  ∀ i : Fin (2 * k), outDeg (2 * k) S i = k - 1 ∨ outDeg (2 * k) S i = k

/-- Number of inversions `i < j` with `S i j = -1`. -/
def invCount (n : Nat) (S : Mat n) : Nat :=
  finSumNat n (fun i =>
    finSumNat n (fun j => if i.val < j.val ∧ S i j = -1 then 1 else 0))

/-- Number of directed 3-cycles `{i < j < l}` in `S`. -/
def c3Count (n : Nat) (S : Mat n) : Nat :=
  finSumNat n (fun i =>
    finSumNat n (fun j =>
      finSumNat n (fun l =>
        if i.val < j.val ∧ j.val < l.val ∧
           ((S i j = 1 ∧ S j l = 1 ∧ S i l = -1) ∨
            (S i j = -1 ∧ S j l = -1 ∧ S i l = 1))
        then 1 else 0)))

/-! ### Basic sum lemmas -/

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_zero {n : Nat} : finSum n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih]; omega

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Int.mul_add]

theorem finSum_single {n : Nat} (p : Fin n) (v : Int) :
    finSum n (fun i => if i = p then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    simp only [finSum]
    by_cases hp : p.val = n
    · have hp_eq : p = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hp
      subst hp_eq
      have h0 : finSum n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then v else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero
        · intro i
          have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hne]
      simp [h0]
    · have hlt : p.val < n := by omega
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ p := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hcongr : finSum n (fun i : Fin n => if i.castSucc = p then v else 0) =
          finSum n (fun i : Fin n => if i = ⟨p.val, hlt⟩ then v else 0) := by
        apply finSum_congr
        intro i
        by_cases hi : i.val = p.val
        · have h1 : i.castSucc = p := Fin.ext hi
          have h2 : i = ⟨p.val, hlt⟩ := Fin.ext hi
          simp [h2]
        · have h1 : i.castSucc ≠ p := fun h => hi (congrArg Fin.val h)
          have h2 : i ≠ ⟨p.val, hlt⟩ := fun h => hi (congrArg Fin.val h)
          simp [h1, h2]
      rw [hcongr, ih ⟨p.val, hlt⟩]
      simp [hne]

theorem finSum_signPow_odd (k : Nat) :
    finSum (2 * k + 1) (fun j => signPow j.val) = 1 := by
  induction k with
  | zero => simp [finSum, signPow]
  | succ k ih =>
    have step1 : finSum (2 * k + 1 + 1 + 1) (fun j => signPow j.val) =
        finSum (2 * k + 1 + 1) (fun j => signPow j.castSucc.val) + signPow (2 * k + 2) := rfl
    have step2 : finSum (2 * k + 1 + 1) (fun j => signPow j.castSucc.val) =
        finSum (2 * k + 1) (fun j => signPow j.castSucc.castSucc.val) + signPow (2 * k + 1) := rfl
    change finSum (2 * k + 1 + 1 + 1) (fun j => signPow j.val) = 1
    rw [step1, step2]
    have h1 : signPow (2 * k + 1) = -1 := by simp [signPow]
    have h2 : signPow (2 * k + 2) = 1 := by
      simp only [signPow]
      have : (2 * k + 2) % 2 = 0 := by omega
      simp [this]
    have hprev : finSum (2 * k + 1) (fun j : Fin (2 * k + 1) => signPow j.castSucc.castSucc.val) = 1 := by
      simpa using ih
    rw [hprev, h1, h2]
    omega

theorem finSumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSumNat n f = finSumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumNat]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSumNat_add {n : Nat} (f g : Fin n → Nat) :
    finSumNat n (fun i => f i + g i) = finSumNat n f + finSumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumNat, ih]; omega

theorem finSumNat_zero {n : Nat} : finSumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSumNat, ih]

theorem finSumNat_const {n : Nat} (c : Nat) : finSumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [finSumNat]
  | succ n ih =>
    simp only [finSumNat, ih]
    rw [Nat.succ_mul]

theorem finSumNat_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    finSumNat m (fun i => finSumNat n (fun j => f i j)) =
    finSumNat n (fun j => finSumNat m (fun i => f i j)) := by
  induction m with
  | zero => simp [finSumNat, finSumNat_zero]
  | succ m ih =>
    simp only [finSumNat, ih, finSumNat_add]

theorem signPow_add (a b : Nat) : signPow (a + b) = signPow a * signPow b := by
  simp only [signPow]
  split <;> split <;> split <;> omega

theorem signPow_mul_self (a : Nat) : signPow a * signPow a = 1 := by
  simp only [signPow]
  split <;> decide

theorem signPow_succ (a : Nat) : signPow (a + 1) = - signPow a := by
  simp only [signPow]
  split <;> split <;> omega

theorem transMat_isTournament (n : Nat) : IsTournament n (transMat n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; simp [transMat]
  · intro i j
    simp only [transMat]
    by_cases h1 : i.val < j.val
    · have h2 : ¬ j.val < i.val := by omega
      simp [h1, h2]
    · by_cases h2 : j.val < i.val
      · simp [h1, h2]
      · simp [h1, h2]
  · intro i j hne
    have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
    simp only [transMat]
    by_cases h1 : i.val < j.val
    · left; simp [h1]
    · right
      have h2 : j.val < i.val := by omega
      simp only [h1, h2, ↓reduceIte]

theorem flipMat_isTournament {n : Nat} {S : Mat n} (hS : IsTournament n S)
    {u v : Fin n} (huv : u ≠ v) : IsTournament n (flipMat S u v) := by
  rcases hS with ⟨hdiag, hskew, hpm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [flipMat]
    split
    · next h =>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl huv
      · exact absurd rfl huv
    · exact hdiag i
  · intro i j
    simp only [flipMat]
    by_cases h : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
    · have h' : (j = u ∧ i = v) ∨ (j = v ∧ i = u) := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      simp only [h, h', ↓reduceIte]
      rw [hskew i j]
    · have h' : ¬ ((j = u ∧ i = v) ∨ (j = v ∧ i = u)) := by
        intro hc; apply h
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      simp only [h, h', ↓reduceIte]
      exact hskew i j
  · intro i j hne
    simp only [flipMat]
    split
    · rcases hpm i j hne with h1 | h1
      · right; rw [h1]
      · left; rw [h1]; rfl
    · exact hpm i j hne

end TournamentPfaffianMod16
