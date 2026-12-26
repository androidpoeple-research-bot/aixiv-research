/-!
# Specification of Orthogonal Binary Circulants

Defines the support-set characterization of orthogonal binary circulant matrices
$C C^\top = I_n$ over $\mathbb{F}_2$ (equivalently $f(x) f(x^{-1}) = 1$ in
$\mathbb{F}_2[x]/(x^n - 1)$) using pure Lean 4 `Init` primitives.
-/

namespace Weight5OrthCirculants

/-- Cyclic difference `(a - b) mod n` for residues `a, b < n`. -/
def cdiff (n a b : Nat) : Nat := (a + n - b) % n

/-- Number of ordered pairs `(a, b) ∈ S × S` with cyclic difference `d`. -/
def diffCount (n : Nat) (S : List Nat) (d : Nat) : Nat :=
  S.foldl (fun acc a => acc + (S.filter (fun b => cdiff n a b == d)).length) 0

/-- Direct binary dot-product (over `Nat`) between row `0` and row `k` of the
    circulant matrix with support `S`: counts `a ∈ S` such that `(a + k) % n ∈ S`. -/
def rowDot (n : Nat) (S : List Nat) (k : Nat) : Nat :=
  (S.filter (fun a => S.contains ((a + k) % n))).length

/-- Support-set orthogonality over `𝔽₂[x]/(x^n - 1)`:
    `S` consists of pairwise distinct residues `< n`, has odd cardinality, and
    every nonzero cyclic difference `1 ≤ d < n` occurs with even multiplicity. -/
structure OrthSupport (n : Nat) (S : List Nat) : Prop where
  nodup : S.Nodup
  bound : ∀ a ∈ S, a < n
  odd_len : S.length % 2 = 1
  even_diff : ∀ d, 1 ≤ d → d < n → diffCount n S d % 2 = 0

/-- Weight-5 orthogonal binary circulant of order `n`, given by 5 support residues. -/
def Orth5 (n : Nat) (x : Fin 5 → Nat) : Prop :=
  OrthSupport n [x 0, x 1, x 2, x 3, x 4]

/-- Helper: `foldl` with an additive accumulator shifts by the initial value. -/
theorem foldl_add_shift {α : Type} (L : List α) (f : α → Nat) (init : Nat) :
    L.foldl (fun acc x => acc + f x) init = init + L.foldl (fun acc x => acc + f x) 0 := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

theorem diffCount_cons_aux (n d : Nat) (S : List Nat) (a : Nat) (L : List Nat) :
    (a :: L).foldl (fun acc x => acc + (S.filter (fun b => cdiff n x b == d)).length) 0 =
    (S.filter (fun b => cdiff n a b == d)).length +
    L.foldl (fun acc x => acc + (S.filter (fun b => cdiff n x b == d)).length) 0 := by
  simp only [List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift]

/-- For `a, b < n` and `d < n`, `cdiff n a b = d ↔ (b + d) % n = a`. -/
theorem cdiff_eq_iff {n a b d : Nat} (ha : a < n) (hb : b < n) (hd : d < n) :
    cdiff n a b = d ↔ (b + d) % n = a := by
  unfold cdiff
  constructor
  · intro h
    by_cases hab : b ≤ a
    · have h1 : a + n - b = (a - b) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      have h2 : b + d = a := by omega
      rw [h2, Nat.mod_eq_of_lt ha]
    · have h1 : a + n - b < n := by omega
      rw [Nat.mod_eq_of_lt h1] at h
      have h2 : b + d = a + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · intro h
    by_cases hbd : b + d < n
    · rw [Nat.mod_eq_of_lt hbd] at h
      have h1 : a + n - b = d + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
    · have h2 : b + d = (b + d - n) + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      have h1 : a + n - b = d := by omega
      rw [h1, Nat.mod_eq_of_lt hd]

/-- In a `Nodup` list `S` of residues `< n`, for any `a < n` and `d < n`, the number
    of `b ∈ S` with `cdiff n a b = d` is `1` if `(a + (n - d) % n) % n ∈ S` and `0` otherwise. -/
theorem filter_eq_one_of_nodup {α : Type} [BEq α] [LawfulBEq α] (L : List α)
    (hnd : L.Nodup) (x : α) :
    (L.filter (fun y => y == x)).length = if x ∈ L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    by_cases hax : a = x
    · subst hax
      simp only [beq_self_eq_true, List.length_cons, List.mem_cons, true_or, ↓reduceIte]
      have hzero : (t.filter (fun y => y == a)).length = 0 := by
        rw [ih hnd.2]
        simp [hnd.1]
      omega
    · have hbeq : (a == x) = false := beq_false_of_ne hax
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rw [ih hnd.2]
      have : x ≠ a := fun h => hax h.symm
      simp [this]

/-- For `a, b < n` and `d < n`, `cdiff n a b = d ↔ b = cdiff n a d`. -/
theorem cdiff_swap {n a b d : Nat} (ha : a < n) (hb : b < n) (hd : d < n) :
    cdiff n a b = d ↔ b = cdiff n a d := by
  rw [cdiff_eq_iff ha hb hd]
  constructor
  · intro h
    symm
    exact (cdiff_eq_iff ha hd hb).mpr (by rw [Nat.add_comm]; exact h)
  · intro h
    rw [h]
    have hc : cdiff n a d < n := Nat.mod_lt _ (by omega)
    have h2 := (cdiff_eq_iff ha hd hc).mp rfl
    rw [Nat.add_comm] at h2
    exact h2

/-- Equivalence with the direct circulant dot-product formulation:
    `diffCount n S d = rowDot n S d` for every `d < n`. -/
theorem diffCount_eq_rowDot {n : Nat} {S : List Nat}
    (hnd : S.Nodup) (hb : ∀ a ∈ S, a < n) {d : Nat} (hd : d < n) :
    diffCount n S d = rowDot n S d := by
  -- Swap summation order: count pairs (a, b) with (b + d) % n = a
  have hsum : ∀ L : List Nat, (∀ a ∈ L, a < n) →
      L.foldl (fun acc a => acc + (S.filter (fun b => cdiff n a b == d)).length) 0 =
      (L.filter (fun a => S.contains (cdiff n a d))).length := by
    intro L hLb
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [diffCount_cons_aux]
      have ha : a < n := hLb a (List.mem_cons_self ..)
      have ht : ∀ x ∈ t, x < n := fun x hx => hLb x (List.mem_cons_of_mem _ hx)
      rw [ih ht]
      have hfilt : S.filter (fun b => cdiff n a b == d) = S.filter (fun b => b == cdiff n a d) := by
        apply List.filter_congr
        intro b hbm
        have hbn : b < n := hb b hbm
        by_cases h : cdiff n a b = d
        · have h2 : b = cdiff n a d := (cdiff_swap ha hbn hd).mp h
          rw [beq_iff_eq.mpr h, beq_iff_eq.mpr h2]
        · have hne : b ≠ cdiff n a d := fun heq => h ((cdiff_swap ha hbn hd).mpr heq)
          rw [beq_false_of_ne h, beq_false_of_ne hne]
      rw [hfilt, filter_eq_one_of_nodup S hnd (cdiff n a d)]
      simp only [List.filter_cons]
      by_cases hmem : cdiff n a d ∈ S
      · have hcont : S.contains (cdiff n a d) = true := List.contains_iff_mem.mpr hmem
        rw [hcont]; simp only [hmem, ↓reduceIte, List.length_cons]; omega
      · have hcont : S.contains (cdiff n a d) = false := by
          cases hc : S.contains (cdiff n a d)
          · rfl
          · exact absurd (List.contains_iff_mem.mp hc) hmem
        rw [hcont]; simp only [hmem, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
  unfold diffCount rowDot
  rw [hsum S hb]
  -- Bijection between `{a ∈ S : cdiff n a d ∈ S}` and `{b ∈ S : (b + d) % n ∈ S}`
  -- Both count pairs `(a, b) ∈ S × S` with `(b + d) % n = a`.
  have hbij : ∀ L : List Nat, L.Nodup → (∀ a ∈ L, a < n) →
      (L.filter (fun a => S.contains (cdiff n a d))).length =
      (S.filter (fun b => L.contains ((b + d) % n))).length := by
    intro L hLnd hLb
    induction L with
    | nil =>
      simp only [List.filter_nil, List.length_nil]
      have : S.filter (fun b => ([] : List Nat).contains ((b + d) % n)) = [] := by
        simp [List.filter_eq_nil_iff]
      rw [this]; rfl
    | cons a t ih =>
      rw [List.nodup_cons] at hLnd
      have ha : a < n := hLb a (List.mem_cons_self ..)
      have ht : ∀ x ∈ t, x < n := fun x hx => hLb x (List.mem_cons_of_mem _ hx)
      rw [List.filter_cons]
      have hsplit : ∀ U : List Nat, U.Nodup → (∀ b ∈ U, b < n) →
          (U.filter (fun b => (a :: t).contains ((b + d) % n))).length =
          (if cdiff n a d ∈ U then 1 else 0) +
          (U.filter (fun b => t.contains ((b + d) % n))).length := by
        intro U hUnd hUb
        induction U with
        | nil => simp
        | cons b u ihu =>
          rw [List.nodup_cons] at hUnd
          have hbn : b < n := hUb b (List.mem_cons_self ..)
          have hu : ∀ x ∈ u, x < n := fun x hx => hUb x (List.mem_cons_of_mem _ hx)
          have ihu' := ihu hUnd.2 hu
          simp only [List.filter_cons, List.contains_cons] at ihu' ⊢
          by_cases hba : (b + d) % n = a
          · have hbcd : b = cdiff n a d := (cdiff_swap ha hbn hd).mp ((cdiff_eq_iff ha hbn hd).mpr hba)
            have hnot_t : t.contains ((b + d) % n) = false := by
              rw [hba]
              cases hc : t.contains a
              · rfl
              · exact absurd (List.contains_iff_mem.mp hc) hLnd.1
            have hnot_u : cdiff n a d ∉ u := by rw [← hbcd]; exact hUnd.1
            have hbeq : (((b + d) % n) == a) = true := beq_iff_eq.mpr hba
            have hmem_bu : cdiff n a d ∈ b :: u := by rw [← hbcd]; exact List.mem_cons_self ..
            rw [hbeq, Bool.true_or, hnot_t]
            simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, hmem_bu, hnot_u] at ihu' ⊢
            omega
          · have hbcd : b ≠ cdiff n a d := fun heq => hba ((cdiff_eq_iff ha hbn hd).mp ((cdiff_swap ha hbn hd).mpr heq))
            have hbeq : (((b + d) % n) == a) = false := beq_false_of_ne hba
            have hmem_iff : (cdiff n a d ∈ b :: u) ↔ (cdiff n a d ∈ u) := by
              simp [List.mem_cons, Ne.symm hbcd]
            rw [hbeq, Bool.false_or]
            cases hc : t.contains ((b + d) % n)
            · simp only [Bool.false_eq_true, ↓reduceIte, hmem_iff]
              exact ihu'
            · simp only [↓reduceIte, List.length_cons, hmem_iff]
              omega
      rw [hsplit S hnd hb, ← ih hLnd.2 ht]
      by_cases hmem : cdiff n a d ∈ S
      · have hcont : S.contains (cdiff n a d) = true := List.contains_iff_mem.mpr hmem
        rw [hcont]; simp only [hmem, ↓reduceIte, List.length_cons]; omega
      · have hcont : S.contains (cdiff n a d) = false := by
          cases hc : S.contains (cdiff n a d)
          · rfl
          · exact absurd (List.contains_iff_mem.mp hc) hmem
        rw [hcont]; simp only [hmem, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
  exact hbij S hnd hb

/-- Circulant matrix orthogonality (`rowDot n S k ≡ δ_{0,k} (mod 2)` for all `k < n`)
    is equivalent to `OrthSupport n S` (given `S.Nodup` and `∀ a ∈ S, a < n`). -/
theorem orthSupport_iff_rowDot {n : Nat} {S : List Nat} (hn : 0 < n)
    (hnd : S.Nodup) (hb : ∀ a ∈ S, a < n) :
    OrthSupport n S ↔ (∀ k, k < n → rowDot n S k % 2 = if k = 0 then 1 else 0) := by
  constructor
  · intro h k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte]
      have hdot0 : rowDot n S 0 = S.length := by
        unfold rowDot
        have : S.filter (fun a => S.contains ((a + 0) % n)) = S := by
          apply List.filter_eq_self.mpr
          intro a ha
          rw [Nat.add_zero, Nat.mod_eq_of_lt (hb a ha)]
          exact List.contains_iff_mem.mpr ha
        rw [this]
      rw [hdot0]
      exact h.odd_len
    · simp only [hk0, ↓reduceIte]
      rw [← diffCount_eq_rowDot hnd hb hk]
      exact h.even_diff k (by omega) hk
  · intro h
    refine ⟨hnd, hb, ?_, ?_⟩
    · have h0 := h 0 hn
      simp only [↓reduceIte] at h0
      have hdot0 : rowDot n S 0 = S.length := by
        unfold rowDot
        have : S.filter (fun a => S.contains ((a + 0) % n)) = S := by
          apply List.filter_eq_self.mpr
          intro a ha
          rw [Nat.add_zero, Nat.mod_eq_of_lt (hb a ha)]
          exact List.contains_iff_mem.mpr ha
        rw [this]
      rw [hdot0] at h0
      exact h0
    · intro d hd1 hdn
      have hd := h d hdn
      have hd0 : d ≠ 0 := by omega
      simp only [hd0, ↓reduceIte] at hd
      rw [diffCount_eq_rowDot hnd hb hdn]
      exact hd

end Weight5OrthCirculants
