import Weight5OrthCirculants.Spec

/-!
# Explicit Weight-5 Orthogonal Circulant Witness Families

Proves sufficiency in Theorems 2 and 3 for all `n ≥ 1` satisfying
`(2 ∣ n ∧ 6 ≤ n) ∨ (3 ∣ n ∧ 9 ≤ n) ∨ (11 ∣ n)` via four explicit families:
- `n = 6`: `{0, 1, 2, 3, 4}`
- `n = 2m (m ≥ 4)`: `{0, 1, 2, m, m + 2}`
- `n = 3m (m ≥ 3)`: `{0, m, 2m, 1, 1 + m}`
- `n = 11m (m ≥ 1)`: `{0, m, 2m, 4m, 7m}`
-/

namespace Weight5OrthCirculants

/-- Helper: count occurrences of `d` in a list. -/
def cnt (L : List Nat) (d : Nat) : Nat := (L.filter (fun x => x == d)).length

theorem cnt_cons (a : Nat) (t : List Nat) (d : Nat) :
    cnt (a :: t) d = (if a == d then 1 else 0) + cnt t d := by
  unfold cnt
  simp only [List.filter_cons]
  cases (a == d) <;> simp <;> omega

theorem cnt_append (L1 L2 : List Nat) (d : Nat) :
    cnt (L1 ++ L2) d = cnt L1 d + cnt L2 d := by
  induction L1 with
  | nil => simp [cnt]
  | cons a t ih =>
    simp only [List.cons_append, cnt_cons, ih]
    omega

/-- Unrolled `diffCount` for a 5-element list `[a0, a1, a2, a3, a4]` with `d ≠ 0`:
    equals the count of `d` in the 20 ordered off-diagonal cyclic differences. -/
theorem filter_len_cons {α : Type} (p : α → Bool) (a : α) (t : List α) :
    ((a :: t).filter p).length = (if p a then 1 else 0) + (t.filter p).length := by
  simp only [List.filter_cons]
  cases p a <;> simp <;> omega

theorem diffCount_five {n a0 a1 a2 a3 a4 d : Nat}
    (ha0 : a0 < n) (ha1 : a1 < n) (ha2 : a2 < n) (ha3 : a3 < n) (ha4 : a4 < n)
    (hd : 1 ≤ d) :
    diffCount n [a0, a1, a2, a3, a4] d =
    cnt [cdiff n a0 a1, cdiff n a0 a2, cdiff n a0 a3, cdiff n a0 a4,
         cdiff n a1 a0, cdiff n a1 a2, cdiff n a1 a3, cdiff n a1 a4,
         cdiff n a2 a0, cdiff n a2 a1, cdiff n a2 a3, cdiff n a2 a4,
         cdiff n a3 a0, cdiff n a3 a1, cdiff n a3 a2, cdiff n a3 a4,
         cdiff n a4 a0, cdiff n a4 a1, cdiff n a4 a2, cdiff n a4 a3] d := by
  have hdiag : ∀ a, a < n → (cdiff n a a == d) = false := by
    intro a ha
    have h0 : cdiff n a a = 0 := by
      unfold cdiff
      have : a + n - a = n := by omega
      rw [this, Nat.mod_self]
    rw [h0]
    exact beq_false_of_ne (by omega)
  unfold diffCount
  simp only [List.foldl_cons, List.foldl_nil, filter_len_cons, List.filter_nil, List.length_nil,
             cnt, hdiag a0 ha0, hdiag a1 ha1, hdiag a2 ha2, hdiag a3 ha3, hdiag a4 ha4,
             Bool.false_eq_true, ↓reduceIte]
  omega

/-- Even-count parity lemma: if `a = b`, then `(if a == d then 1 else 0) + (if b == d then 1 else 0)` is even. -/
theorem pair_mod2 {a b d : Nat} (h : a = b) :
    ((if a == d then 1 else 0) + (if b == d then 1 else 0)) % 2 = 0 := by
  subst h
  cases (a == d) <;> decide

/-- Helper for modular arithmetic of `cdiff`: when `a ≥ b` and `a - b < n`, `cdiff n a b = a - b`. -/
theorem cdiff_of_ge {n a b : Nat} (hge : b ≤ a) (hlt : a - b < n) :
    cdiff n a b = a - b := by
  unfold cdiff
  have h1 : a + n - b = (a - b) + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- Helper for modular arithmetic of `cdiff`: when `a < b` and `b < n`, `cdiff n a b = a + n - b`. -/
theorem cdiff_of_lt {n a b : Nat} (hlt : a < b) (hb : b < n) :
    cdiff n a b = a + n - b := by
  unfold cdiff
  exact Nat.mod_eq_of_lt (by omega)

/-- Witness 1 (`n = 6`): `{0, 1, 2, 3, 4}` is a weight-5 orthogonal binary circulant. -/
theorem even6_witness : Orth5 6 (fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 4) := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  · intro d hd1 hdn
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Witness 2 (`n = 2m`, `m ≥ 4`): `{0, 1, 2, m, m + 2}` is a weight-5 orthogonal binary circulant. -/
theorem even_ge8_witness (m : Nat) (hm : 4 ≤ m) :
    Orth5 (2 * m) (fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => m | ⟨4, _⟩ => m + 2) := by
  unfold Orth5; dsimp
  refine ⟨?_, ?_, by simp, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  · intro d hd1 hdn
    rw [diffCount_five (by omega) (by omega) (by omega) (by omega) (by omega) hd1]
    simp only [
      cdiff_of_lt (n := 2 * m) (a := 0) (b := 1) (by omega) (by omega),
      cdiff_of_lt (n := 2 * m) (a := 0) (b := 2) (by omega) (by omega),
      cdiff_of_lt (n := 2 * m) (a := 0) (b := m) (by omega) (by omega),
      cdiff_of_lt (n := 2 * m) (a := 0) (b := m + 2) (by omega) (by omega),
      cdiff_of_ge (n := 2 * m) (a := 1) (b := 0) (by omega) (by omega),
      cdiff_of_lt (n := 2 * m) (a := 1) (b := 2) (by omega) (by omega),
      cdiff_of_lt (n := 2 * m) (a := 1) (b := m) (by omega) (by omega),
      cdiff_of_lt (n := 2 * m) (a := 1) (b := m + 2) (by omega) (by omega),
      cdiff_of_ge (n := 2 * m) (a := 2) (b := 0) (by omega) (by omega),
      cdiff_of_ge (n := 2 * m) (a := 2) (b := 1) (by omega) (by omega),
      cdiff_of_lt (n := 2 * m) (a := 2) (b := m) (by omega) (by omega),
      cdiff_of_lt (n := 2 * m) (a := 2) (b := m + 2) (by omega) (by omega),
      cdiff_of_ge (n := 2 * m) (a := m) (b := 0) (by omega) (by omega),
      cdiff_of_ge (n := 2 * m) (a := m) (b := 1) (by omega) (by omega),
      cdiff_of_ge (n := 2 * m) (a := m) (b := 2) (by omega) (by omega),
      cdiff_of_lt (n := 2 * m) (a := m) (b := m + 2) (by omega) (by omega),
      cdiff_of_ge (n := 2 * m) (a := m + 2) (b := 0) (by omega) (by omega),
      cdiff_of_ge (n := 2 * m) (a := m + 2) (b := 1) (by omega) (by omega),
      cdiff_of_ge (n := 2 * m) (a := m + 2) (b := 2) (by omega) (by omega),
      cdiff_of_ge (n := 2 * m) (a := m + 2) (b := m) (by omega) (by omega)]
    unfold cnt
    simp only [filter_len_cons, List.filter_nil, List.length_nil]
    have h1 : (0 + 2 * m - 1 == d) = (1 + 2 * m - 2 == d) := by congr 1; omega
    have h2 : (0 + 2 * m - 2 == d) = (m + 2 * m - (m + 2) == d) := by congr 1; omega
    have h3 : (0 + 2 * m - m == d) = (m - 0 == d) := by congr 1; omega
    have h4 : (0 + 2 * m - (m + 2) == d) = (m - 2 == d) := by congr 1; omega
    have h5 : (1 - 0 == d) = (2 - 1 == d) := rfl
    have h6 : (1 + 2 * m - m == d) = (m + 2 - 1 == d) := by congr 1; omega
    have h7 : (1 + 2 * m - (m + 2) == d) = (m - 1 == d) := by congr 1; omega
    have h8 : (2 - 0 == d) = (m + 2 - m == d) := by congr 1; omega
    have h9 : (2 + 2 * m - m == d) = (m + 2 - 0 == d) := by congr 1; omega
    have h10 : (2 + 2 * m - (m + 2) == d) = (m + 2 - 2 == d) := by congr 1; omega
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    omega

/-- Witness 3 (`n = 3m`, `m ≥ 3`): `{0, m, 2m, 1, 1 + m}` is a weight-5 orthogonal binary circulant. -/
theorem mod3_ge9_witness (m : Nat) (hm : 3 ≤ m) :
    Orth5 (3 * m) (fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => m | ⟨2, _⟩ => 2 * m | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 1 + m) := by
  unfold Orth5; dsimp
  refine ⟨?_, ?_, by simp, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  · intro d hd1 hdn
    rw [diffCount_five (by omega) (by omega) (by omega) (by omega) (by omega) hd1]
    simp only [
      cdiff_of_lt (n := 3 * m) (a := 0) (b := m) (by omega) (by omega),
      cdiff_of_lt (n := 3 * m) (a := 0) (b := 2 * m) (by omega) (by omega),
      cdiff_of_lt (n := 3 * m) (a := 0) (b := 1) (by omega) (by omega),
      cdiff_of_lt (n := 3 * m) (a := 0) (b := 1 + m) (by omega) (by omega),
      cdiff_of_ge (n := 3 * m) (a := m) (b := 0) (by omega) (by omega),
      cdiff_of_lt (n := 3 * m) (a := m) (b := 2 * m) (by omega) (by omega),
      cdiff_of_ge (n := 3 * m) (a := m) (b := 1) (by omega) (by omega),
      cdiff_of_lt (n := 3 * m) (a := m) (b := 1 + m) (by omega) (by omega),
      cdiff_of_ge (n := 3 * m) (a := 2 * m) (b := 0) (by omega) (by omega),
      cdiff_of_ge (n := 3 * m) (a := 2 * m) (b := m) (by omega) (by omega),
      cdiff_of_ge (n := 3 * m) (a := 2 * m) (b := 1) (by omega) (by omega),
      cdiff_of_ge (n := 3 * m) (a := 2 * m) (b := 1 + m) (by omega) (by omega),
      cdiff_of_ge (n := 3 * m) (a := 1) (b := 0) (by omega) (by omega),
      cdiff_of_lt (n := 3 * m) (a := 1) (b := m) (by omega) (by omega),
      cdiff_of_lt (n := 3 * m) (a := 1) (b := 2 * m) (by omega) (by omega),
      cdiff_of_lt (n := 3 * m) (a := 1) (b := 1 + m) (by omega) (by omega),
      cdiff_of_ge (n := 3 * m) (a := 1 + m) (b := 0) (by omega) (by omega),
      cdiff_of_ge (n := 3 * m) (a := 1 + m) (b := m) (by omega) (by omega),
      cdiff_of_lt (n := 3 * m) (a := 1 + m) (b := 2 * m) (by omega) (by omega),
      cdiff_of_ge (n := 3 * m) (a := 1 + m) (b := 1) (by omega) (by omega)]
    unfold cnt
    simp only [filter_len_cons, List.filter_nil, List.length_nil]
    have h1 : (0 + 3 * m - m == d) = (m + 3 * m - 2 * m == d) := by congr 1; omega
    have h2 : (2 * m - 0 == d) = (1 + 3 * m - (1 + m) == d) := by congr 1; omega
    have h3 : (0 + 3 * m - 2 * m == d) = (m - 0 == d) := by congr 1; omega
    have h4 : (2 * m - m == d) = (1 + m - 1 == d) := by congr 1; omega
    have h5 : (0 + 3 * m - 1 == d) = (m + 3 * m - (1 + m) == d) := by congr 1; omega
    have h6 : (0 + 3 * m - (1 + m) == d) = (2 * m - 1 == d) := by congr 1; omega
    have h7 : (m - 1 == d) = (2 * m - (1 + m) == d) := by congr 1; omega
    have h8 : (1 - 0 == d) = (1 + m - m == d) := by congr 1; omega
    have h9 : (1 + 3 * m - m == d) = (1 + m + 3 * m - 2 * m == d) := by congr 1; omega
    have h10 : (1 + 3 * m - 2 * m == d) = (1 + m - 0 == d) := by congr 1; omega
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    omega

/-- Witness 4 (`n = 11m`, `m ≥ 1`): lifted Paley `(11, 5, 2)` difference set `{0, m, 2m, 4m, 7m}`. -/
theorem mod11_witness (m : Nat) (hm : 1 ≤ m) :
    Orth5 (11 * m) (fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => m | ⟨2, _⟩ => 2 * m | ⟨3, _⟩ => 4 * m | ⟨4, _⟩ => 7 * m) := by
  unfold Orth5; dsimp
  refine ⟨?_, ?_, by simp, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  · intro d hd1 hdn
    rw [diffCount_five (by omega) (by omega) (by omega) (by omega) (by omega) hd1]
    simp only [
      cdiff_of_lt (n := 11 * m) (a := 0) (b := m) (by omega) (by omega),
      cdiff_of_lt (n := 11 * m) (a := 0) (b := 2 * m) (by omega) (by omega),
      cdiff_of_lt (n := 11 * m) (a := 0) (b := 4 * m) (by omega) (by omega),
      cdiff_of_lt (n := 11 * m) (a := 0) (b := 7 * m) (by omega) (by omega),
      cdiff_of_ge (n := 11 * m) (a := m) (b := 0) (by omega) (by omega),
      cdiff_of_lt (n := 11 * m) (a := m) (b := 2 * m) (by omega) (by omega),
      cdiff_of_lt (n := 11 * m) (a := m) (b := 4 * m) (by omega) (by omega),
      cdiff_of_lt (n := 11 * m) (a := m) (b := 7 * m) (by omega) (by omega),
      cdiff_of_ge (n := 11 * m) (a := 2 * m) (b := 0) (by omega) (by omega),
      cdiff_of_ge (n := 11 * m) (a := 2 * m) (b := m) (by omega) (by omega),
      cdiff_of_lt (n := 11 * m) (a := 2 * m) (b := 4 * m) (by omega) (by omega),
      cdiff_of_lt (n := 11 * m) (a := 2 * m) (b := 7 * m) (by omega) (by omega),
      cdiff_of_ge (n := 11 * m) (a := 4 * m) (b := 0) (by omega) (by omega),
      cdiff_of_ge (n := 11 * m) (a := 4 * m) (b := m) (by omega) (by omega),
      cdiff_of_ge (n := 11 * m) (a := 4 * m) (b := 2 * m) (by omega) (by omega),
      cdiff_of_lt (n := 11 * m) (a := 4 * m) (b := 7 * m) (by omega) (by omega),
      cdiff_of_ge (n := 11 * m) (a := 7 * m) (b := 0) (by omega) (by omega),
      cdiff_of_ge (n := 11 * m) (a := 7 * m) (b := m) (by omega) (by omega),
      cdiff_of_ge (n := 11 * m) (a := 7 * m) (b := 2 * m) (by omega) (by omega),
      cdiff_of_ge (n := 11 * m) (a := 7 * m) (b := 4 * m) (by omega) (by omega)]
    unfold cnt
    simp only [filter_len_cons, List.filter_nil, List.length_nil]
    have h1 : (0 + 11 * m - m == d) = (m + 11 * m - 2 * m == d) := by congr 1; omega
    have h2 : (0 + 11 * m - 2 * m == d) = (2 * m + 11 * m - 4 * m == d) := by congr 1; omega
    have h3 : (0 + 11 * m - 4 * m == d) = (7 * m - 0 == d) := by congr 1; omega
    have h4 : (0 + 11 * m - 7 * m == d) = (4 * m - 0 == d) := by congr 1; omega
    have h5 : (m - 0 == d) = (2 * m - m == d) := by congr 1; omega
    have h6 : (m + 11 * m - 4 * m == d) = (4 * m + 11 * m - 7 * m == d) := by congr 1; omega
    have h7 : (m + 11 * m - 7 * m == d) = (7 * m - 2 * m == d) := by congr 1; omega
    have h8 : (2 * m - 0 == d) = (4 * m - 2 * m == d) := by congr 1; omega
    have h9 : (2 * m + 11 * m - 7 * m == d) = (7 * m - m == d) := by congr 1; omega
    have h10 : (4 * m - m == d) = (7 * m - 4 * m == d) := by congr 1; omega
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    omega

/-- Combined sufficiency for all `n ≥ 1`. -/
theorem wt5_orth_sufficient {n : Nat}
    (h : (2 ∣ n ∧ 6 ≤ n) ∨ (3 ∣ n ∧ 9 ≤ n) ∨ 11 ∣ n) (hn : 1 ≤ n) :
    ∃ x : Fin 5 → Nat, Orth5 n x := by
  rcases h with ⟨⟨m, rfl⟩, h6⟩ | ⟨⟨m, rfl⟩, h9⟩ | ⟨m, rfl⟩
  · by_cases hm3 : m = 3
    · subst hm3; exact ⟨_, even6_witness⟩
    · exact ⟨_, even_ge8_witness m (by omega)⟩
  · exact ⟨_, mod3_ge9_witness m (by omega)⟩
  · exact ⟨_, mod11_witness m (by omega)⟩

end Weight5OrthCirculants
