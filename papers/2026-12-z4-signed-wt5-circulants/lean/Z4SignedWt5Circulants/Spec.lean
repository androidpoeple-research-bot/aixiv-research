namespace Z4SignedWt5Circulants

/-- Cyclic difference `(a - b) mod n` for `a, b < n` and `0 < n`. -/
def cdiff (n a b : Nat) : Nat := (a + n - b) % n

/-- Sum of `f x` over a list `L`. -/
def sumInt (L : List α) (f : α → Int) : Int :=
  L.foldr (fun x acc => f x + acc) 0

/-- Autocorrelation `c_d = ∑_{a-b ≡ d (mod n)} ε_a ε_b` over `ℤ`. -/
def autocorr (n : Nat) (L : List (Nat × Int)) (d : Nat) : Int :=
  sumInt L fun p =>
    sumInt L fun q =>
      if cdiff n p.1 q.1 = d then p.2 * q.2 else 0

/-- Signed inner product of row 0 and row `k` of the circulant matrix `C_L`. -/
def rowDotZ4 (n : Nat) (L : List (Nat × Int)) (k : Nat) : Int :=
  sumInt L fun p =>
    sumInt L fun q =>
      if (q.1 + k) % n = p.1 then p.2 * q.2 else 0

/-- Validity of a signed support list `L` modulo `n`:
    all residues `< n`, pairwise distinct residues, all signs in `{1, -1}`. -/
structure ValidSigned (n : Nat) (L : List (Nat × Int)) : Prop where
  hn : 0 < n
  bound : ∀ p ∈ L, p.1 < n
  nodup : (L.map Prod.fst).Nodup
  unit : ∀ p ∈ L, p.2 = 1 ∨ p.2 = -1

/-- Orthogonality of a signed circulant `f(x) = ∑ ε_s x^s` in `(ℤ/4ℤ)[x]/(x^n - 1)`. -/
structure SignedOrth (n : Nat) (L : List (Nat × Int)) : Prop extends ValidSigned n L where
  c0_mod4 : autocorr n L 0 % 4 = 1
  cd_mod4 : ∀ d, 1 ≤ d → d < n → autocorr n L d % 4 = 0

theorem sumInt_nil (f : α → Int) : sumInt [] f = 0 := rfl

theorem sumInt_cons (x : α) (xs : List α) (f : α → Int) :
    sumInt (x :: xs) f = f x + sumInt xs f := rfl

theorem sumInt_append (xs ys : List α) (f : α → Int) :
    sumInt (xs ++ ys) f = sumInt xs f + sumInt ys f := by
  induction xs with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp [sumInt_cons, ih]
    omega

theorem sumInt_congr {L : List α} {f g : α → Int} (h : ∀ x ∈ L, f x = g x) :
    sumInt L f = sumInt L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumInt_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [hx, hxs]

theorem sumInt_add (L : List α) (f g : α → Int) :
    sumInt L (fun x => f x + g x) = sumInt L f + sumInt L g := by
  induction L with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp [sumInt_cons, ih]
    omega

theorem sumInt_mul_left (L : List α) (c : Int) (f : α → Int) :
    sumInt L (fun x => c * f x) = c * sumInt L f := by
  induction L with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp [sumInt_cons, ih, Int.mul_add]

theorem sumInt_mul_right (L : List α) (c : Int) (f : α → Int) :
    sumInt L (fun x => f x * c) = sumInt L f * c := by
  induction L with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp [sumInt_cons, ih, Int.add_mul]

theorem sumInt_zero (L : List α) : sumInt L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [sumInt_cons, ih]

theorem sumInt_comm (xs : List α) (ys : List β) (f : α → β → Int) :
    sumInt xs (fun x => sumInt ys (fun y => f x y)) =
    sumInt ys (fun y => sumInt xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp [sumInt_nil, sumInt_zero]
  | cons x xs ihx =>
    simp [sumInt_cons, sumInt_add, ihx]

theorem sumInt_const (L : List α) (c : Int) :
    sumInt L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp [sumInt_cons, ih, Int.add_mul]
    omega

theorem mod_lt_two_mul {n x : Nat} (hx : x < 2 * n) :
    x % n = if x < n then x else x - n := by
  split
  · next h => exact Nat.mod_eq_of_lt h
  · next h =>
    have hge : n ≤ x := by omega
    rw [Nat.mod_eq_sub_mod hge]
    exact Nat.mod_eq_of_lt (by omega)

theorem cdiff_eq_if (n a b : Nat) (ha : a < n) (hb : b < n) :
    cdiff n a b = if b ≤ a then a - b else a + n - b := by
  unfold cdiff
  rw [mod_lt_two_mul (by omega)]
  split <;> split <;> omega

theorem cdiff_eq_iff (n a b k : Nat) (ha : a < n) (hb : b < n) (hk : k < n) :
    cdiff n a b = k ↔ (b + k) % n = a := by
  rw [cdiff_eq_if n a b ha hb, mod_lt_two_mul (by omega)]
  split <;> split <;> constructor <;> intro h <;> omega

theorem autocorr_eq_rowDotZ4 (n : Nat) (L : List (Nat × Int)) (hv : ValidSigned n L)
    (k : Nat) (hk : k < n) :
    autocorr n L k = rowDotZ4 n L k := by
  unfold autocorr rowDotZ4
  apply sumInt_congr
  intro p hp
  apply sumInt_congr
  intro q hq
  have hp' := hv.bound p hp
  have hq' := hv.bound q hq
  have hiff := cdiff_eq_iff n p.1 q.1 k hp' hq' hk
  by_cases h1 : cdiff n p.1 q.1 = k
  · have h2 : (q.1 + k) % n = p.1 := hiff.mp h1
    simp [h1, h2]
  · have h2 : (q.1 + k) % n ≠ p.1 := fun hc => h1 (hiff.mpr hc)
    simp [h1, h2]

/-- Direct equivalence between `SignedOrth n L` and `C_L C_L^T ≡ I_n (mod 4)`. -/
theorem signedOrth_iff_rowDotZ4 (n : Nat) (L : List (Nat × Int)) (hv : ValidSigned n L) :
    SignedOrth n L ↔
      (∀ k, k < n → rowDotZ4 n L k % 4 = if k = 0 then 1 else 0) := by
  constructor
  · intro ho k hk
    rw [← autocorr_eq_rowDotZ4 n L hv k hk]
    by_cases h0 : k = 0
    · subst h0; simp [ho.c0_mod4]
    · simp only [h0, ↓reduceIte]
      exact ho.cd_mod4 k (Nat.pos_of_ne_zero h0) hk
  · intro h
    refine ⟨hv, ?_, ?_⟩
    · rw [autocorr_eq_rowDotZ4 n L hv 0 hv.hn]
      simpa using h 0 hv.hn
    · intro d hd1 hdn
      rw [autocorr_eq_rowDotZ4 n L hv d hdn]
      have hne : d ≠ 0 := by omega
      simpa [hne] using h d hdn

theorem cdiff_self_zero (n a b : Nat) (ha : a < n) (hb : b < n) :
    cdiff n a b = 0 ↔ a = b := by
  rw [cdiff_eq_if n a b ha hb]
  split <;> constructor <;> intro h <;> omega

theorem sumInt_eq_single_of_nodup {L : List (Nat × Int)} {p : Nat × Int}
    (hp : p ∈ L) (hnd : (L.map Prod.fst).Nodup)
    (f : Nat × Int → Int) (h0 : ∀ q ∈ L, q.1 ≠ p.1 → f q = 0) :
    sumInt L f = f p := by
  induction L with
  | nil => cases hp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [sumInt_cons]
    cases hp with
    | head =>
      have hxs : sumInt xs f = 0 := by
        rw [← sumInt_zero xs]
        apply sumInt_congr
        intro y hy
        apply h0 y (List.mem_cons_of_mem _ hy)
        intro heq
        exact hnd.1 (heq ▸ List.mem_map_of_mem hy)
      omega
    | tail _ hmem =>
      have hne : x.1 ≠ p.1 := by
        intro heq
        exact hnd.1 (heq ▸ List.mem_map_of_mem hmem)
      have hx0 : f x = 0 := h0 x (List.mem_cons_self ..) hne
      have ih' := ih hmem hnd.2 (fun y hy hyn => h0 y (List.mem_cons_of_mem _ hy) hyn)
      omega

/-- Exact identity `autocorr n L 0 = L.length` for any valid signed support. -/
theorem autocorr_zero_eq_length (n : Nat) (L : List (Nat × Int)) (hv : ValidSigned n L) :
    autocorr n L 0 = (L.length : Int) := by
  unfold autocorr
  have hinner : ∀ p ∈ L,
      (sumInt L fun q => if cdiff n p.1 q.1 = 0 then p.2 * q.2 else 0) = 1 := by
    intro p hp
    have h1 := sumInt_eq_single_of_nodup hp hv.nodup
      (fun q => if cdiff n p.1 q.1 = 0 then p.2 * q.2 else 0)
      (by
        intro q hq hne
        have : cdiff n p.1 q.1 ≠ 0 := by
          intro hc
          exact hne ((cdiff_self_zero n p.1 q.1 (hv.bound p hp) (hv.bound q hq)).mp hc).symm
        simp [this])
    rw [h1]
    have hself : cdiff n p.1 p.1 = 0 :=
      (cdiff_self_zero n p.1 p.1 (hv.bound p hp) (hv.bound p hp)).mpr rfl
    simp only [hself, ↓reduceIte]
    rcases hv.unit p hp with h | h <;> simp [h]
  rw [sumInt_congr hinner, sumInt_const]
  omega

/-- Symmetry `autocorr n L (n - d) = autocorr n L d` for `1 ≤ d < n`. -/
theorem autocorr_symm (n : Nat) (L : List (Nat × Int)) (hv : ValidSigned n L)
    (d : Nat) (hd1 : 1 ≤ d) (hdn : d < n) :
    autocorr n L (n - d) = autocorr n L d := by
  unfold autocorr
  rw [sumInt_comm]
  apply sumInt_congr
  intro q hq
  apply sumInt_congr
  intro p hp
  have hp' := hv.bound p hp
  have hq' := hv.bound q hq
  have hiff : cdiff n p.1 q.1 = n - d ↔ cdiff n q.1 p.1 = d := by
    rw [cdiff_eq_if n p.1 q.1 hp' hq', cdiff_eq_if n q.1 p.1 hq' hp']
    split <;> split <;> constructor <;> intro h <;> omega
  by_cases h1 : cdiff n p.1 q.1 = n - d
  · have h2 := hiff.mp h1
    simp [h1, h2, Int.mul_comm]
  · have h2 : cdiff n q.1 p.1 ≠ d := fun hc => h1 (hiff.mpr hc)
    simp [h1, h2]

end Z4SignedWt5Circulants
