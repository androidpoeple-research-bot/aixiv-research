/-!
# Theorems B & C: Surgery Obstructions, Algebraic Multi-Swaps, Coset Lifting, and Inner Path
Pure `Init`-only Lean 4.37.1 proofs:

### Theorem B (Local Surgery Obstructions & Constructive Swaps)
- `no_two_swap_scm`: No 2-swap preserves the 2-element difference multiset mod `n`.
- `no_three_swap_scm`: No 3-cycle preserves both the 3-element difference and sum multisets mod `n`.
- `no_two_edge_reversal_splice`: Preserving the 2-element sum multiset forces a degenerate edge.
- `gaussian_four_swap_preserves_ds`: Gaussian 4-swap `(p0, p3)(p1, p2)` preserves diff & sum multisets.
- `eisenstein_six_swap_preserves_ds`: Eisenstein double 3-cycle reflection preserves diff & sum multisets.

### Theorem C (Coset Shift Lifting & Family 3 Inner Path)
- `gCoset`: coset-shifted linear map on `Z_k`.
- `coset_shift_preserves_scm`: preserves nonzero bijectivity, nonzero/injective diffs and sums.
- `fam3_inner_path_is_pred`: `fInv (g x) = (x + p - 1) % p`, iterating `p - 1` times from `p - 1` hits `0`.
-/

namespace AbTerrace

/-! ### Elementary `Int` Divisibility & Modular Helpers (Pure `Init`) -/

private theorem int_dvd_zero (m : Int) : m ∣ 0 := ⟨0, by simp⟩

private theorem int_dvd_neg {m a : Int} (h : m ∣ a) : m ∣ -a := by
  rcases h with ⟨q, hq⟩
  refine ⟨-q, ?_⟩
  rw [hq, Int.mul_neg]

private theorem int_dvd_add {m a b : Int} (ha : m ∣ a) (hb : m ∣ b) : m ∣ a + b := by
  rcases ha with ⟨qa, hqa⟩
  rcases hb with ⟨qb, hqb⟩
  refine ⟨qa + qb, ?_⟩
  rw [hqa, hqb, Int.mul_add]

private theorem int_dvd_sub {m a b : Int} (ha : m ∣ a) (hb : m ∣ b) : m ∣ a - b := by
  rcases ha with ⟨qa, hqa⟩
  rcases hb with ⟨qb, hqb⟩
  refine ⟨qa - qb, ?_⟩
  rw [hqa, hqb, Int.mul_sub]

private theorem int_dvd_mul_right {m a : Int} (h : m ∣ a) (c : Int) : m ∣ a * c := by
  rcases h with ⟨q, hq⟩
  refine ⟨q * c, ?_⟩
  rw [hq, Int.mul_assoc]

private theorem int_emod_eq_of_dvd_sub {m a b : Int} (h : m ∣ a - b) : a % m = b % m := by
  rcases h with ⟨q, hq⟩
  have ha : a = b + m * q := by omega
  rw [ha, Int.add_mul_emod_self_left]

/-! ### Modular Congruence Helpers (`Nat`) -/

private theorem nat_add_mod_cancel_left {a b c n : Nat}
    (ha : a < n) (hb : b < n) (heq : (c + a) % n = (c + b) % n) : a = b := by
  have h1 : (c % n + a) % n = (c % n + b) % n := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt ha] at heq
    rw [Nat.add_mod c b, Nat.mod_eq_of_lt hb] at heq
    exact heq
  have hc : c % n < n := Nat.mod_lt c (by omega)
  have hmod_cases : ∀ x, x < n → (c % n + x) % n = if c % n + x < n then c % n + x else c % n + x - n := by
    intro x hx
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · have : c % n + x = (c % n + x - n) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [hmod_cases a ha, hmod_cases b hb] at h1
  split at h1 <;> split at h1 <;> omega

private theorem nat_add_mod_cancel_right {a b c n : Nat}
    (ha : a < n) (hb : b < n) (heq : (a + c) % n = (b + c) % n) : a = b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at heq
  exact nat_add_mod_cancel_left ha hb heq

private theorem nat_sub_mod_cancel_right {a b c n : Nat}
    (ha : a < n) (hb : b < n) (hc : c < n)
    (heq : (a + n - c) % n = (b + n - c) % n) : a = b := by
  have h2 : ((a + n - c) % n + c) % n = a := by
    rw [Nat.mod_add_mod]
    have : a + n - c + c = a + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have h3 : ((b + n - c) % n + c) % n = b := by
    rw [Nat.mod_add_mod]
    have : b + n - c + c = b + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  rw [← h2, ← h3, heq]

private theorem nat_sub_mod_cancel_left {a b c n : Nat}
    (ha : a < n) (hb : b < n) (hc : c < n)
    (heq : (c + n - a) % n = (c + n - b) % n) : a = b := by
  have h1 : ((c + n - a) % n + a) % n = c := by
    rw [Nat.mod_add_mod]
    have : c + n - a + a = c + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  have h2 : ((c + n - b) % n + b) % n = c := by
    rw [Nat.mod_add_mod]
    have : c + n - b + b = c + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  have h3 : ((c + n - a) % n + a) % n = ((c + n - a) % n + b) % n := by
    have h4 : ((c + n - a) % n + b) % n = ((c + n - b) % n + b) % n := by rw [heq]
    rw [h1, h4, h2]
  exact nat_add_mod_cancel_left ha hb h3

private theorem nat_sub_mod_to_int_eq {n a b c d : Nat}
    (hc : c ≤ a + n) (hd : d ≤ b + n)
    (heq : (a + n - c) % n = (b + n - d) % n) :
    ((a : Int) - c) % (n : Int) = ((b : Int) - d) % (n : Int) := by
  have hcast : (((a + n - c) % n : Nat) : Int) = (((b + n - d) % n : Nat) : Int) :=
    congrArg Nat.cast heq
  rw [Int.natCast_emod, Int.natCast_emod] at hcast
  have h1 : ((a + n - c : Nat) : Int) = (a : Int) - c + n := by omega
  have h2 : ((b + n - d : Nat) : Int) = (b : Int) - d + n := by omega
  rw [h1, h2, Int.add_emod_right, Int.add_emod_right] at hcast
  exact hcast

private theorem two_torsion_at_most_two {n x0 x1 x2 : Nat}
    (hx0 : x0 < n) (hx1 : x1 < n) (hx2 : x2 < n)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2)
    (ht1 : ((2 : Int) * ((x1 : Int) - x0)) % (n : Int) = 0)
    (ht2 : ((2 : Int) * ((x2 : Int) - x0)) % (n : Int) = 0) : False := by
  have hq_unit : ∀ {x : Nat}, x < n → x0 ≠ x →
      ((2 : Int) * ((x : Int) - x0)) % (n : Int) = 0 →
      (2 : Int) * ((x : Int) - x0) = -(n : Int) ∨ (2 : Int) * ((x : Int) - x0) = (n : Int) := by
    intro x hx hne ht
    rcases Int.dvd_of_emod_eq_zero ht with ⟨q, hq⟩
    have hlow : q > -2 := by
      by_cases h : q ≤ -2
      · have := Int.mul_le_mul_of_nonneg_left h (by omega : (0 : Int) ≤ (n : Int))
        omega
      · omega
    have hhigh : q < 2 := by
      by_cases h : q ≥ 2
      · have := Int.mul_le_mul_of_nonneg_left h (by omega : (0 : Int) ≤ (n : Int))
        omega
      · omega
    have hne0 : q ≠ 0 := by intro hz; subst hz; omega
    have hq_cases : q = -1 ∨ q = 1 := by omega
    rcases hq_cases with rfl | rfl
    · left; omega
    · right; omega
  rcases hq_unit hx1 h01 ht1 with h1 | h1 <;>
    rcases hq_unit hx2 h02 ht2 with h2 | h2 <;> omega

/-! ### Theorem B: Local Surgery Obstructions & Constructive Swaps -/

/-- No 2-swap on distinct inputs and outputs preserves the 2-element difference multiset mod `n`. -/
theorem no_two_swap_scm {n x0 x1 y0 y1 : Nat}
    (hx0 : x0 < n) (hx1 : x1 < n) (hy0 : y0 < n) (hy1 : y1 < n)
    (hxne : x0 ≠ x1) (hyne : y0 ≠ y1) :
    let d0 := (y0 + n - x0) % n
    let d1 := (y1 + n - x1) % n
    let e0 := (y1 + n - x0) % n
    let e1 := (y0 + n - x1) % n
    ¬((e0 = d0 ∧ e1 = d1) ∨ (e0 = d1 ∧ e1 = d0)) := by
  intro d0 d1 e0 e1 h
  rcases h with ⟨h0, _⟩ | ⟨h0, _⟩
  · exact hyne (nat_sub_mod_cancel_right hy1 hy0 hx0 h0).symm
  · exact hxne (nat_sub_mod_cancel_left hx0 hx1 hy1 h0)

/-- No 3-cycle `(y0, y1, y2) ↦ (y1, y2, y0)` on 3 distinct inputs/outputs simultaneously
preserves both the 3-element difference and sum multisets mod `n`. -/
theorem no_three_swap_scm {n x0 x1 x2 y0 y1 y2 : Nat}
    (hx0 : x0 < n) (hx1 : x1 < n) (hx2 : x2 < n)
    (hy0 : y0 < n) (hy1 : y1 < n) (hy2 : y2 < n)
    (hx01 : x0 ≠ x1) (hx02 : x0 ≠ x2) (hx12 : x1 ≠ x2)
    (hy01 : y0 ≠ y1) (hy02 : y0 ≠ y2) (hy12 : y1 ≠ y2)
    (hdiff :
      let d0 := (y0 + n - x0) % n; let d1 := (y1 + n - x1) % n; let d2 := (y2 + n - x2) % n
      let e0 := (y1 + n - x0) % n; let e1 := (y2 + n - x1) % n; let e2 := (y0 + n - x2) % n
      (e0 = d0 ∧ e1 = d1 ∧ e2 = d2) ∨ (e0 = d0 ∧ e1 = d2 ∧ e2 = d1) ∨
      (e0 = d1 ∧ e1 = d0 ∧ e2 = d2) ∨ (e0 = d1 ∧ e1 = d2 ∧ e2 = d0) ∨
      (e0 = d2 ∧ e1 = d0 ∧ e2 = d1) ∨ (e0 = d2 ∧ e1 = d1 ∧ e2 = d0))
    (hsum :
      let s0 := (y0 + x0) % n; let s1 := (y1 + x1) % n; let s2 := (y2 + x2) % n
      let t0 := (y1 + x0) % n; let t1 := (y2 + x1) % n; let t2 := (y0 + x2) % n
      (t0 = s0 ∧ t1 = s1 ∧ t2 = s2) ∨ (t0 = s0 ∧ t1 = s2 ∧ t2 = s1) ∨
      (t0 = s1 ∧ t1 = s0 ∧ t2 = s2) ∨ (t0 = s1 ∧ t1 = s2 ∧ t2 = s0) ∨
      (t0 = s2 ∧ t1 = s0 ∧ t2 = s1) ∨ (t0 = s2 ∧ t1 = s1 ∧ t2 = s0)) :
    False := by
  have _ := hy02
  dsimp only at hdiff hsum
  have hd_unique : (y1 + n - x0) % n = (y2 + n - x2) % n ∧
      (y2 + n - x1) % n = (y0 + n - x0) % n ∧
      (y0 + n - x2) % n = (y1 + n - x1) % n := by
    rcases hdiff with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, h1, h2⟩ | ⟨_, h1, _⟩
    · exact absurd (nat_sub_mod_cancel_right hy1 hy0 hx0 h0).symm hy01
    · exact absurd (nat_sub_mod_cancel_right hy1 hy0 hx0 h0).symm hy01
    · exact absurd (nat_sub_mod_cancel_left hx0 hx1 hy1 h0) hx01
    · exact absurd (nat_sub_mod_cancel_left hx0 hx1 hy1 h0) hx01
    · exact ⟨h0, h1, h2⟩
    · exact absurd (nat_sub_mod_cancel_right hy2 hy1 hx1 h1).symm hy12
  have hs_unique : (y1 + x0) % n = (y2 + x2) % n ∧
      (y2 + x1) % n = (y0 + x0) % n ∧
      (y0 + x2) % n = (y1 + x1) % n := by
    rcases hsum with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, h1, h2⟩ | ⟨_, h1, _⟩
    · exact absurd (nat_add_mod_cancel_right hy1 hy0 h0).symm hy01
    · exact absurd (nat_add_mod_cancel_right hy1 hy0 h0).symm hy01
    · exact absurd (nat_add_mod_cancel_left hx0 hx1 h0) hx01
    · exact absurd (nat_add_mod_cancel_left hx0 hx1 h0) hx01
    · exact ⟨h0, h1, h2⟩
    · exact absurd (nat_add_mod_cancel_right hy2 hy1 h1).symm hy12
  have htor_of : ∀ (a b c d : Nat), c ≤ a + n → d ≤ b + n →
      (a + n - c) % n = (b + n - d) % n → (a + c) % n = (b + d) % n →
      ((2 : Int) * ((d : Int) - c)) % (n : Int) = 0 := by
    intro a b c d hc hd he ht
    have he' := nat_sub_mod_to_int_eq hc hd he
    have ht' : ((a : Int) + c) % (n : Int) = ((b : Int) + d) % (n : Int) := by
      have hc' : (((a + c) % n : Nat) : Int) = (((b + d) % n : Nat) : Int) :=
        congrArg Nat.cast ht
      rw [Int.natCast_emod, Int.natCast_emod] at hc'
      simpa using hc'
    have hsub : (((a : Int) + c) - ((a : Int) - c)) % (n : Int) =
        (((b : Int) + d) - ((b : Int) - d)) % (n : Int) := by
      rw [Int.sub_emod, Int.sub_emod ((b : Int) + d), ht', he']
    have hdiff_zero :
        ((((b : Int) + d) - ((b : Int) - d)) - (((a : Int) + c) - ((a : Int) - c))) % (n : Int) = 0 := by
      rw [Int.sub_emod, hsub, Int.sub_self, Int.zero_emod]
    have hsimp :
        (((b : Int) + d) - ((b : Int) - d)) - (((a : Int) + c) - ((a : Int) - c)) =
        2 * ((d : Int) - c) := by omega
    rwa [hsimp] at hdiff_zero
  have ht2 := htor_of y1 y2 x0 x2 (by omega) (by omega) hd_unique.1 hs_unique.1
  have ht1 : ((2 : Int) * ((x1 : Int) - x0)) % (n : Int) = 0 := by
    have h := htor_of y2 y0 x1 x0 (by omega) (by omega) hd_unique.2.1 hs_unique.2.1
    have hneg : (2 : Int) * ((x1 : Int) - x0) = -((2 : Int) * ((x0 : Int) - x1)) := by omega
    rw [hneg]
    exact Int.emod_eq_zero_of_dvd (int_dvd_neg (Int.dvd_of_emod_eq_zero h))
  exact two_torsion_at_most_two hx0 hx1 hx2 hx01 hx02 hx12 ht1 ht2

/-- For `u, v, pu, pv < n`, preserving `{(u+v)%n, (pv+pu)%n} = {(u+pu)%n, (v+pv)%n}`
forces `v = pu ∨ u = pv`. -/
theorem no_two_edge_reversal_splice {n u v pu pv : Nat}
    (hu : u < n) (hv : v < n) (hpu : pu < n) (hpv : pv < n)
    (h : ((u + v) % n = (u + pu) % n ∧ (pv + pu) % n = (v + pv) % n) ∨
         ((u + v) % n = (v + pv) % n ∧ (pv + pu) % n = (u + pu) % n)) :
    v = pu ∨ u = pv := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · left; exact nat_add_mod_cancel_left hv hpu h1
  · right
    rw [Nat.add_comm v pv] at h1
    exact nat_add_mod_cancel_right hu hpv h1

/-- Gaussian 4-swap `(p0, p3)(p1, p2)` on `y(x) = a * x + c` preserves the 4-element
difference and sum multisets mod `m` whenever `m ∣ a * v + u` and `m ∣ a * u - v`. -/
theorem gaussian_four_swap_preserves_ds (m a c x0 u v : Int)
    (h1 : m ∣ a * v + u) (h2 : m ∣ a * u - v) :
    let p0 := x0; let p1 := x0 + u; let p2 := x0 + v; let p3 := x0 + u + v
    let y (x : Int) := a * x + c
    -- Difference multiset matching: (e0, e1, e2, e3) ≡ (d1, d3, d0, d2) mod m
    ((y p3 - p0) % m = (y p1 - p1) % m ∧
     (y p2 - p1) % m = (y p3 - p3) % m ∧
     (y p1 - p2) % m = (y p0 - p0) % m ∧
     (y p0 - p3) % m = (y p2 - p2) % m) ∧
    -- Sum multiset matching: (t0, t1, t2, t3) ≡ (s2, s0, s3, s1) mod m
    ((y p3 + p0) % m = (y p2 + p2) % m ∧
     (y p2 + p1) % m = (y p0 + p0) % m ∧
     (y p1 + p2) % m = (y p3 + p3) % m ∧
     (y p0 + p3) % m = (y p1 + p1) % m) := by
  have h1_neg : m ∣ -(a * v + u) := int_dvd_neg h1
  have h2_neg : m ∣ -(a * u - v) := int_dvd_neg h2
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · apply int_emod_eq_of_dvd_sub
    have : (a * (x0 + u + v) + c - x0) - (a * (x0 + u) + c - (x0 + u)) = a * v + u := by
      simp [Int.mul_add]; omega
    rw [this]; exact h1
  · apply int_emod_eq_of_dvd_sub
    have : (a * (x0 + v) + c - (x0 + u)) - (a * (x0 + u + v) + c - (x0 + u + v)) = -(a * u - v) := by
      simp [Int.mul_add]; omega
    rw [this]; exact h2_neg
  · apply int_emod_eq_of_dvd_sub
    have : (a * (x0 + u) + c - (x0 + v)) - (a * x0 + c - x0) = a * u - v := by
      simp [Int.mul_add]; omega
    rw [this]; exact h2
  · apply int_emod_eq_of_dvd_sub
    have : (a * x0 + c - (x0 + u + v)) - (a * (x0 + v) + c - (x0 + v)) = -(a * v + u) := by
      simp [Int.mul_add]; omega
    rw [this]; exact h1_neg
  · apply int_emod_eq_of_dvd_sub
    have : (a * (x0 + u + v) + c + x0) - (a * (x0 + v) + c + (x0 + v)) = a * u - v := by
      simp [Int.mul_add]; omega
    rw [this]; exact h2
  · apply int_emod_eq_of_dvd_sub
    have : (a * (x0 + v) + c + (x0 + u)) - (a * x0 + c + x0) = a * v + u := by
      simp [Int.mul_add]; omega
    rw [this]; exact h1
  · apply int_emod_eq_of_dvd_sub
    have : (a * (x0 + u) + c + (x0 + v)) - (a * (x0 + u + v) + c + (x0 + u + v)) = -(a * v + u) := by
      simp [Int.mul_add]; omega
    rw [this]; exact h1_neg
  · apply int_emod_eq_of_dvd_sub
    have : (a * x0 + c + (x0 + u + v)) - (a * (x0 + u) + c + (x0 + u)) = -(a * u - v) := by
      simp [Int.mul_add]; omega
    rw [this]; exact h2_neg

/-- Eisenstein double 3-cycle reflection on `y(x) = a * x + c` preserves the 6-element
difference and sum multisets mod `m` whenever `m ∣ a^2 - a + 1` and
`m ∣ (a + 1) * (S - 2 * x0) - 2 * u`.
`C1` maps `(p0, p1, p2) ↦ (y p1, y p2, y p0)`;
`C2` (the reflection under `x ↦ S - x`) maps `(q0, q1, q2) ↦ (y q2, y q0, y q1)`. -/
theorem eisenstein_six_swap_preserves_ds (m a c x0 u S : Int)
    (hω : m ∣ a * a - a + 1)
    (hS : m ∣ (a + 1) * (S - 2 * x0) - 2 * u) :
    let p0 := x0; let p1 := x0 + u; let p2 := x0 + u - a * u
    let q0 := S - p2; let q1 := S - p1; let q2 := S - p0
    let y (x : Int) := a * x + c
    -- Difference multiset matching: (e0,e1,e2,e3,e4,e5) ≡ (d2,d0,d1,d4,d5,d3) mod m
    ((y p1 - p0) % m = (y p2 - p2) % m ∧
     (y p2 - p1) % m = (y p0 - p0) % m ∧
     (y p0 - p2) % m = (y p1 - p1) % m ∧
     (y q2 - q0) % m = (y q1 - q1) % m ∧
     (y q0 - q1) % m = (y q2 - q2) % m ∧
     (y q1 - q2) % m = (y q0 - q0) % m) ∧
    -- Sum multiset matching: (t0,t1,t2,t3,t4,t5) ≡ (s3,s5,s4,s1,s0,s2) mod m
    ((y p1 + p0) % m = (y q0 + q0) % m ∧
     (y p2 + p1) % m = (y q2 + q2) % m ∧
     (y p0 + p2) % m = (y q1 + q1) % m ∧
     (y q2 + q0) % m = (y p1 + p1) % m ∧
     (y q0 + q1) % m = (y p0 + p0) % m ∧
     (y q1 + q2) % m = (y p2 + p2) % m) := by
  have hωu : m ∣ (a * a - a + 1) * u := int_dvd_mul_right hω u
  have hωu_neg : m ∣ -((a * a - a + 1) * u) := int_dvd_neg hωu
  have hS_neg : m ∣ -((a + 1) * (S - 2 * x0) - 2 * u) := int_dvd_neg hS
  have ha2u : a * (a * u) = a * a * u := (Int.mul_assoc a a u).symm
  have ha2x : a * (2 * x0) = 2 * (a * x0) := by
    rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  -- Diffs
  · apply int_emod_eq_of_dvd_sub
    have : (a * (x0 + u) + c - x0) - (a * (x0 + u - a * u) + c - (x0 + u - a * u)) =
        (a * a - a + 1) * u := by
      simp [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul, ha2u]; omega
    rw [this]; exact hωu
  · apply int_emod_eq_of_dvd_sub
    have : (a * (x0 + u - a * u) + c - (x0 + u)) - (a * x0 + c - x0) =
        -((a * a - a + 1) * u) := by
      simp [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul, ha2u]; omega
    rw [this]; exact hωu_neg
  · apply int_emod_eq_of_dvd_sub
    have : (a * x0 + c - (x0 + u - a * u)) - (a * (x0 + u) + c - (x0 + u)) = 0 := by
      simp [Int.mul_add]; omega
    rw [this]; exact int_dvd_zero m
  · apply int_emod_eq_of_dvd_sub
    have : (a * (S - x0) + c - (S - (x0 + u - a * u))) - (a * (S - (x0 + u)) + c - (S - (x0 + u))) = 0 := by
      simp [Int.mul_add, Int.mul_sub]; omega
    rw [this]; exact int_dvd_zero m
  · apply int_emod_eq_of_dvd_sub
    have : (a * (S - (x0 + u - a * u)) + c - (S - (x0 + u))) - (a * (S - x0) + c - (S - x0)) =
        (a * a - a + 1) * u := by
      simp [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul, ha2u]; omega
    rw [this]; exact hωu
  · apply int_emod_eq_of_dvd_sub
    have : (a * (S - (x0 + u)) + c - (S - x0)) - (a * (S - (x0 + u - a * u)) + c - (S - (x0 + u - a * u))) =
        -((a * a - a + 1) * u) := by
      simp [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul, ha2u]; omega
    rw [this]; exact hωu_neg
  -- Sums
  · apply int_emod_eq_of_dvd_sub
    have : (a * (x0 + u) + c + x0) - (a * (S - (x0 + u - a * u)) + c + (S - (x0 + u - a * u))) =
        -((a + 1) * (S - 2 * x0) - 2 * u) - (a * a - a + 1) * u := by
      simp [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul, ha2u, ha2x]; omega
    rw [this]; exact int_dvd_sub hS_neg hωu
  · apply int_emod_eq_of_dvd_sub
    have : (a * (x0 + u - a * u) + c + (x0 + u)) - (a * (S - x0) + c + (S - x0)) =
        -((a + 1) * (S - 2 * x0) - 2 * u) - (a * a - a + 1) * u := by
      simp [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul, ha2u, ha2x]; omega
    rw [this]; exact int_dvd_sub hS_neg hωu
  · apply int_emod_eq_of_dvd_sub
    have : (a * x0 + c + (x0 + u - a * u)) - (a * (S - (x0 + u)) + c + (S - (x0 + u))) =
        -((a + 1) * (S - 2 * x0) - 2 * u) := by
      simp [Int.mul_add, Int.mul_sub, Int.add_mul, ha2x]; omega
    rw [this]; exact hS_neg
  · apply int_emod_eq_of_dvd_sub
    have : (a * (S - x0) + c + (S - (x0 + u - a * u))) - (a * (x0 + u) + c + (x0 + u)) =
        (a + 1) * (S - 2 * x0) - 2 * u := by
      simp [Int.mul_add, Int.mul_sub, Int.add_mul, ha2x]; omega
    rw [this]; exact hS
  · apply int_emod_eq_of_dvd_sub
    have : (a * (S - (x0 + u - a * u)) + c + (S - (x0 + u))) - (a * x0 + c + x0) =
        ((a + 1) * (S - 2 * x0) - 2 * u) + (a * a - a + 1) * u := by
      simp [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul, ha2u, ha2x]; omega
    rw [this]; exact int_dvd_add hS hωu
  · apply int_emod_eq_of_dvd_sub
    have : (a * (S - (x0 + u)) + c + (S - x0)) - (a * (x0 + u - a * u) + c + (x0 + u - a * u)) =
        ((a + 1) * (S - 2 * x0) - 2 * u) + (a * a - a + 1) * u := by
      simp [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul, ha2u, ha2x]; omega
    rw [this]; exact int_dvd_add hS hωu

/-! ### Theorem C: Coset Shift Lifting & Family 3 Inner Path -/

/-- Coset-shifted linear map on `Z_k`: shifts the single coset `x ≡ r (mod d)` by `s`. -/
def gCoset (d k a r s x : Nat) : Nat :=
  if x % d == r % d then (a * x + s) % k else (a * x) % k

private theorem gcd_dvd_right_coprime {m d k : Nat}
    (hdk : d ∣ k) (hg : Nat.gcd m k = 1) : Nat.gcd m d = 1 := by
  have h1 : Nat.gcd m d ∣ m := Nat.gcd_dvd_left m d
  have h2 : Nat.gcd m d ∣ k := Nat.dvd_trans (Nat.gcd_dvd_right m d) hdk
  have h3 : Nat.gcd m d ∣ Nat.gcd m k := Nat.dvd_gcd h1 h2
  rw [hg] at h3
  exact Nat.eq_one_of_dvd_one h3

private theorem mul_mod_eq_implies_mod_eq_of_coprime {m n x y : Nat}
    (hcop : Nat.gcd m n = 1) (heq : (m * x) % n = (m * y) % n) : x % n = y % n := by
  have hcm : Nat.Coprime n m := by
    change Nat.gcd n m = 1
    rw [Nat.gcd_comm]
    exact hcop
  have hreduce : ∀ z, (m * (z % n)) % n = (m * z) % n := by
    intro z
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hxy : (m * (x % n)) % n = (m * (y % n)) % n := by
    rw [hreduce x, hreduce y, heq]
  have hn_pos : 0 < n ∨ n = 0 := by omega
  rcases hn_pos with hn | rfl
  · have dvd_of_le : ∀ {u v : Nat}, u ≤ v → v < n → (m * u) % n = (m * v) % n → u = v := by
      intro u v huv hv huv_eq
      have hdvd_mul : n ∣ m * (v - u) := by
        have hdiv_le : (m * u) / n ≤ (m * v) / n :=
          Nat.div_le_div_right (Nat.mul_le_mul_left m huv)
        refine ⟨(m * v) / n - (m * u) / n, ?_⟩
        have hmu := Nat.div_add_mod (m * u) n
        have hmv := Nat.div_add_mod (m * v) n
        rw [Nat.mul_sub, Nat.mul_sub]
        omega
      have hdvd : n ∣ v - u := hcm.dvd_of_dvd_mul_left hdvd_mul
      have hzero : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    have h1 := Nat.mod_lt x hn
    have h2 := Nat.mod_lt y hn
    by_cases hle : x % n ≤ y % n
    · exact dvd_of_le hle h2 hxy
    · exact (dvd_of_le (by omega) h1 hxy.symm).symm
  · have hm1 : m = 1 := by simpa [Nat.gcd_zero_right] using hcop
    subst hm1
    simpa using heq

private theorem gCoset_linear_bijection {d k m r s : Nat}
    (hdk : d ∣ k) (_hd1 : 1 < d) (_hdk_lt : d < k)
    (hr : r % d ≠ 0) (hds : d ∣ s) (hgm : Nat.gcd m k = 1) :
    let F (x : Nat) := (if x % d == r % d then (m * x + s) % k else (m * x) % k)
    (∀ x, 0 < x → x < k → 0 < F x ∧ F x < k) ∧
    (∀ x y, x < k → y < k → F x = F y → x = y) := by
  intro F
  have hgd : Nat.gcd m d = 1 := gcd_dvd_right_coprime hdk hgm
  have hF_mod_d : ∀ x, F x % d = (m * x) % d := by
    intro x
    dsimp only [F]
    split
    · rw [Nat.mod_mod_of_dvd _ hdk, Nat.add_mod, Nat.mod_eq_zero_of_dvd hds, Nat.add_zero, Nat.mod_mod]
    · exact Nat.mod_mod_of_dvd _ hdk
  constructor
  · intro x hx0 hxk
    have hlt : F x < k := by dsimp only [F]; split <;> exact Nat.mod_lt _ (by omega)
    refine ⟨Nat.pos_of_ne_zero ?_, hlt⟩
    intro hzero
    by_cases hbranch : (x % d == r % d) = true
    · have hx_d : x % d = r % d := eq_of_beq hbranch
      have hfd : F x % d = (m * x) % d := hF_mod_d x
      rw [hzero, Nat.zero_mod] at hfd
      have hmx_zero : (m * x) % d = (m * 0) % d := by simp [← hfd]
      have hxm := mul_mod_eq_implies_mod_eq_of_coprime hgd hmx_zero
      rw [Nat.zero_mod] at hxm
      exact hr (hx_d.symm.trans hxm)
    · dsimp only [F] at hzero
      simp only [hbranch, ↓reduceIte, Bool.false_eq_true] at hzero
      have heq0 : (m * x) % k = (m * 0) % k := by simp [hzero]
      have hxm := mul_mod_eq_implies_mod_eq_of_coprime hgm heq0
      rw [Nat.mod_eq_of_lt hxk, Nat.zero_mod] at hxm
      omega
  · intro x y hxk hyk heq
    have hfd : (m * x) % d = (m * y) % d := by
      rw [← hF_mod_d x, ← hF_mod_d y, heq]
    have hxd_eq_yd : x % d = y % d := mul_mod_eq_implies_mod_eq_of_coprime hgd hfd
    dsimp only [F] at heq
    by_cases hb : (x % d == r % d) = true
    · have hb' : (y % d == r % d) = true := by rwa [← hxd_eq_yd]
      simp only [hb, hb', ↓reduceIte] at heq
      have hcancel : (m * x) % k = (m * y) % k := by
        have h1 : ((m * x + s) % k + (k - s % k)) % k = ((m * y + s) % k + (k - s % k)) % k := by
          rw [heq]
        have hsimp : ∀ w, ((w + s) % k + (k - s % k)) % k = w % k := by
          intro w
          have hsl : s % k < k := Nat.mod_lt s (by omega)
          have hsum : (s + (k - s % k)) % k = 0 := by
            rw [Nat.add_mod]
            by_cases hs0 : s % k = 0
            · rw [hs0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
            · rw [Nat.mod_eq_of_lt (by omega : k - s % k < k)]
              have : s % k + (k - s % k) = k := by omega
              rw [this, Nat.mod_self]
          calc ((w + s) % k + (k - s % k)) % k
              = (w + s + (k - s % k)) % k := Nat.mod_add_mod _ _ _
            _ = (w + (s + (k - s % k))) % k := by rw [Nat.add_assoc]
            _ = (w % k + (s + (k - s % k)) % k) % k := Nat.add_mod _ _ _
            _ = (w % k + 0) % k := by rw [hsum]
            _ = w % k := by rw [Nat.add_zero, Nat.mod_mod]
        rw [hsimp (m * x), hsimp (m * y)] at h1
        exact h1
      have hxm := mul_mod_eq_implies_mod_eq_of_coprime hgm hcancel
      rwa [Nat.mod_eq_of_lt hxk, Nat.mod_eq_of_lt hyk] at hxm
    · have hb' : (y % d == r % d) = false := by
        rw [← hxd_eq_yd]; exact Bool.eq_false_of_ne_true hb
      simp only [hb, hb', ↓reduceIte, Bool.false_eq_true] at heq
      have hxm := mul_mod_eq_implies_mod_eq_of_coprime hgm heq
      rwa [Nat.mod_eq_of_lt hxk, Nat.mod_eq_of_lt hyk] at hxm

/-- Coset shift lifting preserves strong complete mapping properties on `{x < k | x ≠ 0}`. -/
theorem coset_shift_preserves_scm {d k a r s : Nat}
    (hdk : d ∣ k) (hd1 : 1 < d) (hdk_lt : d < k)
    (hr : r % d ≠ 0) (hds : d ∣ s) (ha : 1 ≤ a)
    (hg : Nat.gcd a k = 1) (hgm : Nat.gcd (a - 1) k = 1) (hgp : Nat.gcd (a + 1) k = 1) :
    let g := gCoset d k a r s
    let diff (x : Nat) := (g x + k - x) % k
    let sum (x : Nat) := (g x + x) % k
    (∀ x, 0 < x → x < k → 0 < g x ∧ g x < k) ∧
    (∀ x y, 0 < x → x < k → 0 < y → y < k → g x = g y → x = y) ∧
    (∀ x, 0 < x → x < k → diff x ≠ 0) ∧
    (∀ x y, 0 < x → x < k → 0 < y → y < k → diff x = diff y → x = y) ∧
    (∀ x, 0 < x → x < k → sum x ≠ 0) ∧
    (∀ x y, 0 < x → x < k → 0 < y → y < k → sum x = sum y → x = y) := by
  have hg_bij := gCoset_linear_bijection hdk hd1 hdk_lt hr hds hg
  have hdiff_bij := gCoset_linear_bijection hdk hd1 hdk_lt hr hds hgm
  have hsum_bij := gCoset_linear_bijection hdk hd1 hdk_lt hr hds hgp
  have hdiff_eq : ∀ x, x < k →
      (gCoset d k a r s x + k - x) % k =
      (if x % d == r % d then ((a - 1) * x + s) % k else ((a - 1) * x) % k) := by
    intro x hx
    unfold gCoset
    have hge : a * x ≥ x := by
      have := Nat.mul_le_mul_right x ha
      rwa [Nat.one_mul] at this
    have hsub : a * x - x = (a - 1) * x := by rw [Nat.sub_mul, Nat.one_mul]
    split
    · calc ((a * x + s) % k + k - x) % k
          = ((a * x + s) % k + (k - x)) % k := by congr 1; omega
        _ = (a * x + s + (k - x)) % k := Nat.mod_add_mod _ _ _
        _ = ((a * x - x + s) + k) % k := by congr 1; omega
        _ = (a * x - x + s) % k := Nat.add_mod_right _ _
        _ = ((a - 1) * x + s) % k := by rw [hsub]
    · calc ((a * x) % k + k - x) % k
          = ((a * x) % k + (k - x)) % k := by congr 1; omega
        _ = (a * x + (k - x)) % k := Nat.mod_add_mod _ _ _
        _ = ((a * x - x) + k) % k := by congr 1; omega
        _ = (a * x - x) % k := Nat.add_mod_right _ _
        _ = ((a - 1) * x) % k := by rw [hsub]
  have hsum_eq : ∀ x,
      (gCoset d k a r s x + x) % k =
      (if x % d == r % d then ((a + 1) * x + s) % k else ((a + 1) * x) % k) := by
    intro x
    unfold gCoset
    split
    · rw [Nat.mod_add_mod]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
    · rw [Nat.mod_add_mod]; congr 1; rw [Nat.add_mul, Nat.one_mul]
  dsimp only
  refine ⟨hg_bij.1, fun _ _ _ hx _ hy heq => hg_bij.2 _ _ hx hy heq, ?_, ?_, ?_, ?_⟩
  · intro x hx0 hxk
    rw [hdiff_eq x hxk]
    exact Nat.ne_of_gt (hdiff_bij.1 x hx0 hxk).1
  · intro x y _ hxk _ hyk heq
    rw [hdiff_eq x hxk, hdiff_eq y hyk] at heq
    exact hdiff_bij.2 x y hxk hyk heq
  · intro x hx0 hxk
    rw [hsum_eq x]
    exact Nat.ne_of_gt (hsum_bij.1 x hx0 hxk).1
  · intro x y _ hxk _ hyk heq
    rw [hsum_eq x, hsum_eq y] at heq
    exact hsum_bij.2 x y hxk hyk heq

/-- Family 3 inner path theorem: for any `p ≥ 1` and left-inverse pair `Q, Qinv` on `x < p`,
defining `f(x) = Q((x+1)%p)`, `g(x) = Q(x)`, and `fInv(y) = (Qinv(y)+p-1)%p`, we have
`fInv(g(x)) = (x + p - 1) % p`, and iterating `fInv ∘ g` `t` times from `p - 1` (for `t < p`)
visits `p - 1 - t`, reaching `0` after `p - 1` steps. -/
theorem fam3_inner_path_is_pred {p : Nat} (hp : p ≥ 1) (Q Qinv : Nat → Nat)
    (hinv : ∀ x, x < p → Qinv (Q x) = x) :
    let g (x : Nat) := Q x
    let fInv (y : Nat) := (Qinv y + p - 1) % p
    let step (x : Nat) := fInv (g x)
    (∀ x, x < p → step x = (x + p - 1) % p) ∧
    (∀ t, t < p → Nat.rec (p - 1) (fun _ acc => step acc) t = p - 1 - t) ∧
    Nat.rec (p - 1) (fun _ acc => step acc) (p - 1) = 0 := by
  intro g fInv step
  have hstep : ∀ x, x < p → step x = (x + p - 1) % p := by
    intro x hx
    dsimp only [step, fInv, g]
    rw [hinv x hx]
  have hiter : ∀ t, t < p → Nat.rec (p - 1) (fun _ acc => step acc) t = p - 1 - t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only
      rw [ih (by omega), hstep (p - 1 - t) (by omega)]
      have : p - 1 - t + p - 1 = (p - 1 - (t + 1)) + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hstep, hiter, ?_⟩
  have h := hiter (p - 1) (by omega)
  omega

end AbTerrace
