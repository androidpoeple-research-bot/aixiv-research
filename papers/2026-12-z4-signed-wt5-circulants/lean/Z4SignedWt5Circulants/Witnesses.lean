import Z4SignedWt5Circulants.Spec

namespace Z4SignedWt5Circulants

/-- Lifting a signed circulant support by scaling all positions by `m`. -/
def liftSupport (m : Nat) (L : List (Nat × Int)) : List (Nat × Int) :=
  L.map fun p => (p.1 * m, p.2)

theorem sumInt_map (L : List α) (g : α → β) (f : β → Int) :
    sumInt (L.map g) f = sumInt L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [sumInt_cons, ih]

theorem cdiff_mul_right (n0 m a b : Nat) (hm : 1 ≤ m) (ha : a < n0) (hb : b < n0) :
    cdiff (n0 * m) (a * m) (b * m) = cdiff n0 a b * m := by
  have ha' : a * m < n0 * m := Nat.mul_lt_mul_of_pos_right ha (by omega)
  have hb' : b * m < n0 * m := Nat.mul_lt_mul_of_pos_right hb (by omega)
  rw [cdiff_eq_if (n0 * m) (a * m) (b * m) ha' hb', cdiff_eq_if n0 a b ha hb]
  by_cases hba : b ≤ a
  · have hba' : b * m ≤ a * m := Nat.mul_le_mul_right m hba
    simp only [hba, hba', ↓reduceIte, Nat.sub_mul]
  · have hba' : ¬ (b * m ≤ a * m) := by
      intro hc; exact hba (Nat.le_of_mul_le_mul_right hc (by omega))
    simp only [hba, hba', ↓reduceIte, Nat.sub_mul, Nat.add_mul]

theorem nodup_map_mul {xs : List Nat} {m : Nat} (hm : 1 ≤ m) (hnd : xs.Nodup) :
    (xs.map (· * m)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd.2⟩
    rintro ⟨y, hy, heq⟩
    have hxy : y = x := Nat.eq_of_mul_eq_mul_right (by omega) heq
    exact hnd.1 (hxy ▸ hy)

/-- Universal lifting theorem: if `L` is signed orthogonal of order `n0`, then
    scaling all residues by `m ≥ 1` yields a signed orthogonal circulant of order `n0 * m`. -/
theorem signedOrth_lift (n0 m : Nat) (hm : 1 ≤ m) (L : List (Nat × Int))
    (ho : SignedOrth n0 L) :
    SignedOrth (n0 * m) (liftSupport m L) ∧ (liftSupport m L).length = L.length := by
  refine ⟨⟨⟨Nat.mul_pos ho.hn (by omega), ?_, ?_, ?_⟩, ?_, ?_⟩, List.length_map ..⟩
  · intro p hp
    simp only [liftSupport, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact Nat.mul_lt_mul_of_pos_right (ho.bound q hq) (by omega)
  · have hmap : (liftSupport m L).map Prod.fst = (L.map Prod.fst).map (· * m) := by
      unfold liftSupport; simp [List.map_map]
    rw [hmap]
    exact nodup_map_mul hm ho.nodup
  · intro p hp
    simp only [liftSupport, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact ho.unit q hq
  · unfold autocorr liftSupport
    rw [sumInt_map]
    have h1 : ∀ p ∈ L,
        sumInt (L.map fun q => (q.1 * m, q.2))
          (fun q => if cdiff (n0 * m) (p.1 * m) q.1 = 0 then p.2 * q.2 else 0) =
        sumInt L (fun q => if cdiff n0 p.1 q.1 = 0 then p.2 * q.2 else 0) := by
      intro p hp
      rw [sumInt_map]
      apply sumInt_congr
      intro q hq
      rw [cdiff_mul_right n0 m p.1 q.1 hm (ho.bound p hp) (ho.bound q hq)]
      have hiff : cdiff n0 p.1 q.1 * m = 0 ↔ cdiff n0 p.1 q.1 = 0 := by
        constructor
        · intro hc
          rcases Nat.mul_eq_zero.mp hc with h | h
          · exact h
          · omega
        · intro hc; simp [hc]
      by_cases h0 : cdiff n0 p.1 q.1 = 0
      · simp [h0]
      · have h0' : cdiff n0 p.1 q.1 * m ≠ 0 := fun hc => h0 (hiff.mp hc)
        simp [h0, h0']
    rw [sumInt_congr h1]
    exact ho.c0_mod4
  · intro d hd1 hdn
    by_cases hdiv : d % m = 0
    · let d0 := d / m
      have hd_eq : d = d0 * m := by
        have h1 : m * (d / m) + d % m = d := Nat.div_add_mod d m
        rw [hdiv, Nat.add_zero, Nat.mul_comm] at h1
        exact h1.symm
      have hd0_pos : 1 ≤ d0 := by
        cases h0 : d0 with
        | zero => rw [h0, Nat.zero_mul] at hd_eq; omega
        | succ _ => omega
      have hd0_lt : d0 < n0 := by
        exact Nat.lt_of_mul_lt_mul_right (a := m) (by rw [← hd_eq]; exact hdn)
      unfold autocorr liftSupport
      rw [sumInt_map]
      have h1 : ∀ p ∈ L,
          sumInt (L.map fun q => (q.1 * m, q.2))
            (fun q => if cdiff (n0 * m) (p.1 * m) q.1 = d then p.2 * q.2 else 0) =
          sumInt L (fun q => if cdiff n0 p.1 q.1 = d0 then p.2 * q.2 else 0) := by
        intro p hp
        rw [sumInt_map]
        apply sumInt_congr
        intro q hq
        rw [cdiff_mul_right n0 m p.1 q.1 hm (ho.bound p hp) (ho.bound q hq), hd_eq]
        have hiff : cdiff n0 p.1 q.1 * m = d0 * m ↔ cdiff n0 p.1 q.1 = d0 :=
          ⟨fun hc => Nat.eq_of_mul_eq_mul_right (by omega) hc, fun hc => by rw [hc]⟩
        by_cases h0 : cdiff n0 p.1 q.1 = d0
        · simp [h0]
        · have h0' : cdiff n0 p.1 q.1 * m ≠ d0 * m := fun hc => h0 (hiff.mp hc)
          simp [h0, h0']
      rw [sumInt_congr h1]
      exact ho.cd_mod4 d0 hd0_pos hd0_lt
    · unfold autocorr liftSupport
      rw [sumInt_map]
      have hzero : ∀ p ∈ L,
          sumInt (L.map fun q => (q.1 * m, q.2))
            (fun q => if cdiff (n0 * m) (p.1 * m) q.1 = d then p.2 * q.2 else 0) = 0 := by
        intro p hp
        rw [sumInt_map]
        have hcongr : sumInt L (fun x => if cdiff (n0 * m) (p.1 * m) (x.1 * m) = d then p.2 * x.2 else 0) =
            sumInt L (fun _ => 0) := by
          apply sumInt_congr
          intro q hq
          rw [cdiff_mul_right n0 m p.1 q.1 hm (ho.bound p hp) (ho.bound q hq)]
          have hne : cdiff n0 p.1 q.1 * m ≠ d := by
            intro hc
            have : d % m = 0 := by rw [← hc, Nat.mul_mod_left]
            exact hdiv this
          simp [hne]
        rw [hcongr, sumInt_zero]
      rw [sumInt_congr hzero, sumInt_zero]
      simp

def base6 : List (Nat × Int) := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)]
def base8 : List (Nat × Int) := [(0, 1), (1, 1), (2, -1), (4, 1), (6, -1)]

theorem witness_base6 : SignedOrth 6 base6 := by
  refine ⟨⟨by decide, ?_, by decide, ?_⟩, by decide, ?_⟩
  · intro p hp
    simp only [base6, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    simp only [base6, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro d hd1 hdn
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

theorem witness_base8 : SignedOrth 8 base8 := by
  refine ⟨⟨by decide, ?_, by decide, ?_⟩, by decide, ?_⟩
  · intro p hp
    simp only [base8, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    simp only [base8, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro d hd1 hdn
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Explicit witness family for `n = 6*m` (`m ≥ 1`). -/
theorem witness_6m (m : Nat) (hm : 1 ≤ m) :
    SignedOrth (6 * m) (liftSupport m base6) ∧ (liftSupport m base6).length = 5 :=
  signedOrth_lift 6 m hm base6 witness_base6

/-- Explicit witness family for `n = 8*m` (`m ≥ 1`). -/
theorem witness_8m (m : Nat) (hm : 1 ≤ m) :
    SignedOrth (8 * m) (liftSupport m base8) ∧ (liftSupport m base8).length = 5 :=
  signedOrth_lift 8 m hm base8 witness_base8

end Z4SignedWt5Circulants
