import Z4SignedWt5Circulants.Spec
import Z4SignedWt5Circulants.Mod8
import Z4SignedWt5Circulants.Witnesses

namespace Z4SignedWt5Circulants

/-- Cyclic shift of all positions by `k` modulo `n`. -/
def shiftSupport (n k : Nat) (L : List (Nat × Int)) : List (Nat × Int) :=
  L.map fun p => ((p.1 + k) % n, p.2)

/-- Scaling all signs by `s ∈ {1, -1}`. -/
def scaleSigns (s : Int) (L : List (Nat × Int)) : List (Nat × Int) :=
  L.map fun p => (p.1, s * p.2)

theorem cdiff_shift (n k a b : Nat) (hn : 0 < n) (ha : a < n) (hb : b < n) (hk : k < n) :
    cdiff n ((a + k) % n) ((b + k) % n) = cdiff n a b := by
  have ha' : (a + k) % n < n := Nat.mod_lt _ hn
  have hb' : (b + k) % n < n := Nat.mod_lt _ hn
  rw [cdiff_eq_if n _ _ ha' hb', cdiff_eq_if n a b ha hb,
      mod_lt_two_mul (x := a + k) (by omega), mod_lt_two_mul (x := b + k) (by omega)]
  split <;> split <;> split <;> split <;> omega

theorem nodup_shift {n k : Nat} {xs : List Nat} (hk : k < n)
    (hb : ∀ x ∈ xs, x < n) (hnd : xs.Nodup) :
    (xs.map fun x => (x + k) % n).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih (fun y hy => hb y (List.mem_cons_of_mem _ hy)) hnd.2⟩
    rintro ⟨y, hy, heq⟩
    have hx := hb x (List.mem_cons_self ..)
    have hy' := hb y (List.mem_cons_of_mem _ hy)
    rw [mod_lt_two_mul (x := y + k) (by omega), mod_lt_two_mul (x := x + k) (by omega)] at heq
    have hxy : y = x := by
      split at heq <;> split at heq <;> omega
    exact hnd.1 (hxy ▸ hy)

theorem signedOrth_shift (n k : Nat) (hk : k < n) (L : List (Nat × Int)) (ho : SignedOrth n L) :
    SignedOrth n (shiftSupport n k L) := by
  have hauto : ∀ d, autocorr n (shiftSupport n k L) d = autocorr n L d := by
    intro d
    unfold autocorr shiftSupport
    rw [sumInt_map]
    apply sumInt_congr
    intro p hp
    rw [sumInt_map]
    apply sumInt_congr
    intro q hq
    rw [cdiff_shift n k p.1 q.1 ho.hn (ho.bound p hp) (ho.bound q hq) hk]
  refine ⟨⟨ho.hn, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    simp only [shiftSupport, List.mem_map] at hp
    rcases hp with ⟨q, _, rfl⟩
    exact Nat.mod_lt _ ho.hn
  · have hmap : (shiftSupport n k L).map Prod.fst = (L.map Prod.fst).map (fun x => (x + k) % n) := by
      unfold shiftSupport; simp [List.map_map]
    rw [hmap]
    exact nodup_shift hk (fun x hx => by
      simp only [List.mem_map] at hx; rcases hx with ⟨p, hp, rfl⟩; exact ho.bound p hp) ho.nodup
  · intro p hp
    simp only [shiftSupport, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact ho.unit q hq
  · rw [hauto 0]; exact ho.c0_mod4
  · intro d hd1 hdn; rw [hauto d]; exact ho.cd_mod4 d hd1 hdn

theorem signedOrth_scale (n : Nat) (s : Int) (hs : s = 1 ∨ s = -1) (L : List (Nat × Int))
    (ho : SignedOrth n L) : SignedOrth n (scaleSigns s L) := by
  have hauto : ∀ d, autocorr n (scaleSigns s L) d = autocorr n L d := by
    intro d
    unfold autocorr scaleSigns
    rw [sumInt_map]
    apply sumInt_congr
    intro p _
    rw [sumInt_map]
    apply sumInt_congr
    intro q _
    have hmul : (s * p.2) * (s * q.2) = p.2 * q.2 := by
      rcases hs with rfl | rfl
      · simp
      · simp [Int.neg_mul, Int.mul_neg]
    simp [hmul]
  refine ⟨⟨ho.hn, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    simp only [scaleSigns, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact ho.bound q hq
  · have hmap : (scaleSigns s L).map Prod.fst = L.map Prod.fst := by
      unfold scaleSigns; simp [List.map_map]
    rw [hmap]; exact ho.nodup
  · intro p hp
    simp only [scaleSigns, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    rcases hs with rfl | rfl <;> rcases ho.unit q hq with h | h <;> simp [h]
  · rw [hauto 0]; exact ho.c0_mod4
  · intro d hd1 hdn; rw [hauto d]; exact ho.cd_mod4 d hd1 hdn

/-- Explicit 5-element autocorrelation helper. -/
def auto5 (n : Nat) (p0 p1 p2 p3 p4 : Nat × Int) (d : Nat) : Int :=
  autocorr n [p0, p1, p2, p3, p4] d

theorem auto5_perm_eq (n : Nat) (L1 L2 : List (Nat × Int))
    (hperm : L1.Perm L2) :
    ∀ d, autocorr n L1 d = autocorr n L2 d := by
  intro d
  have hsum : ∀ (f : Nat × Int → Int), sumInt L1 f = sumInt L2 f := by
    intro f
    induction hperm with
    | nil => rfl
    | cons x _ ih => simp [sumInt_cons, ih]
    | swap x y l => simp [sumInt_cons]; omega
    | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2
  unfold autocorr
  rw [hsum]
  apply sumInt_congr
  intro p _
  exact hsum _

theorem signedOrth_perm (n : Nat) (L1 L2 : List (Nat × Int))
    (hperm : L1.Perm L2) (ho : SignedOrth n L1) : SignedOrth n L2 := by
  have hauto := auto5_perm_eq n L1 L2 hperm
  refine ⟨⟨ho.hn, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp; exact ho.bound p (hperm.mem_iff.mpr hp)
  · exact (List.Perm.nodup_iff (hperm.map Prod.fst)).mp ho.nodup
  · intro p hp; exact ho.unit p (hperm.mem_iff.mpr hp)
  · rw [← hauto 0]; exact ho.c0_mod4
  · intro d hd1 hdn; rw [← hauto d]; exact ho.cd_mod4 d hd1 hdn

private theorem sumInt_five {α : Type} (a b c d e : α) (f : α → Int) :
    sumInt [a, b, c, d, e] f = f a + (f b + (f c + (f d + (f e + 0)))) := rfl

/-- Key Case A + Case B core theorem on the normalized antipodal configuration
    `L = [(0, 1), (m, σ), (b, τ), (b+m, σ*τ), (z, η)]` with `0 < b < m`. -/
theorem normalized_wt5_implies_6_or_8 (m b z : Nat) (σ τ η : Int)
    (hm : 1 ≤ m) (hb1 : 0 < b) (hbm : b < m) (hz : z < 2 * m)
    (hz0 : z ≠ 0) (hzm : z ≠ m) (hzb : z ≠ b) (hzbm : z ≠ b + m)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (hη : η = 1 ∨ η = -1)
    (ho : SignedOrth (2 * m) [(0, 1), (m, σ), (b, τ), (b + m, σ * τ), (z, η)]) :
    6 ∣ (2 * m) ∨ 8 ∣ (2 * m) := by
  by_cases hA : 2 * b = m
  · -- Case A: `2*b = m`, so `n = 4*b`. Evaluate `autocorr (2*m) L z % 4 = 0`.
    right
    by_cases hbz : cdiff (2 * m) b z = z
    · rw [cdiff_eq_if (2 * m) b z (by omega) (by omega)] at hbz
      have h2b : 2 ∣ b := by
        split at hbz
        · exact ⟨z, by omega⟩
        · exact ⟨z - 2 * b, by omega⟩
      rcases h2b with ⟨k, rfl⟩
      exact ⟨k, by omega⟩
    · by_cases hbmz : cdiff (2 * m) (b + m) z = z
      · rw [cdiff_eq_if (2 * m) (b + m) z (by omega) (by omega)] at hbmz
        have h2b : 2 ∣ b := by
          split at hbmz
          · exact ⟨z - b, by omega⟩
          · exact ⟨z - 3 * b, by omega⟩
        rcases h2b with ⟨k, rfl⟩
        exact ⟨k, by omega⟩
      · have hcz := ho.cd_mod4 z (by omega) hz
        have hterm0 : ∀ x y : Nat, x < 2 * m → y < 2 * m →
            (if y ≤ x then x - y else x + 2 * m - y) ≠ z →
            ∀ v : Int, (if cdiff (2 * m) x y = z then v else 0) = 0 := by
          intro x y hx hy hne v
          rw [cdiff_eq_if (2 * m) x y hx hy]
          simp [hne]
        have hrow0 : sumInt [(0, (1 : Int)), (m, σ), (b, τ), (b + m, σ * τ), (z, η)]
            (fun q => if cdiff (2 * m) 0 q.1 = z then 1 * q.2 else 0) = 0 := by
          simp only [sumInt, List.foldr,
            hterm0 0 0 (by omega) (by omega) (by split <;> omega),
            hterm0 0 m (by omega) (by omega) (by split <;> omega),
            hterm0 0 b (by omega) (by omega) (by split <;> omega),
            hterm0 0 (b + m) (by omega) (by omega) (by split <;> omega),
            hterm0 0 z (by omega) (by omega) (by split <;> omega)]
          rfl
        have hrow1 : sumInt [(0, (1 : Int)), (m, σ), (b, τ), (b + m, σ * τ), (z, η)]
            (fun q => if cdiff (2 * m) m q.1 = z then σ * q.2 else 0) = 0 := by
          simp only [sumInt, List.foldr,
            hterm0 m 0 (by omega) (by omega) (by split <;> omega),
            hterm0 m m (by omega) (by omega) (by split <;> omega),
            hterm0 m b (by omega) (by omega) (by split <;> omega),
            hterm0 m (b + m) (by omega) (by omega) (by split <;> omega),
            hterm0 m z (by omega) (by omega) (by split <;> omega)]
          rfl
        have hrow2 : sumInt [(0, (1 : Int)), (m, σ), (b, τ), (b + m, σ * τ), (z, η)]
            (fun q => if cdiff (2 * m) b q.1 = z then τ * q.2 else 0) = 0 := by
          simp only [sumInt, List.foldr,
            hterm0 b 0 (by omega) (by omega) (by split <;> omega),
            hterm0 b m (by omega) (by omega) (by split <;> omega),
            hterm0 b b (by omega) (by omega) (by split <;> omega),
            hterm0 b (b + m) (by omega) (by omega) (by split <;> omega),
            hbz, ↓reduceIte]
          rfl
        have hrow3 : sumInt [(0, (1 : Int)), (m, σ), (b, τ), (b + m, σ * τ), (z, η)]
            (fun q => if cdiff (2 * m) (b + m) q.1 = z then (σ * τ) * q.2 else 0) = 0 := by
          simp only [sumInt, List.foldr,
            hterm0 (b + m) 0 (by omega) (by omega) (by split <;> omega),
            hterm0 (b + m) m (by omega) (by omega) (by split <;> omega),
            hterm0 (b + m) b (by omega) (by omega) (by split <;> omega),
            hterm0 (b + m) (b + m) (by omega) (by omega) (by split <;> omega),
            hbmz, ↓reduceIte]
          rfl
        have hcz0 : cdiff (2 * m) z 0 = z := by
          rw [cdiff_eq_if (2 * m) z 0 (by omega) (by omega)]; split <;> omega
        have hrow4 : sumInt [(0, (1 : Int)), (m, σ), (b, τ), (b + m, σ * τ), (z, η)]
            (fun q => if cdiff (2 * m) z q.1 = z then η * q.2 else 0) = η := by
          simp only [sumInt, List.foldr, hcz0, ↓reduceIte,
            hterm0 z m (by omega) (by omega) (by split <;> omega),
            hterm0 z b (by omega) (by omega) (by split <;> omega),
            hterm0 z (b + m) (by omega) (by omega) (by split <;> omega),
            hterm0 z z (by omega) (by omega) (by split <;> omega)]
          omega
        have htot : autocorr (2 * m) [(0, 1), (m, σ), (b, τ), (b + m, σ * τ), (z, η)] z = η := by
          unfold autocorr
          rw [sumInt_five]
          dsimp only
          rw [hrow0, hrow1, hrow2, hrow3, hrow4]
          omega
        rw [htot] at hcz
        rcases hη with rfl | rfl <;> omega
  · -- Case B: `2*b ≠ m`. All 4 residues `d1=b, d2=b+m, d3=2*m-b, d4=m-b` are pairwise distinct.
    left
    let d1 := b
    let d2 := b + m
    let d3 := 2 * m - b
    let d4 := m - b
    -- Helper: count how many of the 8 `z`-involving pairs hit `d`.
    let hzCount (d : Nat) : Nat :=
      (if cdiff (2 * m) z 0 = d then 1 else 0) +
      (if cdiff (2 * m) z m = d then 1 else 0) +
      (if cdiff (2 * m) z b = d then 1 else 0) +
      (if cdiff (2 * m) z (b + m) = d then 1 else 0) +
      (if cdiff (2 * m) 0 z = d then 1 else 0) +
      (if cdiff (2 * m) m z = d then 1 else 0) +
      (if cdiff (2 * m) b z = d then 1 else 0) +
      (if cdiff (2 * m) (b + m) z = d then 1 else 0)
    -- Show that for each `d ∈ {d1, d2, d3, d4}`, `hzCount d ≥ 2`.
    have hge2 : ∀ d, (d = d1 ∨ d = d2 ∨ d = d3 ∨ d = d4) → 2 ≤ hzCount d := by
      intro d hd
      have hd1 : 1 ≤ d := by rcases hd with rfl | rfl | rfl | rfl <;> omega
      have hdn : d < 2 * m := by rcases hd with rfl | rfl | rfl | rfl <;> omega
      have hcd := ho.cd_mod4 d hd1 hdn
      have heval : ∀ x y r : Nat, x < 2 * m → y < 2 * m →
          (if y ≤ x then x - y else x + 2 * m - y) = r → cdiff (2 * m) x y = r := by
        intro x y r hx hy hr; rw [cdiff_eq_if (2 * m) x y hx hy]; exact hr
      have hcd_eq : autocorr (2 * m) [(0, 1), (m, σ), (b, τ), (b + m, σ * τ), (z, η)] d =
          ((if d3 = d then 1 * τ else 0) + (if d4 = d then 1 * (σ * τ) else 0) +
           (if d4 = d then σ * τ else 0) + (if d3 = d then σ * (σ * τ) else 0) +
           (if d1 = d then τ * 1 else 0) + (if d2 = d then τ * σ else 0) +
           (if d2 = d then σ * τ * 1 else 0) + (if d1 = d then σ * τ * σ else 0)) +
          (if cdiff (2 * m) z 0 = d then η * 1 else 0) +
          (if cdiff (2 * m) z m = d then η * σ else 0) +
          (if cdiff (2 * m) z b = d then η * τ else 0) +
          (if cdiff (2 * m) z (b + m) = d then η * (σ * τ) else 0) +
          (if cdiff (2 * m) 0 z = d then 1 * η else 0) +
          (if cdiff (2 * m) m z = d then σ * η else 0) +
          (if cdiff (2 * m) b z = d then τ * η else 0) +
          (if cdiff (2 * m) (b + m) z = d then σ * τ * η else 0) := by
        unfold autocorr sumInt
        simp only [List.foldr,
          heval 0 0 0 (by omega) (by omega) (by split <;> omega),
          heval 0 m m (by omega) (by omega) (by split <;> omega),
          heval 0 b d3 (by omega) (by omega) (by split <;> omega),
          heval 0 (b + m) d4 (by omega) (by omega) (by split <;> omega),
          heval m 0 m (by omega) (by omega) (by split <;> omega),
          heval m m 0 (by omega) (by omega) (by split <;> omega),
          heval m b d4 (by omega) (by omega) (by split <;> omega),
          heval m (b + m) d3 (by omega) (by omega) (by split <;> omega),
          heval b 0 d1 (by omega) (by omega) (by split <;> omega),
          heval b m d2 (by omega) (by omega) (by split <;> omega),
          heval b b 0 (by omega) (by omega) (by split <;> omega),
          heval b (b + m) m (by omega) (by omega) (by split <;> omega),
          heval (b + m) 0 d2 (by omega) (by omega) (by split <;> omega),
          heval (b + m) m d1 (by omega) (by omega) (by split <;> omega),
          heval (b + m) b m (by omega) (by omega) (by split <;> omega),
          heval (b + m) (b + m) 0 (by omega) (by omega) (by split <;> omega),
          heval z z 0 (by omega) (by omega) (by split <;> omega),
          show ¬(0 = d) by omega, show ¬(m = d) by omega, ↓reduceIte]
        omega
      rw [hcd_eq] at hcd
      -- The 4 cross-differences contribute `±2 (mod 4)` to `d`:
      -- Let `zsum` be the sum of the 8 `z`-involving terms.
      -- Since each term is `0` or `±1`, if `hzCount d ≤ 1`, then `|zsum| ≤ 1`,
      -- so `±2 + zsum` cannot be `≡ 0 (mod 4)`!
      have hbound : ∀ (p1 p2 p3 p4 p5 p6 p7 p8 : Prop) [Decidable p1] [Decidable p2]
          [Decidable p3] [Decidable p4] [Decidable p5] [Decidable p6] [Decidable p7] [Decidable p8]
          (v1 v2 v3 v4 v5 v6 v7 v8 base : Int),
          (v1 = 1 ∨ v1 = -1) → (v2 = 1 ∨ v2 = -1) → (v3 = 1 ∨ v3 = -1) → (v4 = 1 ∨ v4 = -1) →
          (v5 = 1 ∨ v5 = -1) → (v6 = 1 ∨ v6 = -1) → (v7 = 1 ∨ v7 = -1) → (v8 = 1 ∨ v8 = -1) →
          base % 4 = 2 →
          (base + (if p1 then v1 else 0) + (if p2 then v2 else 0) + (if p3 then v3 else 0) +
           (if p4 then v4 else 0) + (if p5 then v5 else 0) + (if p6 then v6 else 0) +
           (if p7 then v7 else 0) + (if p8 then v8 else 0)) % 4 = 0 →
          2 ≤ (if p1 then 1 else 0) + (if p2 then 1 else 0) + (if p3 then 1 else 0) +
              (if p4 then 1 else 0) + (if p5 then 1 else 0) + (if p6 then 1 else 0) +
              (if p7 then 1 else 0) + (if p8 then 1 else 0) := by
        intro p1 p2 p3 p4 p5 p6 p7 p8 _ _ _ _ _ _ _ _ v1 v2 v3 v4 v5 v6 v7 v8 base
          h1 h2 h3 h4 h5 h6 h7 h8 hbase htot
        have habs : ∀ (p : Prop) [Decidable p] (v : Int), (v = 1 ∨ v = -1) →
            -((if p then 1 else 0 : Nat) : Int) ≤ (if p then v else 0) ∧
            (if p then v else 0) ≤ ((if p then 1 else 0 : Nat) : Int) := by
          intro p _ v hv; split <;> rcases hv with rfl | rfl <;> omega
        have ⟨a1, b1⟩ := habs p1 v1 h1; have ⟨a2, b2⟩ := habs p2 v2 h2
        have ⟨a3, b3⟩ := habs p3 v3 h3; have ⟨a4, b4⟩ := habs p4 v4 h4
        have ⟨a5, b5⟩ := habs p5 v5 h5; have ⟨a6, b6⟩ := habs p6 v6 h6
        have ⟨a7, b7⟩ := habs p7 v7 h7; have ⟨a8, b8⟩ := habs p8 v8 h8
        omega
      have hbase_mod :
          ((if d3 = d then 1 * τ else 0) + (if d4 = d then 1 * (σ * τ) else 0) +
           (if d4 = d then σ * τ else 0) + (if d3 = d then σ * (σ * τ) else 0) +
           (if d1 = d then τ * 1 else 0) + (if d2 = d then τ * σ else 0) +
           (if d2 = d then σ * τ * 1 else 0) + (if d1 = d then σ * τ * σ else 0)) % 4 = 2 := by
        clear hcd hcd_eq hbound heval ho
        rcases hd with h | h | h | h
        · rw [h]; simp only [show ¬(d2 = d1) by omega, show ¬(d3 = d1) by omega, show ¬(d4 = d1) by omega, ↓reduceIte]
          rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> decide
        · rw [h]; simp only [show ¬(d1 = d2) by omega, show ¬(d3 = d2) by omega, show ¬(d4 = d2) by omega, ↓reduceIte]
          rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> decide
        · rw [h]; simp only [show ¬(d1 = d3) by omega, show ¬(d2 = d3) by omega, show ¬(d4 = d3) by omega, ↓reduceIte]
          rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> decide
        · rw [h]; simp only [show ¬(d1 = d4) by omega, show ¬(d2 = d4) by omega, show ¬(d3 = d4) by omega, ↓reduceIte]
          rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> decide
      have hunit_mul : ∀ x y : Int, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) →
          (x * y = 1 ∨ x * y = -1) := by
        intro x y hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
      have hστ := hunit_mul σ τ hσ hτ
      apply hbound
        (cdiff (2 * m) z 0 = d) (cdiff (2 * m) z m = d)
        (cdiff (2 * m) z b = d) (cdiff (2 * m) z (b + m) = d)
        (cdiff (2 * m) 0 z = d) (cdiff (2 * m) m z = d)
        (cdiff (2 * m) b z = d) (cdiff (2 * m) (b + m) z = d)
        (η * 1) (η * σ) (η * τ) (η * (σ * τ))
        (1 * η) (σ * η) (τ * η) (σ * τ * η)
        ((if d3 = d then 1 * τ else 0) + (if d4 = d then 1 * (σ * τ) else 0) +
         (if d4 = d then σ * τ else 0) + (if d3 = d then σ * (σ * τ) else 0) +
         (if d1 = d then τ * 1 else 0) + (if d2 = d then τ * σ else 0) +
         (if d2 = d then σ * τ * 1 else 0) + (if d1 = d then σ * τ * σ else 0))
      · exact hunit_mul η 1 hη (Or.inl rfl)
      · exact hunit_mul η σ hη hσ
      · exact hunit_mul η τ hη hτ
      · exact hunit_mul η (σ * τ) hη hστ
      · exact hunit_mul 1 η (Or.inl rfl) hη
      · exact hunit_mul σ η hσ hη
      · exact hunit_mul τ η hτ hη
      · exact hunit_mul (σ * τ) η hστ hη
      · exact hbase_mod
      · exact hcd
    have h1 := hge2 d1 (Or.inl rfl)
    have h2 := hge2 d2 (Or.inr (Or.inl rfl))
    have h3 := hge2 d3 (Or.inr (Or.inr (Or.inl rfl)))
    have h4 := hge2 d4 (Or.inr (Or.inr (Or.inr rfl)))
    -- Pigeonhole: each of the 8 `z`-pairs can hit at most one of the 4 distinct residues `d1,d2,d3,d4`.
    have hind : ∀ x : Nat,
        (if x = d1 then 1 else 0) + (if x = d2 then 1 else 0) +
        (if x = d3 then 1 else 0) + (if x = d4 then 1 else 0) ≤ 1 := by
      intro x; split <;> split <;> split <;> split <;> omega
    have hi1 := hind (cdiff (2 * m) z 0)
    have hi2 := hind (cdiff (2 * m) z m)
    have hi3 := hind (cdiff (2 * m) z b)
    have hi4 := hind (cdiff (2 * m) z (b + m))
    have hi5 := hind (cdiff (2 * m) 0 z)
    have hi6 := hind (cdiff (2 * m) m z)
    have hi7 := hind (cdiff (2 * m) b z)
    have hi8 := hind (cdiff (2 * m) (b + m) z)
    -- Therefore EVERY `z`-pair hits `{d1, d2, d3, d4}`!
    have hmem_z0 : cdiff (2 * m) z 0 = d1 ∨ cdiff (2 * m) z 0 = d2 ∨
                   cdiff (2 * m) z 0 = d3 ∨ cdiff (2 * m) z 0 = d4 := by
      by_cases p1 : cdiff (2 * m) z 0 = d1; · exact Or.inl p1
      by_cases p2 : cdiff (2 * m) z 0 = d2; · exact Or.inr (Or.inl p2)
      by_cases p3 : cdiff (2 * m) z 0 = d3; · exact Or.inr (Or.inr (Or.inl p3))
      by_cases p4 : cdiff (2 * m) z 0 = d4; · exact Or.inr (Or.inr (Or.inr p4))
      simp only [hzCount, p1, p2, p3, p4, ↓reduceIte] at h1 h2 h3 h4 hi1
      omega
    have hcz0 : cdiff (2 * m) z 0 = z := by rw [cdiff_eq_if (2 * m) z 0 (by omega) (by omega)]; split <;> omega
    rw [hcz0] at hmem_z0
    rcases hmem_z0 with rfl | rfl | rfl | rfl
    · exact absurd rfl hzb
    · exact absurd rfl hzbm
    · -- `z = d3 = 2*m - b`, look at `cdiff (2*m) z b ∈ {d1, d2, d3, d4}`
      have hmem_zb : cdiff (2 * m) d3 b = d1 ∨ cdiff (2 * m) d3 b = d2 ∨
                     cdiff (2 * m) d3 b = d3 ∨ cdiff (2 * m) d3 b = d4 := by
        by_cases p1 : cdiff (2 * m) d3 b = d1; · exact Or.inl p1
        by_cases p2 : cdiff (2 * m) d3 b = d2; · exact Or.inr (Or.inl p2)
        by_cases p3 : cdiff (2 * m) d3 b = d3; · exact Or.inr (Or.inr (Or.inl p3))
        by_cases p4 : cdiff (2 * m) d3 b = d4; · exact Or.inr (Or.inr (Or.inr p4))
        simp only [hzCount, p1, p2, p3, p4, ↓reduceIte] at h1 h2 h3 h4 hi3
        omega
      rw [cdiff_eq_if (2 * m) d3 b (by omega) (by omega)] at hmem_zb
      split at hmem_zb
      · rcases hmem_zb with h | h | h | h
        · exact ⟨b / 2, by omega⟩
        · exact ⟨b, by omega⟩
        · omega
        · omega
      · omega
    · -- `z = d4 = m - b`, look at `cdiff (2*m) z (b + m) ∈ {d1, d2, d3, d4}`
      have hmem_zbm : cdiff (2 * m) d4 (b + m) = d1 ∨ cdiff (2 * m) d4 (b + m) = d2 ∨
                      cdiff (2 * m) d4 (b + m) = d3 ∨ cdiff (2 * m) d4 (b + m) = d4 := by
        by_cases p1 : cdiff (2 * m) d4 (b + m) = d1; · exact Or.inl p1
        by_cases p2 : cdiff (2 * m) d4 (b + m) = d2; · exact Or.inr (Or.inl p2)
        by_cases p3 : cdiff (2 * m) d4 (b + m) = d3; · exact Or.inr (Or.inr (Or.inl p3))
        by_cases p4 : cdiff (2 * m) d4 (b + m) = d4; · exact Or.inr (Or.inr (Or.inr p4))
        simp only [hzCount, p1, p2, p3, p4, ↓reduceIte] at h1 h2 h3 h4 hi4
        omega
      rw [cdiff_eq_if (2 * m) d4 (b + m) (by omega) (by omega)] at hmem_zbm
      split at hmem_zbm
      · omega
      · rcases hmem_zbm with h | h | h | h
        · exact ⟨b / 2, by omega⟩
        · exact ⟨b, by omega⟩
        · omega
        · omega

/-- Theorem 2 (part 2) + extraction: any 5-element signed orthogonal support of even order `2*m`
    can be permuted into two disjoint antipodal pairs with equal sign product plus a 5th element. -/
theorem even_wt5_antipodal_pairs (m : Nat) (hm : 1 ≤ m) (L : List (Nat × Int))
    (ho : SignedOrth (2 * m) L) (hlen : L.length = 5) :
    ∃ a0 a1 b0 b1 z : Nat × Int,
      L.Perm [a0, a1, b0, b1, z] ∧
      cdiff (2 * m) a0.1 a1.1 = m ∧
      cdiff (2 * m) b0.1 b1.1 = m ∧
      a0.2 * a1.2 = b0.2 * b1.2 := by
  match L with
  | [p0, p1, p2, p3, p4] =>
    have hmid := even_wt5_mod8_autocorr_mid m hm [p0, p1, p2, p3, p4] ho (by simp)
    have hb0 : p0.1 < 2 * m := ho.bound p0 (by simp)
    have hb1 : p1.1 < 2 * m := ho.bound p1 (by simp)
    have hb2 : p2.1 < 2 * m := ho.bound p2 (by simp)
    have hb3 : p3.1 < 2 * m := ho.bound p3 (by simp)
    have hb4 : p4.1 < 2 * m := ho.bound p4 (by simp)
    have hnd := ho.nodup
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
    have hu0 : p0.2 = 1 ∨ p0.2 = -1 := ho.unit p0 (by simp)
    have hu1 : p1.2 = 1 ∨ p1.2 = -1 := ho.unit p1 (by simp)
    have hu2 : p2.2 = 1 ∨ p2.2 = -1 := ho.unit p2 (by simp)
    have hu3 : p3.2 = 1 ∨ p3.2 = -1 := ho.unit p3 (by simp)
    have hu4 : p4.2 = 1 ∨ p4.2 = -1 := ho.unit p4 (by simp)
    -- Symmetry & uniqueness of antipodal relation `cdiff (2*m) x y = m`:
    have hanti_symm : ∀ x y, x < 2 * m → y < 2 * m →
        (cdiff (2 * m) x y = m ↔ cdiff (2 * m) y x = m) := by
      intro x y hx hy
      rw [cdiff_eq_if (2 * m) x y hx hy, cdiff_eq_if (2 * m) y x hy hx]
      split <;> split <;> constructor <;> intro h <;> omega
    have hanti_self : ∀ x, x < 2 * m → cdiff (2 * m) x x ≠ m := by
      intro x hx; rw [cdiff_eq_if (2 * m) x x hx hx]; split <;> omega
    have hanti_uniq : ∀ x y w, x < 2 * m → y < 2 * m → w < 2 * m →
        cdiff (2 * m) x y = m → cdiff (2 * m) x w = m → y = w := by
      intro x y w hx hy hw h1 h2
      rw [cdiff_eq_if (2 * m) x y hx hy] at h1
      rw [cdiff_eq_if (2 * m) x w hx hw] at h2
      split at h1 <;> split at h2 <;> omega
    -- Compute `autocorr (2*m) [p0,p1,p2,p3,p4] m` as `2 * sum over 10 unordered pairs`:
    let e01 := decide (cdiff (2 * m) p0.1 p1.1 = m)
    let e02 := decide (cdiff (2 * m) p0.1 p2.1 = m)
    let e03 := decide (cdiff (2 * m) p0.1 p3.1 = m)
    let e04 := decide (cdiff (2 * m) p0.1 p4.1 = m)
    let e12 := decide (cdiff (2 * m) p1.1 p2.1 = m)
    let e13 := decide (cdiff (2 * m) p1.1 p3.1 = m)
    let e14 := decide (cdiff (2 * m) p1.1 p4.1 = m)
    let e23 := decide (cdiff (2 * m) p2.1 p3.1 = m)
    let e24 := decide (cdiff (2 * m) p2.1 p4.1 = m)
    let e34 := decide (cdiff (2 * m) p3.1 p4.1 = m)
    -- At most one edge incident to each vertex, so at most 2 edges total!
    -- Therefore, to get `autocorr % 8 = 4`, there MUST be two disjoint edges with equal sign product.
    have hsum_eq : autocorr (2 * m) [p0, p1, p2, p3, p4] m =
        2 * ((if cdiff (2 * m) p0.1 p1.1 = m then p0.2 * p1.2 else 0) +
             (if cdiff (2 * m) p0.1 p2.1 = m then p0.2 * p2.2 else 0) +
             (if cdiff (2 * m) p0.1 p3.1 = m then p0.2 * p3.2 else 0) +
             (if cdiff (2 * m) p0.1 p4.1 = m then p0.2 * p4.2 else 0) +
             (if cdiff (2 * m) p1.1 p2.1 = m then p1.2 * p2.2 else 0) +
             (if cdiff (2 * m) p1.1 p3.1 = m then p1.2 * p3.2 else 0) +
             (if cdiff (2 * m) p1.1 p4.1 = m then p1.2 * p4.2 else 0) +
             (if cdiff (2 * m) p2.1 p3.1 = m then p2.2 * p3.2 else 0) +
             (if cdiff (2 * m) p2.1 p4.1 = m then p2.2 * p4.2 else 0) +
             (if cdiff (2 * m) p3.1 p4.1 = m then p3.2 * p4.2 else 0)) := by
      unfold autocorr sumInt
      simp only [List.foldr,
        hanti_self p0.1 hb0, hanti_self p1.1 hb1, hanti_self p2.1 hb2,
        hanti_self p3.1 hb3, hanti_self p4.1 hb4, ↓reduceIte,
        hanti_symm p1.1 p0.1 hb1 hb0, hanti_symm p2.1 p0.1 hb2 hb0,
        hanti_symm p3.1 p0.1 hb3 hb0, hanti_symm p4.1 p0.1 hb4 hb0,
        hanti_symm p2.1 p1.1 hb2 hb1, hanti_symm p3.1 p1.1 hb3 hb1,
        hanti_symm p4.1 p1.1 hb4 hb1, hanti_symm p3.1 p2.1 hb3 hb2,
        hanti_symm p4.1 p2.1 hb4 hb2, hanti_symm p4.1 p3.1 hb4 hb3]
      simp only [Int.mul_comm p1.2 p0.2, Int.mul_comm p2.2 p0.2, Int.mul_comm p3.2 p0.2,
        Int.mul_comm p4.2 p0.2, Int.mul_comm p2.2 p1.2, Int.mul_comm p3.2 p1.2,
        Int.mul_comm p4.2 p1.2, Int.mul_comm p3.2 p2.2, Int.mul_comm p4.2 p2.2,
        Int.mul_comm p4.2 p3.2]
      omega
    -- Any two edges sharing a vertex cannot both hold (by `hanti_uniq` + `hnd`):
    have hdisj : ∀ (a b c : Nat × Int), a.1 < 2 * m → b.1 < 2 * m → c.1 < 2 * m →
        b.1 ≠ c.1 → cdiff (2 * m) a.1 b.1 = m → cdiff (2 * m) a.1 c.1 = m → False := by
      intro a b c ha hb hc hbc h1 h2
      exact hbc (hanti_uniq a.1 b.1 c.1 ha hb hc h1 h2)
    have hpair_eq : ∀ a b c d : Int,
        (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) → (d = 1 ∨ d = -1) →
        (2 * (a * b + c * d)) % 8 = 4 → a * b = c * d := by
      intro a b c d ha hb hc hd h
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> omega
    have hsingle_absurd : ∀ a b : Int,
        (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
        (2 * (a * b)) % 8 = 4 → False := by
      intro a b ha hb h
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
    -- Case-split on the 10 unordered edges (at most 15 valid 2-edge matchings survive!):
    -- To keep the proof compact and instant, split on p0's partner first:
    by_cases h01 : cdiff (2 * m) p0.1 p1.1 = m
    · have h02 : cdiff (2 * m) p0.1 p2.1 ≠ m := fun h => hdisj p0 p1 p2 hb0 hb1 hb2 hnd.2.1.1 h01 h
      have h03 : cdiff (2 * m) p0.1 p3.1 ≠ m := fun h => hdisj p0 p1 p3 hb0 hb1 hb3 hnd.2.1.2.1 h01 h
      have h04 : cdiff (2 * m) p0.1 p4.1 ≠ m := fun h => hdisj p0 p1 p4 hb0 hb1 hb4 hnd.2.1.2.2 h01 h
      have h12 : cdiff (2 * m) p1.1 p2.1 ≠ m := fun h => hdisj p1 p0 p2 hb1 hb0 hb2 hnd.1.2.1 ((hanti_symm _ _ (by omega) (by omega)).mp h01) h
      have h13 : cdiff (2 * m) p1.1 p3.1 ≠ m := fun h => hdisj p1 p0 p3 hb1 hb0 hb3 hnd.1.2.2.1 ((hanti_symm _ _ (by omega) (by omega)).mp h01) h
      have h14 : cdiff (2 * m) p1.1 p4.1 ≠ m := fun h => hdisj p1 p0 p4 hb1 hb0 hb4 hnd.1.2.2.2 ((hanti_symm _ _ (by omega) (by omega)).mp h01) h
      simp only [h01, h02, h03, h04, h12, h13, h14, ↓reduceIte] at hsum_eq
      by_cases h23 : cdiff (2 * m) p2.1 p3.1 = m
      · have h24 : cdiff (2 * m) p2.1 p4.1 ≠ m := fun h => hdisj p2 p3 p4 hb2 hb3 hb4 hnd.2.2.2 h23 h
        have h34 : cdiff (2 * m) p3.1 p4.1 ≠ m := fun h => hdisj p3 p2 p4 hb3 hb2 hb4 hnd.2.2.1.2 ((hanti_symm _ _ (by omega) (by omega)).mp h23) h
        simp only [h23, h24, h34, ↓reduceIte] at hsum_eq
        refine ⟨p0, p1, p2, p3, p4, List.Perm.refl _, h01, h23, ?_⟩
        rw [hsum_eq] at hmid; exact hpair_eq _ _ _ _ hu0 hu1 hu2 hu3 (by simpa [Int.add_zero, Int.zero_add] using hmid)
      · by_cases h24 : cdiff (2 * m) p2.1 p4.1 = m
        · have h34 : cdiff (2 * m) p3.1 p4.1 ≠ m := fun h => hdisj p4 p2 p3 hb4 hb2 hb3 hnd.2.2.1.1 ((hanti_symm _ _ (by omega) (by omega)).mp h24) ((hanti_symm _ _ (by omega) (by omega)).mp h)
          simp only [h23, h24, h34, ↓reduceIte] at hsum_eq
          refine ⟨p0, p1, p2, p4, p3, ?_, h01, h24, ?_⟩
          · exact List.Perm.cons p0 (List.Perm.cons p1 (List.Perm.cons p2 (List.Perm.swap p4 p3 [])))
          · rw [hsum_eq] at hmid; exact hpair_eq _ _ _ _ hu0 hu1 hu2 hu4 (by simpa [Int.add_zero, Int.zero_add] using hmid)
        · by_cases h34 : cdiff (2 * m) p3.1 p4.1 = m
          · simp only [h23, h24, h34, ↓reduceIte] at hsum_eq
            refine ⟨p0, p1, p3, p4, p2, ?_, h01, h34, ?_⟩
            · exact List.Perm.cons p0 (List.Perm.cons p1
                (List.Perm.trans (List.Perm.swap p3 p2 [p4]) (List.Perm.cons p3 (List.Perm.swap p4 p2 []))))
            · rw [hsum_eq] at hmid; exact hpair_eq _ _ _ _ hu0 hu1 hu3 hu4 (by simpa [Int.add_zero, Int.zero_add] using hmid)
          · simp only [h23, h24, h34, ↓reduceIte] at hsum_eq
            rw [hsum_eq] at hmid; exact absurd (by simpa [Int.add_zero, Int.zero_add] using hmid) (hsingle_absurd _ _ hu0 hu1)
    · by_cases h02 : cdiff (2 * m) p0.1 p2.1 = m
      · have h03 : cdiff (2 * m) p0.1 p3.1 ≠ m := fun h => hdisj p0 p2 p3 hb0 hb2 hb3 hnd.2.2.1.1 h02 h
        have h04 : cdiff (2 * m) p0.1 p4.1 ≠ m := fun h => hdisj p0 p2 p4 hb0 hb2 hb4 hnd.2.2.1.2 h02 h
        have h12 : cdiff (2 * m) p1.1 p2.1 ≠ m := fun h => hdisj p2 p0 p1 hb2 hb0 hb1 hnd.1.1 ((hanti_symm _ _ (by omega) (by omega)).mp h02) ((hanti_symm _ _ (by omega) (by omega)).mp h)
        have h23 : cdiff (2 * m) p2.1 p3.1 ≠ m := fun h => hdisj p2 p0 p3 hb2 hb0 hb3 hnd.1.2.2.1 ((hanti_symm _ _ (by omega) (by omega)).mp h02) h
        have h24 : cdiff (2 * m) p2.1 p4.1 ≠ m := fun h => hdisj p2 p0 p4 hb2 hb0 hb4 hnd.1.2.2.2 ((hanti_symm _ _ (by omega) (by omega)).mp h02) h
        simp only [h01, h02, h03, h04, h12, h23, h24, ↓reduceIte] at hsum_eq
        by_cases h13 : cdiff (2 * m) p1.1 p3.1 = m
        · have h14 : cdiff (2 * m) p1.1 p4.1 ≠ m := fun h => hdisj p1 p3 p4 hb1 hb3 hb4 hnd.2.2.2 h13 h
          have h34 : cdiff (2 * m) p3.1 p4.1 ≠ m := fun h => hdisj p3 p1 p4 hb3 hb1 hb4 hnd.2.1.2.2 ((hanti_symm _ _ (by omega) (by omega)).mp h13) h
          simp only [h13, h14, h34, ↓reduceIte] at hsum_eq
          refine ⟨p0, p2, p1, p3, p4, ?_, h02, h13, ?_⟩
          · exact List.Perm.cons p0 (List.Perm.swap p2 p1 [p3, p4])
          · rw [hsum_eq] at hmid; exact hpair_eq _ _ _ _ hu0 hu2 hu1 hu3 (by simpa [Int.add_zero, Int.zero_add] using hmid)
        · by_cases h14 : cdiff (2 * m) p1.1 p4.1 = m
          · have h34 : cdiff (2 * m) p3.1 p4.1 ≠ m := fun h => hdisj p4 p1 p3 hb4 hb1 hb3 hnd.2.1.2.1 ((hanti_symm _ _ (by omega) (by omega)).mp h14) ((hanti_symm _ _ (by omega) (by omega)).mp h)
            simp only [h13, h14, h34, ↓reduceIte] at hsum_eq
            refine ⟨p0, p2, p1, p4, p3, ?_, h02, h14, ?_⟩
            · exact List.Perm.cons p0 (List.Perm.trans (List.Perm.swap p2 p1 [p3, p4])
                (List.Perm.cons p2 (List.Perm.cons p1 (List.Perm.swap p4 p3 []))))
            · rw [hsum_eq] at hmid; exact hpair_eq _ _ _ _ hu0 hu2 hu1 hu4 (by simpa [Int.add_zero, Int.zero_add] using hmid)
          · by_cases h34 : cdiff (2 * m) p3.1 p4.1 = m
            · simp only [h13, h14, h34, ↓reduceIte] at hsum_eq
              refine ⟨p0, p2, p3, p4, p1, ?_, h02, h34, ?_⟩
              · exact List.Perm.cons p0 (List.Perm.trans (List.Perm.swap p2 p1 [p3, p4])
                  (List.Perm.cons p2 (List.Perm.trans (List.Perm.swap p3 p1 [p4])
                    (List.Perm.cons p3 (List.Perm.swap p4 p1 [])))))
              · rw [hsum_eq] at hmid; exact hpair_eq _ _ _ _ hu0 hu2 hu3 hu4 (by simpa [Int.add_zero, Int.zero_add] using hmid)
            · simp only [h13, h14, h34, ↓reduceIte] at hsum_eq
              rw [hsum_eq] at hmid; exact absurd (by simpa [Int.add_zero, Int.zero_add] using hmid) (hsingle_absurd _ _ hu0 hu2)
      · by_cases h03 : cdiff (2 * m) p0.1 p3.1 = m
        · have h04 : cdiff (2 * m) p0.1 p4.1 ≠ m := fun h => hdisj p0 p3 p4 hb0 hb3 hb4 hnd.2.2.2 h03 h
          have h13 : cdiff (2 * m) p1.1 p3.1 ≠ m := fun h => hdisj p3 p0 p1 hb3 hb0 hb1 hnd.1.1 ((hanti_symm _ _ (by omega) (by omega)).mp h03) ((hanti_symm _ _ (by omega) (by omega)).mp h)
          have h23 : cdiff (2 * m) p2.1 p3.1 ≠ m := fun h => hdisj p3 p0 p2 hb3 hb0 hb2 hnd.1.2.1 ((hanti_symm _ _ (by omega) (by omega)).mp h03) ((hanti_symm _ _ (by omega) (by omega)).mp h)
          have h34 : cdiff (2 * m) p3.1 p4.1 ≠ m := fun h => hdisj p3 p0 p4 hb3 hb0 hb4 hnd.1.2.2.2 ((hanti_symm _ _ (by omega) (by omega)).mp h03) h
          simp only [h01, h02, h03, h04, h13, h23, h34, ↓reduceIte] at hsum_eq
          by_cases h12 : cdiff (2 * m) p1.1 p2.1 = m
          · have h14 : cdiff (2 * m) p1.1 p4.1 ≠ m := fun h => hdisj p1 p2 p4 hb1 hb2 hb4 hnd.2.2.1.2 h12 h
            have h24 : cdiff (2 * m) p2.1 p4.1 ≠ m := fun h => hdisj p2 p1 p4 hb2 hb1 hb4 hnd.2.1.2.2 ((hanti_symm _ _ (by omega) (by omega)).mp h12) h
            simp only [h12, h14, h24, ↓reduceIte] at hsum_eq
            refine ⟨p0, p3, p1, p2, p4, ?_, h03, h12, ?_⟩
            · exact List.Perm.cons p0 (List.Perm.trans (List.Perm.cons p1 (List.Perm.swap p3 p2 [p4]))
                (List.Perm.swap p3 p1 [p2, p4]))
            · rw [hsum_eq] at hmid; exact hpair_eq _ _ _ _ hu0 hu3 hu1 hu2 (by simpa [Int.add_zero, Int.zero_add] using hmid)
          · by_cases h14 : cdiff (2 * m) p1.1 p4.1 = m
            · have h24 : cdiff (2 * m) p2.1 p4.1 ≠ m := fun h => hdisj p4 p1 p2 hb4 hb1 hb2 hnd.2.1.1 ((hanti_symm _ _ (by omega) (by omega)).mp h14) ((hanti_symm _ _ (by omega) (by omega)).mp h)
              simp only [h12, h14, h24, ↓reduceIte] at hsum_eq
              refine ⟨p0, p3, p1, p4, p2, ?_, h03, h14, ?_⟩
              · exact List.Perm.cons p0 (List.Perm.trans (List.Perm.cons p1 (List.Perm.swap p3 p2 [p4]))
                  (List.Perm.trans (List.Perm.swap p3 p1 [p2, p4])
                    (List.Perm.cons p3 (List.Perm.cons p1 (List.Perm.swap p4 p2 [])))))
              · rw [hsum_eq] at hmid; exact hpair_eq _ _ _ _ hu0 hu3 hu1 hu4 (by simpa [Int.add_zero, Int.zero_add] using hmid)
            · by_cases h24 : cdiff (2 * m) p2.1 p4.1 = m
              · simp only [h12, h14, h24, ↓reduceIte] at hsum_eq
                refine ⟨p0, p3, p2, p4, p1, ?_, h03, h24, ?_⟩
                · exact List.Perm.cons p0 (List.Perm.trans (List.Perm.cons p1 (List.Perm.swap p3 p2 [p4]))
                    (List.Perm.trans (List.Perm.swap p3 p1 [p2, p4])
                      (List.Perm.cons p3 (List.Perm.trans (List.Perm.swap p2 p1 [p4])
                        (List.Perm.cons p2 (List.Perm.swap p4 p1 []))))))
                · rw [hsum_eq] at hmid; exact hpair_eq _ _ _ _ hu0 hu3 hu2 hu4 (by simpa [Int.add_zero, Int.zero_add] using hmid)
              · simp only [h12, h14, h24, ↓reduceIte] at hsum_eq
                rw [hsum_eq] at hmid; exact absurd (by simpa [Int.add_zero, Int.zero_add] using hmid) (hsingle_absurd _ _ hu0 hu3)
        · by_cases h04 : cdiff (2 * m) p0.1 p4.1 = m
          · have h14 : cdiff (2 * m) p1.1 p4.1 ≠ m := fun h => hdisj p4 p0 p1 hb4 hb0 hb1 hnd.1.1 ((hanti_symm _ _ (by omega) (by omega)).mp h04) ((hanti_symm _ _ (by omega) (by omega)).mp h)
            have h24 : cdiff (2 * m) p2.1 p4.1 ≠ m := fun h => hdisj p4 p0 p2 hb4 hb0 hb2 hnd.1.2.1 ((hanti_symm _ _ (by omega) (by omega)).mp h04) ((hanti_symm _ _ (by omega) (by omega)).mp h)
            have h34 : cdiff (2 * m) p3.1 p4.1 ≠ m := fun h => hdisj p4 p0 p3 hb4 hb0 hb3 hnd.1.2.2.1 ((hanti_symm _ _ (by omega) (by omega)).mp h04) ((hanti_symm _ _ (by omega) (by omega)).mp h)
            simp only [h01, h02, h03, h04, h14, h24, h34, ↓reduceIte] at hsum_eq
            by_cases h12 : cdiff (2 * m) p1.1 p2.1 = m
            · have h13 : cdiff (2 * m) p1.1 p3.1 ≠ m := fun h => hdisj p1 p2 p3 hb1 hb2 hb3 hnd.2.2.1.1 h12 h
              have h23 : cdiff (2 * m) p2.1 p3.1 ≠ m := fun h => hdisj p2 p1 p3 hb2 hb1 hb3 hnd.2.1.2.1 ((hanti_symm _ _ (by omega) (by omega)).mp h12) h
              simp only [h12, h13, h23, ↓reduceIte] at hsum_eq
              refine ⟨p0, p4, p1, p2, p3, ?_, h04, h12, ?_⟩
              · exact List.Perm.cons p0 (List.Perm.trans (List.Perm.cons p1 (List.Perm.cons p2 (List.Perm.swap p4 p3 [])))
                  (List.Perm.trans (List.Perm.cons p1 (List.Perm.swap p4 p2 [p3])) (List.Perm.swap p4 p1 [p2, p3])))
              · rw [hsum_eq] at hmid; exact hpair_eq _ _ _ _ hu0 hu4 hu1 hu2 (by simpa [Int.add_zero, Int.zero_add] using hmid)
            · by_cases h13 : cdiff (2 * m) p1.1 p3.1 = m
              · have h23 : cdiff (2 * m) p2.1 p3.1 ≠ m := fun h => hdisj p3 p1 p2 hb3 hb1 hb2 hnd.2.1.1 ((hanti_symm _ _ (by omega) (by omega)).mp h13) ((hanti_symm _ _ (by omega) (by omega)).mp h)
                simp only [h12, h13, h23, ↓reduceIte] at hsum_eq
                refine ⟨p0, p4, p1, p3, p2, ?_, h04, h13, ?_⟩
                · exact List.Perm.cons p0 (List.Perm.trans (List.Perm.cons p1 (List.Perm.cons p2 (List.Perm.swap p4 p3 [])))
                    (List.Perm.trans (List.Perm.cons p1 (List.Perm.swap p4 p2 [p3]))
                      (List.Perm.trans (List.Perm.swap p4 p1 [p2, p3])
                        (List.Perm.cons p4 (List.Perm.cons p1 (List.Perm.swap p3 p2 []))))))
                · rw [hsum_eq] at hmid; exact hpair_eq _ _ _ _ hu0 hu4 hu1 hu3 (by simpa [Int.add_zero, Int.zero_add] using hmid)
              · by_cases h23 : cdiff (2 * m) p2.1 p3.1 = m
                · simp only [h12, h13, h23, ↓reduceIte] at hsum_eq
                  refine ⟨p0, p4, p2, p3, p1, ?_, h04, h23, ?_⟩
                  · exact List.Perm.cons p0 (List.Perm.trans (List.Perm.cons p1 (List.Perm.cons p2 (List.Perm.swap p4 p3 [])))
                      (List.Perm.trans (List.Perm.cons p1 (List.Perm.swap p4 p2 [p3]))
                        (List.Perm.trans (List.Perm.swap p4 p1 [p2, p3])
                          (List.Perm.cons p4 (List.Perm.trans (List.Perm.swap p2 p1 [p3])
                            (List.Perm.cons p2 (List.Perm.swap p3 p1 [])))))))
                  · rw [hsum_eq] at hmid; exact hpair_eq _ _ _ _ hu0 hu4 hu2 hu3 (by simpa [Int.add_zero, Int.zero_add] using hmid)
                · simp only [h12, h13, h23, ↓reduceIte] at hsum_eq
                  rw [hsum_eq] at hmid; exact absurd (by simpa [Int.add_zero, Int.zero_add] using hmid) (hsingle_absurd _ _ hu0 hu4)
          · -- `p0` has no antipodal partner; so the 2 pairs must be a perfect matching on `{p1, p2, p3, p4}`!
            simp only [h01, h02, h03, h04, ↓reduceIte] at hsum_eq
            by_cases h12 : cdiff (2 * m) p1.1 p2.1 = m
            · have h13 : cdiff (2 * m) p1.1 p3.1 ≠ m := fun h => hdisj p1 p2 p3 hb1 hb2 hb3 hnd.2.2.1.1 h12 h
              have h14 : cdiff (2 * m) p1.1 p4.1 ≠ m := fun h => hdisj p1 p2 p4 hb1 hb2 hb4 hnd.2.2.1.2 h12 h
              have h23 : cdiff (2 * m) p2.1 p3.1 ≠ m := fun h => hdisj p2 p1 p3 hb2 hb1 hb3 hnd.2.1.2.1 ((hanti_symm _ _ (by omega) (by omega)).mp h12) h
              have h24 : cdiff (2 * m) p2.1 p4.1 ≠ m := fun h => hdisj p2 p1 p4 hb2 hb1 hb4 hnd.2.1.2.2 ((hanti_symm _ _ (by omega) (by omega)).mp h12) h
              simp only [h12, h13, h14, h23, h24, ↓reduceIte] at hsum_eq
              by_cases h34 : cdiff (2 * m) p3.1 p4.1 = m
              · simp only [h34, ↓reduceIte] at hsum_eq
                refine ⟨p1, p2, p3, p4, p0, ?_, h12, h34, ?_⟩
                · exact List.Perm.trans (List.Perm.swap p1 p0 [p2, p3, p4])
                    (List.Perm.cons p1 (List.Perm.trans (List.Perm.swap p2 p0 [p3, p4])
                      (List.Perm.cons p2 (List.Perm.trans (List.Perm.swap p3 p0 [p4])
                        (List.Perm.cons p3 (List.Perm.swap p4 p0 []))))))
                · rw [hsum_eq] at hmid; exact hpair_eq _ _ _ _ hu1 hu2 hu3 hu4 (by simpa [Int.add_zero, Int.zero_add] using hmid)
              · simp only [h34, ↓reduceIte] at hsum_eq
                rw [hsum_eq] at hmid; exact absurd (by simpa [Int.add_zero, Int.zero_add] using hmid) (hsingle_absurd _ _ hu1 hu2)
            · by_cases h13 : cdiff (2 * m) p1.1 p3.1 = m
              · have h14 : cdiff (2 * m) p1.1 p4.1 ≠ m := fun h => hdisj p1 p3 p4 hb1 hb3 hb4 hnd.2.2.2 h13 h
                have h23 : cdiff (2 * m) p2.1 p3.1 ≠ m := fun h => hdisj p3 p1 p2 hb3 hb1 hb2 hnd.2.1.1 ((hanti_symm _ _ (by omega) (by omega)).mp h13) ((hanti_symm _ _ (by omega) (by omega)).mp h)
                have h34 : cdiff (2 * m) p3.1 p4.1 ≠ m := fun h => hdisj p3 p1 p4 hb3 hb1 hb4 hnd.2.1.2.2 ((hanti_symm _ _ (by omega) (by omega)).mp h13) h
                simp only [h12, h13, h14, h23, h34, ↓reduceIte] at hsum_eq
                by_cases h24 : cdiff (2 * m) p2.1 p4.1 = m
                · simp only [h24, ↓reduceIte] at hsum_eq
                  refine ⟨p1, p3, p2, p4, p0, ?_, h13, h24, ?_⟩
                  · exact List.Perm.trans (List.Perm.swap p1 p0 [p2, p3, p4])
                      (List.Perm.cons p1 (List.Perm.trans (List.Perm.swap p2 p0 [p3, p4])
                        (List.Perm.trans (List.Perm.cons p2 (List.Perm.swap p3 p0 [p4]))
                          (List.Perm.trans (List.Perm.swap p3 p2 [p0, p4])
                            (List.Perm.cons p3 (List.Perm.cons p2 (List.Perm.swap p4 p0 [])))))))
                  · rw [hsum_eq] at hmid; exact hpair_eq _ _ _ _ hu1 hu3 hu2 hu4 (by simpa [Int.add_zero, Int.zero_add] using hmid)
                · simp only [h24, ↓reduceIte] at hsum_eq
                  rw [hsum_eq] at hmid; exact absurd (by simpa [Int.add_zero, Int.zero_add] using hmid) (hsingle_absurd _ _ hu1 hu3)
              · by_cases h14 : cdiff (2 * m) p1.1 p4.1 = m
                · have h24 : cdiff (2 * m) p2.1 p4.1 ≠ m := fun h => hdisj p4 p1 p2 hb4 hb1 hb2 hnd.2.1.1 ((hanti_symm _ _ (by omega) (by omega)).mp h14) ((hanti_symm _ _ (by omega) (by omega)).mp h)
                  have h34 : cdiff (2 * m) p3.1 p4.1 ≠ m := fun h => hdisj p4 p1 p3 hb4 hb1 hb3 hnd.2.1.2.1 ((hanti_symm _ _ (by omega) (by omega)).mp h14) ((hanti_symm _ _ (by omega) (by omega)).mp h)
                  simp only [h12, h13, h14, h24, h34, ↓reduceIte] at hsum_eq
                  by_cases h23 : cdiff (2 * m) p2.1 p3.1 = m
                  · simp only [h23, ↓reduceIte] at hsum_eq
                    refine ⟨p1, p4, p2, p3, p0, ?_, h14, h23, ?_⟩
                    · exact List.Perm.trans (List.Perm.swap p1 p0 [p2, p3, p4])
                        (List.Perm.cons p1 (List.Perm.trans (List.Perm.swap p2 p0 [p3, p4])
                          (List.Perm.trans (List.Perm.cons p2 (List.Perm.swap p3 p0 [p4]))
                            (List.Perm.trans (List.Perm.cons p2 (List.Perm.cons p3 (List.Perm.swap p4 p0 [])))
                              (List.Perm.trans (List.Perm.cons p2 (List.Perm.swap p4 p3 [p0]))
                                (List.Perm.swap p4 p2 [p3, p0]))))))
                    · rw [hsum_eq] at hmid; exact hpair_eq _ _ _ _ hu1 hu4 hu2 hu3 (by simpa [Int.add_zero, Int.zero_add] using hmid)
                  · simp only [h23, ↓reduceIte] at hsum_eq
                    rw [hsum_eq] at hmid; exact absurd (by simpa [Int.add_zero, Int.zero_add] using hmid) (hsingle_absurd _ _ hu1 hu4)
                · -- Neither p0 nor p1 has a partner, so at most 1 edge on `{p2, p3, p4}`!
                  simp only [h12, h13, h14, ↓reduceIte] at hsum_eq
                  by_cases h23 : cdiff (2 * m) p2.1 p3.1 = m
                  · have h24 : cdiff (2 * m) p2.1 p4.1 ≠ m := fun h => hdisj p2 p3 p4 hb2 hb3 hb4 hnd.2.2.2 h23 h
                    have h34 : cdiff (2 * m) p3.1 p4.1 ≠ m := fun h => hdisj p3 p2 p4 hb3 hb2 hb4 hnd.2.2.1.2 ((hanti_symm _ _ (by omega) (by omega)).mp h23) h
                    simp only [h23, h24, h34, ↓reduceIte] at hsum_eq
                    rw [hsum_eq] at hmid; exact absurd (by simpa [Int.add_zero, Int.zero_add] using hmid) (hsingle_absurd _ _ hu2 hu3)
                  · by_cases h24 : cdiff (2 * m) p2.1 p4.1 = m
                    · have h34 : cdiff (2 * m) p3.1 p4.1 ≠ m := fun h => hdisj p4 p2 p3 hb4 hb2 hb3 hnd.2.2.1.1 ((hanti_symm _ _ (by omega) (by omega)).mp h24) ((hanti_symm _ _ (by omega) (by omega)).mp h)
                      simp only [h23, h24, h34, ↓reduceIte] at hsum_eq
                      rw [hsum_eq] at hmid; exact absurd (by simpa [Int.add_zero, Int.zero_add] using hmid) (hsingle_absurd _ _ hu2 hu4)
                    · by_cases h34 : cdiff (2 * m) p3.1 p4.1 = m
                      · simp only [h23, h24, h34, ↓reduceIte] at hsum_eq
                        rw [hsum_eq] at hmid; exact absurd (by simpa [Int.add_zero, Int.zero_add] using hmid) (hsingle_absurd _ _ hu3 hu4)
                      · simp only [h23, h24, h34, ↓reduceIte] at hsum_eq
                        rw [hsum_eq] at hmid; omega
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | [_, _, _] => simp at hlen
  | [_, _, _, _] => simp at hlen
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

/-- Necessity of Theorem 3: any weight-5 signed orthogonal circulant over `ℤ/4ℤ` has `6 ∣ n ∨ 8 ∣ n`. -/
theorem z4_signed_wt5_necessity (n : Nat) (L : List (Nat × Int))
    (ho : SignedOrth n L) (hlen : L.length = 5) : 6 ∣ n ∨ 8 ∣ n := by
  by_cases hodd : n % 2 = 1
  · exact absurd hlen (odd_no_wt5_z4 n L hodd ho)
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have hm : 1 ≤ m := by have := ho.hn; omega
    rcases even_wt5_antipodal_pairs m hm L ho hlen with
      ⟨a0, a1, b0, b1, z, hperm, ha_anti, hb_anti, hsgn⟩
    have ho1 : SignedOrth (2 * m) [a0, a1, b0, b1, z] := signedOrth_perm (2 * m) L _ hperm ho
    -- Shift by `k = (2*m - a0.1) % (2*m)` so `a0` moves to `0`:
    let k := (2 * m - a0.1) % (2 * m)
    have hk : k < 2 * m := Nat.mod_lt _ (by omega)
    have ho2 := signedOrth_shift (2 * m) k hk [a0, a1, b0, b1, z] ho1
    have ho3 := signedOrth_scale (2 * m) a0.2 (ho1.unit a0 (by simp)) _ ho2
    -- Unpack shifted & scaled 5-tuple:
    have ha0b : a0.1 < 2 * m := ho1.bound a0 (by simp)
    have ha1b : a1.1 < 2 * m := ho1.bound a1 (by simp)
    have hb0b : b0.1 < 2 * m := ho1.bound b0 (by simp)
    have hb1b : b1.1 < 2 * m := ho1.bound b1 (by simp)
    have hzb : z.1 < 2 * m := ho1.bound z (by simp)
    have ha0s : (a0.1 + k) % (2 * m) = 0 := by
      dsimp only [k]
      by_cases h0 : a0.1 = 0
      · rw [h0]; simp
      · have hlt : 2 * m - a0.1 < 2 * m := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have : a0.1 + (2 * m - a0.1) = 2 * m := by omega
        rw [this, Nat.mod_self]
    have ha1s : (a1.1 + k) % (2 * m) = m := by
      have h1 := cdiff_shift (2 * m) k a0.1 a1.1 (by omega) ha0b ha1b hk
      rw [ha0s, ha_anti] at h1
      have ha1' : (a1.1 + k) % (2 * m) < 2 * m := Nat.mod_lt _ (by omega)
      rw [cdiff_eq_if (2 * m) 0 _ (by omega) ha1'] at h1
      split at h1 <;> omega
    have hu_a0 := ho1.unit a0 (by simp)
    have hu_a1 := ho1.unit a1 (by simp)
    have hu_b0 := ho1.unit b0 (by simp)
    have hu_b1 := ho1.unit b1 (by simp)
    have hu_z := ho1.unit z (by simp)
    have ha0_sq : a0.2 * a0.2 = 1 := by rcases hu_a0 with h | h <;> simp [h]
    let σ := a0.2 * a1.2
    let b0' := (b0.1 + k) % (2 * m)
    let b1' := (b1.1 + k) % (2 * m)
    let z' := (z.1 + k) % (2 * m)
    let eb0 := a0.2 * b0.2
    let eb1 := a0.2 * b1.2
    let ez := a0.2 * z.2
    have hb_anti' : cdiff (2 * m) b0' b1' = m := by
      dsimp only [b0', b1']
      rw [cdiff_shift (2 * m) k b0.1 b1.1 (by omega) hb0b hb1b hk, hb_anti]
    have hb0'_lt : b0' < 2 * m := Nat.mod_lt _ (by omega)
    have hb1'_lt : b1' < 2 * m := Nat.mod_lt _ (by omega)
    have hz'_lt : z' < 2 * m := Nat.mod_lt _ (by omega)
    have hσu : σ = 1 ∨ σ = -1 := by rcases hu_a0 with h | h <;> rcases hu_a1 with h' | h' <;> simp [σ, h, h']
    have heb0u : eb0 = 1 ∨ eb0 = -1 := by rcases hu_a0 with h | h <;> rcases hu_b0 with h' | h' <;> simp [eb0, h, h']
    have heb1u : eb1 = 1 ∨ eb1 = -1 := by rcases hu_a0 with h | h <;> rcases hu_b1 with h' | h' <;> simp [eb1, h, h']
    have hezu : ez = 1 ∨ ez = -1 := by rcases hu_a0 with h | h <;> rcases hu_z with h' | h' <;> simp [ez, h, h']
    have hsgn' : eb0 * eb1 = σ := by
      dsimp only [eb0, eb1, σ]
      rcases hu_a0 with h | h <;> rcases hu_a1 with h1 | h1 <;> rcases hu_b0 with h2 | h2 <;> rcases hu_b1 with h3 | h3 <;>
        simp_all <;> omega
    have hnd3 := ho3.nodup
    simp only [scaleSigns, shiftSupport, List.map_cons, List.map_nil, ha0s, ha1s, ha0_sq,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hnd3
    -- Now orient `{b0', b1'}` so the smaller one `b` satisfies `0 < b < m` and the larger is `b + m`:
    rw [cdiff_eq_if (2 * m) b0' b1' hb0'_lt hb1'_lt] at hb_anti'
    by_cases hle : b1' ≤ b0'
    · -- `b0' = b1' + m`, so `b = b1'` (`0 < b1' < m`) and `b0' = b1' + m`.
      have hbm : b0' = b1' + m := by simp only [hle, ↓reduceIte] at hb_anti'; omega
      have ho4 : SignedOrth (2 * m) [(0, 1), (m, σ), (b1', eb1), (b1' + m, σ * eb1), (z', ez)] := by
        have hswap : [(0, 1), (m, σ), (b0', eb0), (b1', eb1), (z', ez)].Perm
                     [(0, 1), (m, σ), (b1', eb1), (b0', eb0), (z', ez)] :=
          List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))
        have h' := signedOrth_perm (2 * m) _ _ hswap (by
          simpa only [scaleSigns, shiftSupport, List.map_cons, List.map_nil, ha0s, ha1s, ha0_sq] using ho3)
        have heb0_eq : eb0 = σ * eb1 := by
          rcases hσu with h | h <;> rcases heb0u with h1 | h1 <;> rcases heb1u with h2 | h2 <;>
            simp_all <;> omega
        rw [hbm, heb0_eq] at h'
        exact h'
      exact normalized_wt5_implies_6_or_8 m b1' z' σ eb1 ez hm
        (by omega) (by omega) hz'_lt (by omega) (by omega) (by omega) (by omega)
        hσu heb1u hezu ho4
    · -- `b1' = b0' + m`, so `b = b0'` (`0 < b0' < m`).
      have hbm : b1' = b0' + m := by simp only [hle, ↓reduceIte] at hb_anti'; omega
      have ho4 : SignedOrth (2 * m) [(0, 1), (m, σ), (b0', eb0), (b0' + m, σ * eb0), (z', ez)] := by
        have h' : SignedOrth (2 * m) [(0, 1), (m, σ), (b0', eb0), (b1', eb1), (z', ez)] := by
          simpa only [scaleSigns, shiftSupport, List.map_cons, List.map_nil, ha0s, ha1s, ha0_sq] using ho3
        have heb1_eq : eb1 = σ * eb0 := by
          rcases hσu with h | h <;> rcases heb0u with h1 | h1 <;> rcases heb1u with h2 | h2 <;>
            simp_all <;> omega
        rw [hbm, heb1_eq] at h'
        exact h'
      exact normalized_wt5_implies_6_or_8 m b0' z' σ eb0 ez hm
        (by omega) (by omega) hz'_lt (by omega) (by omega) (by omega) (by omega)
        hσu heb0u hezu ho4

/-- Theorem 3: Complete arithmetic classification of weight-5 signed orthogonal circulants over `ℤ/4ℤ`. -/
theorem z4_signed_wt5_iff (n : Nat) (hn : 1 ≤ n) :
    (∃ L, SignedOrth n L ∧ L.length = 5) ↔ (6 ∣ n ∨ 8 ∣ n) := by
  constructor
  · rintro ⟨L, ho, hlen⟩
    exact z4_signed_wt5_necessity n L ho hlen
  · intro h
    rcases h with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 1 ≤ m := by omega
      exact ⟨liftSupport m base6, witness_6m m hm⟩
    · have hm : 1 ≤ m := by omega
      exact ⟨liftSupport m base8, witness_8m m hm⟩

end Z4SignedWt5Circulants
