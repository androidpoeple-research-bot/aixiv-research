import UniversalKDeck.MagnusAlgebra
import UniversalKDeck.CommutatorLift
import UniversalKDeck.LyndonLieRank

/-!
# Node 4: Dyadic Multi-Layer Encoding & Unconditional All-(q,k) Sharp Degree Lower Bound

Pure `Init` formalization of the main theorem settling Conjecture 8.1 of
Nilforoushan & Parvaresh (arXiv:2609.23106v2):
For every `q ≥ 2`, `k ≥ 1`, `L ≥ 1`, and `n ≥ C_qk q k * (2 ^ L - 1)`,
there exists an explicit encoder `Φ : (Fin (E_q q k * L) → Bool) → Word q`
such that every output word has length `n` and distinct inputs map to words with
distinct length-`k` decks (`DeckEq k (Φ x) (Φ y) → x = y`), yielding
`D_{q,k}(n) ≥ 2 ^ (E_q q k * L)`.
-/

namespace UniversalKDeck

theorem range_succ_eq_zero_cons : ∀ n : Nat, List.range (n + 1) = 0 :: (List.range n).map (· + 1)
  | 0 => rfl
  | n' + 1 => by
    calc List.range (n' + 2) = List.range (n' + 1) ++ [n' + 1] := List.range_succ
      _ = (0 :: (List.range n').map (· + 1)) ++ [n' + 1] := by rw [range_succ_eq_zero_cons n']
      _ = 0 :: ((List.range n' ++ [n']).map (· + 1)) := by simp [List.map_append]
      _ = 0 :: (List.range (n' + 1)).map (· + 1) := by rw [← List.range_succ]

/-! ### 1. Homogeneity, Concatenation Congruence & Unit Cancellation -/

theorem leftNormedAux_homog {q : Nat} :
    ∀ (bs : List (Fin q)) (d : Nat) (acc : Series q),
      (∀ u : Word q, u.length ≠ d → acc u = 0) →
      ∀ u : Word q, u.length ≠ d + bs.length → leftNormedAux acc bs u = 0
  | [], d, acc, hacc, u, hu => hacc u (by simpa using hu)
  | b :: bs, d, acc, hacc, u, hu => by
    simp only [leftNormedAux, List.length_cons] at hu ⊢
    apply leftNormedAux_homog bs (d + 1) (Series.comm acc (Series.letter b))
    · intro v hv
      simp only [Series.comm, Series.sub, Series.mul]
      have h1 : ((splits v).map (fun p => acc p.1 * Series.letter b p.2)).sum = 0 :=
        Series.list_sum_map_eq_zero_int _ _ (fun p hp => by
          have hlen := splits_length_add v p hp
          by_cases hp1 : p.1.length = d
          · have hp2 : p.2.length ≠ 1 := by omega
            have hl0 : Series.letter b p.2 = 0 := by
              cases h2 : p.2 with
              | nil => rfl
              | cons c l =>
                cases l with
                | nil => simp [h2] at hp2
                | cons _ _ => simp [Series.letter]
            rw [hl0, Int.mul_zero]
          · rw [hacc p.1 hp1, Int.zero_mul])
      have h2 : ((splits v).map (fun p => Series.letter b p.1 * acc p.2)).sum = 0 :=
        Series.list_sum_map_eq_zero_int _ _ (fun p hp => by
          have hlen := splits_length_add v p hp
          by_cases hp2 : p.2.length = d
          · have hp1 : p.1.length ≠ 1 := by omega
            have hl0 : Series.letter b p.1 = 0 := by
              cases h1' : p.1 with
              | nil => rfl
              | cons c l =>
                cases l with
                | nil => simp [h1'] at hp1
                | cons _ _ => simp [Series.letter]
            rw [hl0, Int.zero_mul]
          · rw [hacc p.2 hp2, Int.mul_zero])
      rw [h1, h2]; rfl
    · omega

theorem leftNormed_homog {q : Nat} (a₁ a₂ : Fin q) (bs : List (Fin q))
    (u : Word q) (hu : u.length ≠ bs.length + 2) :
    leftNormed a₁ a₂ bs u = 0 := by
  have hbase : ∀ v : Word q, v.length ≠ 2 →
      Series.comm (Series.letter a₁) (Series.letter a₂) v = 0 := by
    intro v hv
    exact LieTree.eval_homog (LieTree.node (LieTree.leaf a₁) (LieTree.leaf a₂)) v hv
  exact leftNormedAux_homog bs 2 (Series.comm (Series.letter a₁) (Series.letter a₂))
    hbase u (by omega)

theorem magnus_mul_inIdeal_eqMod {q : Nat} {j : Nat} (w : Word q) {Δ : Series q}
    (hΔ : Series.InIdeal j Δ) :
    Series.EqMod (j + 1) (Series.mul (magnus w) Δ) Δ := by
  have hsub : Series.sub (Series.mul (magnus w) Δ) Δ =
      Series.mul (Series.sub (magnus w) Series.one) Δ := by
    rw [Series.sub_mul, Series.one_mul]
  rw [Series.eqMod_iff_sub_inIdeal, hsub]
  exact Series.inIdeal_of_le (by omega) (Series.inIdeal_mul (magnus_sub_one_inIdeal w) hΔ)

theorem inIdeal_mul_magnus_eqMod {q : Nat} {j : Nat} (w : Word q) {Δ : Series q}
    (hΔ : Series.InIdeal j Δ) :
    Series.EqMod (j + 1) (Series.mul Δ (magnus w)) Δ := by
  have hsub : Series.sub (Series.mul Δ (magnus w)) Δ =
      Series.mul Δ (Series.sub (magnus w) Series.one) := by
    rw [Series.mul_sub, Series.mul_one]
  rw [Series.eqMod_iff_sub_inIdeal, hsub]
  exact Series.inIdeal_of_le (by omega) (Series.inIdeal_mul hΔ (magnus_sub_one_inIdeal w))

theorem magnus_append_sub_eqMod {q : Nat} {j : Nat}
    {A₁ A₂ B₁ B₂ : Word q} {Δ_A Δ_B : Series q}
    (hΔA : Series.InIdeal j Δ_A) (hΔB : Series.InIdeal j Δ_B)
    (hA : Series.EqMod (j + 1) (Series.sub (magnus A₁) (magnus A₂)) Δ_A)
    (hB : Series.EqMod (j + 1) (Series.sub (magnus B₁) (magnus B₂)) Δ_B) :
    Series.EqMod (j + 1)
      (Series.sub (magnus (A₁ ++ B₁)) (magnus (A₂ ++ B₂)))
      (Series.add Δ_A Δ_B) := by
  rw [magnus_append, magnus_append]
  have hsplit : Series.sub (Series.mul (magnus A₁) (magnus B₁)) (Series.mul (magnus A₂) (magnus B₂)) =
      Series.add (Series.mul (Series.sub (magnus A₁) (magnus A₂)) (magnus B₁))
                 (Series.mul (magnus A₂) (Series.sub (magnus B₁) (magnus B₂))) := by
    rw [Series.sub_mul, Series.mul_sub]
    funext u; simp only [Series.sub, Series.add]; omega
  rw [hsplit]
  apply Series.eqMod_add
  · exact Series.eqMod_trans (Series.eqMod_mul hA (Series.eqMod_refl (j + 1) (magnus B₁)))
      (inIdeal_mul_magnus_eqMod B₁ hΔA)
  · exact Series.eqMod_trans (Series.eqMod_mul (Series.eqMod_refl (j + 1) (magnus A₂)) hB)
      (magnus_mul_inIdeal_eqMod A₂ hΔB)

/-- Left cancellation of `magnus U` modulo `I^d` (since `magnus U [] = 1` is a unit). -/
theorem eqMod_mul_left_cancel {q : Nat} (U : Word q) {f g : Series q} :
    ∀ d : Nat, Series.EqMod d (Series.mul (magnus U) f) (Series.mul (magnus U) g) →
      Series.EqMod d f g
  | 0, _ => fun _ h0 => absurd h0 (Nat.not_lt_zero _)
  | d + 1, h => by
    have hprev : Series.EqMod d f g :=
      eqMod_mul_left_cancel U d (Series.eqMod_of_le (Nat.le_succ d) h)
    intro u hu
    have hsub := Series.eqMod_iff_sub_inIdeal.mp h u hu
    rw [← Series.mul_sub] at hsub
    have hprev_in : Series.InIdeal d (Series.sub f g) := Series.eqMod_iff_sub_inIdeal.mp hprev
    have hmul_eq : Series.EqMod (d + 1) (Series.mul (magnus U) (Series.sub f g)) (Series.sub f g) :=
      magnus_mul_inIdeal_eqMod U hprev_in
    have hfg : Series.sub f g u = 0 := by rw [← hmul_eq u hu]; exact hsub
    simp only [Series.sub] at hfg
    omega

/-- Right cancellation of `magnus V` modulo `I^d` (since `magnus V [] = 1` is a unit). -/
theorem eqMod_mul_right_cancel {q : Nat} (V : Word q) {f g : Series q} :
    ∀ d : Nat, Series.EqMod d (Series.mul f (magnus V)) (Series.mul g (magnus V)) →
      Series.EqMod d f g
  | 0, _ => fun _ h0 => absurd h0 (Nat.not_lt_zero _)
  | d + 1, h => by
    have hprev : Series.EqMod d f g :=
      eqMod_mul_right_cancel V d (Series.eqMod_of_le (Nat.le_succ d) h)
    intro u hu
    have hsub := Series.eqMod_iff_sub_inIdeal.mp h u hu
    rw [← Series.sub_mul] at hsub
    have hprev_in : Series.InIdeal d (Series.sub f g) := Series.eqMod_iff_sub_inIdeal.mp hprev
    have hmul_eq : Series.EqMod (d + 1) (Series.mul (Series.sub f g) (magnus V)) (Series.sub f g) :=
      inIdeal_mul_magnus_eqMod V hprev_in
    have hfg : Series.sub f g u = 0 := by rw [← hmul_eq u hu]; exact hsub
    simp only [Series.sub] at hfg
    omega

/-! ### 2. Exact Lyndon Count `L_q(j)`, Exponent `E_q(k)`, and Constant `C_qk(q, k)` -/

def L_q (q j : Nat) : Nat := (lyndonWords q j).length

/-- `E_q(k) = (q - 1) + ∑_{j=2}^k j * L_q(j) = ∑_{j=1}^k j * L_q(j) - 1`. -/
def E_q (q k : Nat) : Nat :=
  (q - 1) + ((List.range (k - 1)).map (fun i => (i + 2) * L_q q (i + 2))).sum

theorem L_q_one (q : Nat) : L_q q 1 = q := by
  have h1 : ∀ l : List (Fin q), (l.map (fun a => [a])).filter isLyndon = l.map (fun a => [a]) := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, List.filter_cons]
      have hlyn : isLyndon [a] = true := by simp [isLyndon, properSuffixes]
      simp [hlyn, ih]
  have hall : allWords q 1 = (finList q).map (fun a => [a]) := by
    have haux : ∀ l : List (Fin q), l.flatMap (fun a => [[a]]) = l.map (fun a => [a]) := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih => simp [List.flatMap_cons, ih]
    simpa only [allWords, List.map_cons, List.map_nil] using haux (finList q)
  have hfinlen : ∀ m : Nat, (finList m).length = m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp [finList, ih]
  simp only [L_q, lyndonWords, hall, h1, List.length_map, hfinlen]

theorem L_q_pos_of_ge2 {q j : Nat} (hq : 2 ≤ q) (hj : 1 ≤ j) : 0 < L_q q j := by
  cases j with
  | zero => omega
  | succ m =>
    cases m with
    | zero => rw [L_q_one]; omega
    | succ r =>
      let z0 : Fin q := ⟨0, by omega⟩
      let z1 : Fin q := ⟨1, by omega⟩
      let w : Word q := List.replicate (r + 1) z0 ++ [z1]
      have hw_len : w.length = r + 2 := by simp [w]
      have hw_lyn : isLyndon w = true := by
        rw [isLyndon_iff]
        refine ⟨by intro h; have := congrArg List.length h; simp [w] at this, ?_⟩
        intro u v hu hv huv
        have hlt_rep : ∀ (a b : Nat), b < a →
            lexLt (List.replicate a z0 ++ [z1]) (List.replicate b z0 ++ [z1]) = true := by
          intro a
          induction a with
          | zero => intro _ hb; omega
          | succ a' iha =>
            intro b hb
            cases b with
            | zero => simp [List.replicate_succ, lexLt, z0, z1]
            | succ b' =>
              simp only [List.replicate_succ, List.cons_append, lexLt, Nat.lt_irrefl,
                ite_false, ite_true]
              exact iha b' (by omega)
        have hv_form : ∃ t, t < r + 1 ∧ v = List.replicate t z0 ++ [z1] := by
          have hlen_sum : u.length + v.length = r + 2 := by
            rw [← List.length_append, huv, hw_len]
          have hu_pos : 0 < u.length := length_pos_of_ne_nil hu
          have hv_pos : 0 < v.length := length_pos_of_ne_nil hv
          have hv_drop : v = w.drop u.length := by rw [← huv]; simp
          refine ⟨r + 1 - u.length, by omega, ?_⟩
          rw [hv_drop]
          simp only [w, List.drop_append]
          have hsub : u.length - (r + 1) = 0 := by omega
          simp [List.drop_replicate, hsub]
        rcases hv_form with ⟨t, ht, rfl⟩
        exact hlt_rep (r + 1) t ht
      have hmem : w ∈ lyndonWords q (r + 2) := by
        simp only [lyndonWords, List.mem_filter]
        exact ⟨mem_allWords_of_length w hw_len, hw_lyn⟩
      exact length_pos_of_ne_nil (fun h => by rw [h] at hmem; cases hmem)

/-! ### 3. Dyadic Bit-Switch Weights & Exact Length Constant `K_exact j` -/

def dyadicWeight (j p t idx : Nat) : Nat :=
  if j - t ≤ idx then 2 ^ (p + 1) else 2 ^ p

def switchLenWeights (L₀ : Nat) : List Nat → Nat
  | [] => L₀
  | e :: es => switchLenWeights (4 * L₀ + e) es

theorem switchLenAux_eq_weights {q : Nat} :
    ∀ (bs : List (Fin q × Nat)) (L₀ : Nat),
      switchLenAux L₀ bs = switchLenWeights L₀ (bs.map Prod.snd)
  | [], _ => rfl
  | (_, _) :: bs, _ => switchLenAux_eq_weights bs _

theorem switchLenWeights_scale (c : Nat) :
    ∀ (es : List Nat) (L₀ : Nat),
      switchLenWeights (c * L₀) (es.map (c * ·)) = c * switchLenWeights L₀ es
  | [], _ => rfl
  | e :: es, L₀ => by
    simp only [List.map_cons, switchLenWeights]
    have h : 4 * (c * L₀) + c * e = c * (4 * L₀ + e) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 4 c, Nat.mul_assoc, ← Nat.mul_add]
    rw [h]
    exact switchLenWeights_scale c es (4 * L₀ + e)

theorem switchLenWeights_ge_init : ∀ (es : List Nat) (L₀ : Nat), L₀ ≤ switchLenWeights L₀ es
  | [], L₀ => Nat.le_refl L₀
  | e :: es, L₀ => Nat.le_trans (by omega) (switchLenWeights_ge_init es (4 * L₀ + e))

def unitSwitchLen (j t : Nat) : Nat :=
  switchLenWeights (dyadicWeight j 0 t 0 + dyadicWeight j 0 t 1)
    ((List.range (j - 2)).map (fun r => dyadicWeight j 0 t (r + 2)))

def K_exact (j : Nat) : Nat :=
  ((List.range j).map (fun t => unitSwitchLen j t)).sum

def C_qk (q k : Nat) : Nat :=
  (q - 1) + ((List.range (k - 1)).map (fun i => L_q q (i + 2) * K_exact (i + 2))).sum

theorem unitSwitchLen_pos (j t : Nat) : 2 ≤ unitSwitchLen j t := by
  unfold unitSwitchLen
  have h1 : 1 ≤ dyadicWeight j 0 t 0 := by unfold dyadicWeight; split <;> simp
  have h2 : 1 ≤ dyadicWeight j 0 t 1 := by unfold dyadicWeight; split <;> simp
  exact Nat.le_trans (by omega) (switchLenWeights_ge_init _ _)

theorem K_exact_ge_two {j : Nat} (hj : 2 ≤ j) : 2 ≤ K_exact j := by
  unfold K_exact
  have hmem : 0 ∈ List.range j := List.mem_range.mpr (by omega)
  have hle : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.sum := by
    intro l x hx
    induction l with
    | nil => cases hx
    | cons a as ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · have := ih hx'; omega
  exact Nat.le_trans (unitSwitchLen_pos j 0)
    (hle _ _ (List.mem_map_of_mem (f := fun t => unitSwitchLen j t) hmem))

theorem k_le_C_qk {q k : Nat} (hq : 2 ≤ q) (hk : 1 ≤ k) : k ≤ C_qk q k := by
  unfold C_qk
  have hsum : ∀ m : Nat, m ≤ ((List.range m).map (fun i => L_q q (i + 2) * K_exact (i + 2))).sum := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hL : 1 ≤ L_q q (m + 2) := L_q_pos_of_ge2 hq (by omega)
      have hK : 2 ≤ K_exact (m + 2) := K_exact_ge_two (by omega)
      have hprod : 1 ≤ L_q q (m + 2) * K_exact (m + 2) := by
        calc 1 = 1 * 1 := rfl
          _ ≤ L_q q (m + 2) * K_exact (m + 2) := Nat.mul_le_mul hL (by omega)
      omega
  have := hsum (k - 1)
  omega

theorem dyadicWeight_prod (j p t : Nat) (hj : 2 ≤ j) (ht : t < j) :
    dyadicWeight j p t 0 * dyadicWeight j p t 1 *
      (((List.range (j - 2)).map (fun r => dyadicWeight j p t (r + 2))).foldr (· * ·) 1) =
    2 ^ (j * p + t) := by
  have hgen : ∀ (m : Nat), m ≤ j →
      ((List.range m).map (fun idx => dyadicWeight j p t idx)).foldr (· * ·) 1 =
      2 ^ (m * p + (m - min m (j - t))) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m' ih =>
      rw [List.range_succ, List.map_append, List.foldr_append]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.mul_one]
      have hfold_mul : ∀ (l : List Nat) (c : Nat),
          l.foldr (· * ·) c = l.foldr (· * ·) 1 * c := by
        intro l c
        induction l with
        | nil => simp
        | cons x xs ihx => simp only [List.foldr_cons, ihx, Nat.mul_assoc]
      rw [hfold_mul, ih (by omega)]
      unfold dyadicWeight
      by_cases hcmp : j - t ≤ m'
      · simp only [hcmp, ite_true, ← Nat.pow_add]
        congr 1
        have hmin1 : min m' (j - t) = j - t := Nat.min_eq_right hcmp
        have hmin2 : min (m' + 1) (j - t) = j - t := Nat.min_eq_right (by omega)
        rw [hmin1, hmin2, Nat.add_mul, Nat.one_mul]; omega
      · simp only [hcmp, ite_false, ← Nat.pow_add]
        congr 1
        have hmin1 : min m' (j - t) = m' := Nat.min_eq_left (by omega)
        have hmin2 : min (m' + 1) (j - t) = m' + 1 := Nat.min_eq_left (by omega)
        rw [hmin1, hmin2, Nat.add_mul, Nat.one_mul]; omega
  have hfull := hgen j (Nat.le_refl j)
  have hmin : min j (j - t) = j - t := Nat.min_eq_right (by omega)
  have hsub : j - (j - t) = t := by omega
  rw [hmin, hsub] at hfull
  have hrange : List.range j = 0 :: 1 :: (List.range (j - 2)).map (· + 2) := by
    have hjeq : j = (j - 2) + 2 := by omega
    conv => lhs; rw [hjeq]
    rw [range_succ_eq_zero_cons, range_succ_eq_zero_cons, List.map_cons, List.map_map]
    rfl
  rw [hrange] at hfull
  simp only [List.map_cons, List.foldr_cons, List.map_map, Function.comp_def] at hfull
  rw [Nat.mul_assoc]
  exact hfull

/-! ### 4. Binary Value & Single-Bracket Dyadic Encoder -/

def bitsVal : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

theorem bitsVal_inj : ∀ {b₁ b₂ : List Bool}, b₁.length = b₂.length → bitsVal b₁ = bitsVal b₂ → b₁ = b₂
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | a :: b₁, b :: b₂, hlen, hval => by
    simp only [bitsVal] at hval
    have hab : a = b := by cases a <;> cases b <;> simp at hval ⊢ <;> omega
    subst hab
    have htail : bitsVal b₁ = bitsVal b₂ := by cases a <;> simp at hval <;> omega
    rw [bitsVal_inj (by simpa using hlen) htail]

theorem bitsVal_lt_pow : ∀ (bs : List Bool), bitsVal bs < 2 ^ bs.length
  | [] => by simp [bitsVal]
  | b :: bs => by
    have ih := bitsVal_lt_pow bs
    simp only [bitsVal, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

def dyadicBitSwitch {q : Nat} (a₁ a₂ : Fin q) (bs : List (Fin q)) (s : Nat) : Word q × Word q :=
  let j := bs.length + 2
  let p := s / j
  let t := s % j
  let x₁ := dyadicWeight j p t 0
  let x₂ := dyadicWeight j p t 1
  let es := (List.range bs.length).map (fun r => dyadicWeight j p t (r + 2))
  switchPair a₁ a₂ x₁ x₂ (List.zip bs es)

theorem dyadicBitSwitch_lengths {q : Nat} (a₁ a₂ : Fin q) (bs : List (Fin q)) (s : Nat) :
    let j := bs.length + 2
    let p := s / j
    let t := s % j
    (dyadicBitSwitch a₁ a₂ bs s).1.length = 2 ^ p * unitSwitchLen j t ∧
    (dyadicBitSwitch a₁ a₂ bs s).2.length = 2 ^ p * unitSwitchLen j t := by
  intro j p t
  unfold dyadicBitSwitch
  dsimp only
  have hlen := switchPair_lengths a₁ a₂ (dyadicWeight j p t 0) (dyadicWeight j p t 1)
    (List.zip bs ((List.range bs.length).map (fun r => dyadicWeight j p t (r + 2))))
  rw [switchLenAux_eq_weights] at hlen
  have hmap_snd : (List.zip bs ((List.range bs.length).map (fun r => dyadicWeight j p t (r + 2)))).map Prod.snd =
      (List.range bs.length).map (fun r => dyadicWeight j p t (r + 2)) :=
    List.map_snd_zip (by simp)
  rw [hmap_snd] at hlen
  have hscale_w : ∀ idx, dyadicWeight j p t idx = 2 ^ p * dyadicWeight j 0 t idx := by
    intro idx; unfold dyadicWeight; split <;> simp [Nat.pow_succ, Nat.mul_comm]
  have h0 : dyadicWeight j p t 0 + dyadicWeight j p t 1 =
      2 ^ p * (dyadicWeight j 0 t 0 + dyadicWeight j 0 t 1) := by
    rw [hscale_w 0, hscale_w 1, ← Nat.mul_add]
  have hmap_scale : (List.range bs.length).map (fun r => dyadicWeight j p t (r + 2)) =
      ((List.range (j - 2)).map (fun r => dyadicWeight j 0 t (r + 2))).map (2 ^ p * ·) := by
    have hjb : j - 2 = bs.length := by omega
    rw [hjb, List.map_map]
    exact List.map_congr_left (fun r _ => hscale_w (r + 2))
  have hsw_eq : switchLenWeights (dyadicWeight j p t 0 + dyadicWeight j p t 1)
      ((List.range bs.length).map (fun r => dyadicWeight j p t (r + 2))) =
      2 ^ p * unitSwitchLen j t := by
    rw [h0, hmap_scale, switchLenWeights_scale]
    rfl
  rw [hsw_eq] at hlen
  exact hlen

theorem dyadicBitSwitch_magnus {q : Nat} (a₁ a₂ : Fin q) (bs : List (Fin q)) (s : Nat) :
    Series.EqMod (bs.length + 3)
      (Series.sub (magnus (dyadicBitSwitch a₁ a₂ bs s).1)
                  (magnus (dyadicBitSwitch a₁ a₂ bs s).2))
      (Series.smul ((2 ^ s : Nat) : Int) (leftNormed a₁ a₂ bs)) := by
  unfold dyadicBitSwitch
  dsimp only
  let j := bs.length + 2
  let p := s / j
  let t := s % j
  let es := (List.range bs.length).map (fun r => dyadicWeight j p t (r + 2))
  have h := switchPair_magnus_eqMod a₁ a₂ (dyadicWeight j p t 0) (dyadicWeight j p t 1) (List.zip bs es)
  have hlen_zip : (List.zip bs es).length = bs.length := by simp [es]
  have hfst : (List.zip bs es).map Prod.fst = bs := List.map_fst_zip (by simp [es])
  have hsnd : (List.zip bs es).map Prod.snd = es := List.map_snd_zip (by simp [es])
  have hprod_eq : ∀ l : List (Fin q × Nat), prodWeights l = (l.map Prod.snd).foldr (· * ·) 1 := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simp [prodWeights, ih]
  rw [hlen_zip, hfst, hprod_eq, hsnd] at h
  have hjb : j - 2 = bs.length := by omega
  have hpow : dyadicWeight j p t 0 * dyadicWeight j p t 1 * es.foldr (· * ·) 1 = 2 ^ s := by
    have hp := dyadicWeight_prod j p t (by omega) (Nat.mod_lt s (by omega))
    have hdiv : j * p + t = s := Nat.div_add_mod s j
    rw [hjb, hdiv] at hp
    exact hp
  rw [hpow] at h
  exact h

def encodeBracketAux {q : Nat} (a₁ a₂ : Fin q) (bs : List (Fin q)) :
    Nat → List Bool → Word q
  | _, [] => []
  | s, bit :: rest =>
    let sw := dyadicBitSwitch a₁ a₂ bs s
    (if bit then sw.1 else sw.2) ++ encodeBracketAux a₁ a₂ bs (s + 1) rest

def encodeBracket {q : Nat} (a₁ a₂ : Fin q) (bs : List (Fin q)) (bits : List Bool) : Word q :=
  encodeBracketAux a₁ a₂ bs 0 bits

theorem encodeBracketAux_length {q : Nat} (a₁ a₂ : Fin q) (bs : List (Fin q)) :
    ∀ (s : Nat) (bits : List Bool),
      (encodeBracketAux a₁ a₂ bs s bits).length =
      ((List.range bits.length).map (fun i =>
        let j := bs.length + 2
        2 ^ ((s + i) / j) * unitSwitchLen j ((s + i) % j))).sum
  | _, [] => rfl
  | s, bit :: rest => by
    simp only [encodeBracketAux, List.length_append, List.length_cons]
    have hsw := dyadicBitSwitch_lengths a₁ a₂ bs s
    have hbitlen : (if bit then (dyadicBitSwitch a₁ a₂ bs s).1 else (dyadicBitSwitch a₁ a₂ bs s).2).length =
        2 ^ (s / (bs.length + 2)) * unitSwitchLen (bs.length + 2) (s % (bs.length + 2)) := by
      cases bit <;> simp [hsw.1, hsw.2]
    rw [hbitlen, encodeBracketAux_length a₁ a₂ bs (s + 1) rest]
    rw [range_succ_eq_zero_cons rest.length, List.map_cons, List.sum_cons, List.map_map]
    simp only [Nat.add_zero, Function.comp_def]
    congr 2
    apply List.map_congr_left
    intro i _
    have hadd : s + (i + 1) = s + 1 + i := by omega
    rw [hadd]

theorem encodeBracket_length {q : Nat} (a₁ a₂ : Fin q) (bs : List (Fin q))
    (L : Nat) (bits : List Bool) (hlen : bits.length = (bs.length + 2) * L) :
    (encodeBracket a₁ a₂ bs bits).length = K_exact (bs.length + 2) * (2 ^ L - 1) := by
  unfold encodeBracket
  rw [encodeBracketAux_length, hlen]
  let j := bs.length + 2
  have hsum_blocks : ∀ m : Nat,
      ((List.range (j * m)).map (fun i => 2 ^ ((0 + i) / j) * unitSwitchLen j ((0 + i) % j))).sum =
      K_exact j * (2 ^ m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m' ihm =>
      have hmul : j * (m' + 1) = j * m' + j := Nat.mul_succ j m'
      have hrange_add : ∀ a b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
        intro a b
        induction b with
        | zero => simp
        | succ b' ihb =>
          rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append, ← List.append_assoc, ihb]
          simp
      rw [hmul, hrange_add (j * m') j, List.map_append, List.sum_append, ihm, List.map_map]
      simp only [Function.comp_def]
      have hblock : ((List.range j).map (fun t =>
          2 ^ ((0 + (j * m' + t)) / j) * unitSwitchLen j ((0 + (j * m' + t)) % j))).sum =
          K_exact j * 2 ^ m' := by
        have hcongr : ∀ t ∈ List.range j,
            2 ^ ((0 + (j * m' + t)) / j) * unitSwitchLen j ((0 + (j * m' + t)) % j) =
            2 ^ m' * unitSwitchLen j t := by
          intro t ht
          have htlt : t < j := List.mem_range.mp ht
          have hjpos : 0 < j := by omega
          have h0 : 0 + (j * m' + t) = t + j * m' := by omega
          rw [h0, Nat.add_mul_div_left t m' hjpos, Nat.div_eq_of_lt htlt, Nat.zero_add,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htlt]
        rw [list_sum_map_congr_nat _ _ _ hcongr, list_sum_map_mul_left_nat, Nat.mul_comm]
        rfl
      rw [hblock]
      have hpos : 1 ≤ 2 ^ m' := Nat.one_le_two_pow
      rw [Nat.pow_succ, ← Nat.mul_add]
      congr 1; omega
  exact hsum_blocks L

theorem encodeBracketAux_magnus {q : Nat} (a₁ a₂ : Fin q) (bs : List (Fin q)) :
    ∀ (s : Nat) (b₁ b₂ : List Bool), b₁.length = b₂.length →
      Series.EqMod (bs.length + 3)
        (Series.sub (magnus (encodeBracketAux a₁ a₂ bs s b₁))
                    (magnus (encodeBracketAux a₁ a₂ bs s b₂)))
        (Series.smul ((2 ^ s : Int) * ((bitsVal b₁ : Int) - (bitsVal b₂ : Int)))
          (leftNormed a₁ a₂ bs))
  | _, [], [], _ => by
    intro u _; simp [encodeBracketAux, bitsVal, Series.sub, Series.smul]
  | _, _ :: _, [], h => by simp at h
  | _, [], _ :: _, h => by simp at h
  | s, x :: r₁, y :: r₂, hlen => by
    simp only [encodeBracketAux]
    have hsw := dyadicBitSwitch_magnus a₁ a₂ bs s
    have hln_in := leftNormed_inIdeal a₁ a₂ bs
    have hbit : Series.EqMod (bs.length + 3)
        (Series.sub (magnus (if x then (dyadicBitSwitch a₁ a₂ bs s).1 else (dyadicBitSwitch a₁ a₂ bs s).2))
                    (magnus (if y then (dyadicBitSwitch a₁ a₂ bs s).1 else (dyadicBitSwitch a₁ a₂ bs s).2)))
        (Series.smul ((2 ^ s : Int) * (((if x then 1 else 0 : Nat) : Int) - ((if y then 1 else 0 : Nat) : Int)))
          (leftNormed a₁ a₂ bs)) := by
      cases x <;> cases y
      · intro u _; simp [Series.sub, Series.smul]
      · intro u hu
        have h := hsw u hu
        simp only [Series.sub, Series.smul] at h ⊢
        simp only [Bool.false_eq_true, ite_false, ite_true, Int.ofNat_zero, Int.ofNat_one]
        have : ((2 ^ s : Nat) : Int) = (2 ^ s : Int) := by simp
        rw [this] at h
        have hneg : (2 : Int) ^ s * (0 - 1) * leftNormed a₁ a₂ bs u = -((2 : Int) ^ s * leftNormed a₁ a₂ bs u) := by
          have : (2 : Int) ^ s * (0 - 1) = -((2 : Int) ^ s) := by omega
          rw [this, Int.neg_mul]
        rw [hneg]; omega
      · intro u hu
        have h := hsw u hu
        simp only [Series.sub, Series.smul] at h ⊢
        simp only [Bool.false_eq_true, ite_false, ite_true, Int.ofNat_zero, Int.ofNat_one]
        have : ((2 ^ s : Nat) : Int) = (2 ^ s : Int) := by simp
        rw [this] at h
        have hpos : (2 : Int) ^ s * (1 - 0) * leftNormed a₁ a₂ bs u = (2 : Int) ^ s * leftNormed a₁ a₂ bs u := by
          have : (2 : Int) ^ s * (1 - 0) = (2 : Int) ^ s := by omega
          rw [this]
        rw [hpos]; omega
      · intro u _; simp [Series.sub, Series.smul]
    have hrest := encodeBracketAux_magnus a₁ a₂ bs (s + 1) r₁ r₂ (by simpa using hlen)
    have hcomb := magnus_append_sub_eqMod (j := bs.length + 2)
      (Series.inIdeal_smul _ hln_in) (Series.inIdeal_smul _ hln_in) hbit hrest
    intro u hu
    have hc := hcomb u hu
    simp only [Series.add, Series.smul, bitsVal] at hc ⊢
    rw [hc]
    have hpow_succ : (2 : Int) ^ (s + 1) = (2 : Int) ^ s * 2 := by rw [Int.pow_succ]
    rw [hpow_succ]
    simp only [Int.natCast_add, Int.natCast_mul]
    rw [← Int.add_mul, Int.mul_assoc ((2 : Int) ^ s) 2, ← Int.mul_add]
    congr 2
    rw [Int.mul_sub]
    omega

theorem encodeBracket_magnus {q : Nat} (a₁ a₂ : Fin q) (bs : List (Fin q))
    (b₁ b₂ : List Bool) (hlen : b₁.length = b₂.length) :
    Series.EqMod (bs.length + 3)
      (Series.sub (magnus (encodeBracket a₁ a₂ bs b₁))
                  (magnus (encodeBracket a₁ a₂ bs b₂)))
      (Series.smul ((bitsVal b₁ : Int) - (bitsVal b₂ : Int)) (leftNormed a₁ a₂ bs)) := by
  have h := encodeBracketAux_magnus a₁ a₂ bs 0 b₁ b₂ hlen
  simpa [encodeBracket] using h

/-! ### 5. Layer 1 Encoder & Injectivity -/

def encodeLetterBlock {q : Nat} (hq : 2 ≤ q) (a : Fin q) (L : Nat) (bits : List Bool) : Word q :=
  let m := bitsVal bits
  let z0 : Fin q := ⟨0, by omega⟩
  List.replicate m a ++ List.replicate (2 ^ L - 1 - m) z0

theorem encodeLetterBlock_length {q : Nat} (hq : 2 ≤ q) (a : Fin q) (L : Nat)
    (bits : List Bool) (hlen : bits.length = L) :
    (encodeLetterBlock hq a L bits).length = 2 ^ L - 1 := by
  unfold encodeLetterBlock
  have hlt : bitsVal bits < 2 ^ L := by rw [← hlen]; exact bitsVal_lt_pow bits
  simp only [List.length_append, List.length_replicate]
  omega

theorem subseqCount_singleton_append {q : Nat} (c : Fin q) (w₁ w₂ : Word q) :
    subseqCount [c] (w₁ ++ w₂) = subseqCount [c] w₁ + subseqCount [c] w₂ := by
  simp [subseqCount_append, splits, subseqCount_nil_left, Nat.add_comm]

def encodeLayer1Aux {q : Nat} (hq : 2 ≤ q) (L : Nat) :
    List (Fin q) → List Bool → Word q
  | [], _ => []
  | a :: as, bits =>
    encodeLetterBlock hq a L (bits.take L) ++ encodeLayer1Aux hq L as (bits.drop L)

def nonzeroLetters (q : Nat) (hq : 2 ≤ q) : List (Fin q) :=
  (List.range (q - 1)).pmap (fun i hi => ⟨i + 1, by omega⟩) (fun i hi => by
    have := List.mem_range.mp hi; omega)

def encodeLayer1 {q : Nat} (hq : 2 ≤ q) (L : Nat) (bits : List Bool) : Word q :=
  encodeLayer1Aux hq L (nonzeroLetters q hq) bits

theorem nonzeroLetters_length (q : Nat) (hq : 2 ≤ q) :
    (nonzeroLetters q hq).length = q - 1 := by
  simp [nonzeroLetters]

theorem nonzeroLetters_nodup (q : Nat) (hq : 2 ≤ q) : (nonzeroLetters q hq).Nodup := by
  unfold nonzeroLetters
  have hnd_range : ∀ n : Nat, (List.range n).Nodup := by
    intro n
    induction n with
    | zero => exact List.nodup_nil
    | succ n ih =>
      rw [List.range_succ, List.nodup_append]
      refine ⟨ih, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
      intro x hx y hy heq
      simp only [List.mem_range] at hx
      simp only [List.mem_singleton] at hy
      omega
  have hpmap_nodup : ∀ (l : List Nat) (h : ∀ i ∈ l, i + 1 < q),
      l.Nodup → (l.pmap (fun i (hi : i + 1 < q) => (⟨i + 1, hi⟩ : Fin q)) h).Nodup := by
    intro l h hnd
    induction l with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.pmap]
      rw [List.nodup_cons]
      refine ⟨?_, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hnd.2⟩
      intro hmem
      rcases List.mem_pmap.mp hmem with ⟨y, hy, heq⟩
      have hxy : y = x := by
        have := congrArg Fin.val heq
        simp at this; omega
      exact hnd.1 (hxy ▸ hy)
  exact hpmap_nodup (List.range (q - 1)) (fun i hi => by have := List.mem_range.mp hi; omega) (hnd_range (q - 1))

theorem nonzeroLetters_ne_zero (q : Nat) (hq : 2 ≤ q) :
    ∀ a ∈ nonzeroLetters q hq, a.val ≠ 0 := by
  intro a ha
  rcases List.mem_pmap.mp ha with ⟨i, _, rfl⟩
  simp

theorem encodeLayer1Aux_length {q : Nat} (hq : 2 ≤ q) (L : Nat) :
    ∀ (as : List (Fin q)) (bits : List Bool), bits.length = as.length * L →
      (encodeLayer1Aux hq L as bits).length = as.length * (2 ^ L - 1)
  | [], _, _ => by simp [encodeLayer1Aux]
  | a :: as, bits, hlen => by
    simp only [encodeLayer1Aux, List.length_append, List.length_cons, Nat.succ_mul] at hlen ⊢
    have htk : (bits.take L).length = L := by simp; omega
    have hdr : (bits.drop L).length = as.length * L := by simp; omega
    rw [encodeLetterBlock_length hq a L (bits.take L) htk,
        encodeLayer1Aux_length hq L as (bits.drop L) hdr]
    omega

theorem encodeLayer1_length {q : Nat} (hq : 2 ≤ q) (L : Nat) (bits : List Bool)
    (hlen : bits.length = (q - 1) * L) :
    (encodeLayer1 hq L bits).length = (q - 1) * (2 ^ L - 1) := by
  unfold encodeLayer1
  have := encodeLayer1Aux_length hq L (nonzeroLetters q hq) bits
    (by rw [nonzeroLetters_length]; exact hlen)
  rw [nonzeroLetters_length] at this
  exact this

theorem subseqCount_encodeLayer1Aux_not_mem {q : Nat} (hq : 2 ≤ q) (L : Nat) (c : Fin q)
    (hc0 : c.val ≠ 0) :
    ∀ (as : List (Fin q)) (bits : List Bool), c ∉ as →
      subseqCount [c] (encodeLayer1Aux hq L as bits) = 0
  | [], _, _ => rfl
  | a :: as, bits, hnot => by
    simp only [encodeLayer1Aux, subseqCount_singleton_append, encodeLetterBlock,
      subseqCount_singleton_replicate]
    have hca : c ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hc_z0 : c ≠ (⟨0, by omega⟩ : Fin q) := fun h => hc0 (by rw [h])
    have hnot' : c ∉ as := fun h => hnot (List.mem_cons_of_mem _ h)
    simp [hca, hc_z0, subseqCount_encodeLayer1Aux_not_mem hq L c hc0 as (bits.drop L) hnot']

theorem encodeLayer1Aux_inj_of_eqMod2 {q : Nat} (hq : 2 ≤ q) (L : Nat) :
    ∀ (as : List (Fin q)) (b₁ b₂ : List Bool),
      as.Nodup → (∀ a ∈ as, a.val ≠ 0) →
      b₁.length = as.length * L → b₂.length = as.length * L →
      Series.EqMod 2 (magnus (encodeLayer1Aux hq L as b₁)) (magnus (encodeLayer1Aux hq L as b₂)) →
      b₁ = b₂
  | [], b₁, b₂, _, _, h1, h2, _ => by
    cases b₁ <;> cases b₂ <;> simp at h1 h2 ⊢
  | a :: as, b₁, b₂, hnd, hnz, h1, h2, heq => by
    rw [List.nodup_cons] at hnd
    have ha0 : a.val ≠ 0 := hnz a (List.mem_cons_self ..)
    have ha_z0 : a ≠ (⟨0, by omega⟩ : Fin q) := fun h => ha0 (by rw [h])
    -- Evaluate EqMod 2 at `[a]` to recover `b₁.take L = b₂.take L`!
    have hma := heq [a] (by simp)
    simp only [encodeLayer1Aux, magnus, subseqCount_singleton_append, encodeLetterBlock,
      subseqCount_singleton_replicate, ite_true, ha_z0, ite_false,
      subseqCount_encodeLayer1Aux_not_mem hq L a ha0 as _ hnd.1, Nat.add_zero] at hma
    have hval_eq : bitsVal (b₁.take L) = bitsVal (b₂.take L) := by omega
    have htk1 : (b₁.take L).length = L := by simp at h1 ⊢; rw [Nat.succ_mul] at h1; omega
    have htk2 : (b₂.take L).length = L := by simp at h2 ⊢; rw [Nat.succ_mul] at h2; omega
    have htake_eq : b₁.take L = b₂.take L := bitsVal_inj (by omega) hval_eq
    -- Left-cancel the identical first block!
    simp only [encodeLayer1Aux, htake_eq, magnus_append] at heq
    have htail_eqMod := eqMod_mul_left_cancel (encodeLetterBlock hq a L (b₂.take L)) 2 heq
    have hdr1 : (b₁.drop L).length = as.length * L := by
      simp only [List.length_drop, h1, List.length_cons, Nat.succ_mul]; omega
    have hdr2 : (b₂.drop L).length = as.length * L := by
      simp only [List.length_drop, h2, List.length_cons, Nat.succ_mul]; omega
    have hdrop_eq := encodeLayer1Aux_inj_of_eqMod2 hq L as (b₁.drop L) (b₂.drop L)
      hnd.2 (fun x hx => hnz x (List.mem_cons_of_mem _ hx)) hdr1 hdr2 htail_eqMod
    rw [← List.take_append_drop L b₁, ← List.take_append_drop L b₂, htake_eq, hdrop_eq]

theorem encodeLayer1_inj_of_eqMod2 {q : Nat} (hq : 2 ≤ q) (L : Nat)
    (b₁ b₂ : List Bool) (h1 : b₁.length = (q - 1) * L) (h2 : b₂.length = (q - 1) * L)
    (heq : Series.EqMod 2 (magnus (encodeLayer1 hq L b₁)) (magnus (encodeLayer1 hq L b₂))) :
    b₁ = b₂ :=
  encodeLayer1Aux_inj_of_eqMod2 hq L (nonzeroLetters q hq) b₁ b₂
    (nonzeroLetters_nodup q hq) (nonzeroLetters_ne_zero q hq)
    (by rw [nonzeroLetters_length]; exact h1) (by rw [nonzeroLetters_length]; exact h2) heq

/-! ### 6. Layer `j ≥ 2` Encoder & Injectivity -/

def encodeLayerJ {q : Nat} (j L : Nat) :
    List (Fin q × Fin q × List (Fin q)) → List Bool → Word q
  | [], _ => []
  | (a₁, a₂, bs) :: rest, bits =>
    encodeBracket a₁ a₂ bs (bits.take (j * L)) ++ encodeLayerJ j L rest (bits.drop (j * L))

def layerDiffs (j L : Nat) :
    List (Fin q × Fin q × List (Fin q)) → List Bool → List Bool → List Int
  | [], _, _ => []
  | _ :: rest, b₁, b₂ =>
    ((bitsVal (b₁.take (j * L)) : Int) - (bitsVal (b₂.take (j * L)) : Int)) ::
      layerDiffs j L rest (b₁.drop (j * L)) (b₂.drop (j * L))

theorem layerDiffs_length {q : Nat} (j L : Nat) :
    ∀ (B : List (Fin q × Fin q × List (Fin q))) (b₁ b₂ : List Bool),
      (layerDiffs j L B b₁ b₂).length = B.length
  | [], _, _ => rfl
  | _ :: rest, b₁, b₂ => by
    simp [layerDiffs, layerDiffs_length j L rest]

theorem encodeLayerJ_length {q : Nat} (j L : Nat) :
    ∀ (B : List (Fin q × Fin q × List (Fin q))) (bits : List Bool),
      (∀ t ∈ B, t.2.2.length + 2 = j) →
      bits.length = B.length * (j * L) →
      (encodeLayerJ j L B bits).length = B.length * (K_exact j * (2 ^ L - 1))
  | [], _, _, _ => by simp [encodeLayerJ]
  | (a₁, a₂, bs) :: rest, bits, hdeg, hlen => by
    simp only [encodeLayerJ, List.length_append, List.length_cons, Nat.succ_mul] at hlen ⊢
    have hbs : bs.length + 2 = j := hdeg (a₁, a₂, bs) (List.mem_cons_self ..)
    have htk : (bits.take (j * L)).length = (bs.length + 2) * L := by
      simp only [List.length_take, hbs]; omega
    have hdr : (bits.drop (j * L)).length = rest.length * (j * L) := by
      simp only [List.length_drop]; omega
    rw [encodeBracket_length a₁ a₂ bs L (bits.take (j * L)) htk, hbs,
        encodeLayerJ_length j L rest (bits.drop (j * L))
          (fun t ht => hdeg t (List.mem_cons_of_mem _ ht)) hdr]
    omega

theorem encodeLayerJ_magnus {q : Nat} (j L : Nat) :
    ∀ (B : List (Fin q × Fin q × List (Fin q))) (b₁ b₂ : List Bool),
      (∀ t ∈ B, t.2.2.length + 2 = j) →
      b₁.length = B.length * (j * L) → b₂.length = B.length * (j * L) →
      Series.EqMod (j + 1)
        (Series.sub (magnus (encodeLayerJ j L B b₁)) (magnus (encodeLayerJ j L B b₂)))
        (linComb (layerDiffs j L B b₁ b₂) (B.map (fun t => leftNormed t.1 t.2.1 t.2.2)))
  | [], _, _, _, _, _ => by
    intro u _; simp [encodeLayerJ, layerDiffs, linComb, Series.sub, Series.zero]
  | (a₁, a₂, bs) :: rest, b₁, b₂, hdeg, h1, h2 => by
    simp only [encodeLayerJ, layerDiffs, List.map_cons, linComb]
    have hbs : bs.length + 2 = j := hdeg (a₁, a₂, bs) (List.mem_cons_self ..)
    have htk1 : (b₁.take (j * L)).length = j * L := by
      simp only [List.length_take, h1, List.length_cons, Nat.succ_mul]; omega
    have htk2 : (b₂.take (j * L)).length = j * L := by
      simp only [List.length_take, h2, List.length_cons, Nat.succ_mul]; omega
    have hdr1 : (b₁.drop (j * L)).length = rest.length * (j * L) := by
      simp only [List.length_drop, h1, List.length_cons, Nat.succ_mul]; omega
    have hdr2 : (b₂.drop (j * L)).length = rest.length * (j * L) := by
      simp only [List.length_drop, h2, List.length_cons, Nat.succ_mul]; omega
    have hhead : Series.EqMod (j + 1)
        (Series.sub (magnus (encodeBracket a₁ a₂ bs (b₁.take (j * L))))
                    (magnus (encodeBracket a₁ a₂ bs (b₂.take (j * L)))))
        (Series.smul ((bitsVal (b₁.take (j * L)) : Int) - (bitsVal (b₂.take (j * L)) : Int))
          (leftNormed a₁ a₂ bs)) := by
      have h := encodeBracket_magnus a₁ a₂ bs (b₁.take (j * L)) (b₂.take (j * L)) (by omega)
      exact Series.eqMod_of_le (by omega) h
    have htail := encodeLayerJ_magnus j L rest (b₁.drop (j * L)) (b₂.drop (j * L))
      (fun t ht => hdeg t (List.mem_cons_of_mem _ ht)) hdr1 hdr2
    have hhead_in : Series.InIdeal j
        (Series.smul ((bitsVal (b₁.take (j * L)) : Int) - (bitsVal (b₂.take (j * L)) : Int))
          (leftNormed a₁ a₂ bs)) :=
      Series.inIdeal_smul _ (Series.inIdeal_of_le (by omega) (leftNormed_inIdeal a₁ a₂ bs))
    have htail_in : Series.InIdeal j
        (linComb (layerDiffs j L rest (b₁.drop (j * L)) (b₂.drop (j * L)))
          (rest.map (fun t => leftNormed t.1 t.2.1 t.2.2))) := by
      have hlin_in : ∀ (cs : List Int) (fs : List (Series q)),
          (∀ f ∈ fs, Series.InIdeal j f) → Series.InIdeal j (linComb cs fs) := by
        intro cs fs hfs
        induction cs generalizing fs with
        | nil => cases fs <;> exact fun _ _ => rfl
        | cons c cs' ih =>
          cases fs with
          | nil => exact fun _ _ => rfl
          | cons f fs' =>
            exact Series.inIdeal_add
              (Series.inIdeal_smul c (hfs f (List.mem_cons_self ..)))
              (ih fs' (fun g hg => hfs g (List.mem_cons_of_mem _ hg)))
      apply hlin_in
      intro f hf
      rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
      have htd := hdeg t (List.mem_cons_of_mem _ ht)
      exact Series.inIdeal_of_le (by omega) (leftNormed_inIdeal t.1 t.2.1 t.2.2)
    exact magnus_append_sub_eqMod hhead_in htail_in hhead htail

theorem encodeLayerJ_eqMod_below {q : Nat} (j L : Nat)
    (B : List (Fin q × Fin q × List (Fin q))) (b₁ b₂ : List Bool)
    (hdeg : ∀ t ∈ B, t.2.2.length + 2 = j)
    (h1 : b₁.length = B.length * (j * L)) (h2 : b₂.length = B.length * (j * L)) :
    Series.EqMod j (magnus (encodeLayerJ j L B b₁)) (magnus (encodeLayerJ j L B b₂)) := by
  have hm := encodeLayerJ_magnus j L B b₁ b₂ hdeg h1 h2
  rw [Series.eqMod_iff_sub_inIdeal]
  intro u hu
  rw [hm u (Nat.lt_succ_of_lt hu)]
  have hlin_in : ∀ (cs : List Int) (fs : List (Series q)),
      (∀ f ∈ fs, Series.InIdeal j f) → Series.InIdeal j (linComb cs fs) := by
    intro cs fs hfs
    induction cs generalizing fs with
    | nil => cases fs <;> exact fun _ _ => rfl
    | cons c cs' ih =>
      cases fs with
      | nil => exact fun _ _ => rfl
      | cons f fs' =>
        exact Series.inIdeal_add
          (Series.inIdeal_smul c (hfs f (List.mem_cons_self ..)))
          (ih fs' (fun g hg => hfs g (List.mem_cons_of_mem _ hg)))
  apply hlin_in _ _ (fun f hf => ?_) u hu
  rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
  have htd := hdeg t ht
  exact Series.inIdeal_of_le (by omega) (leftNormed_inIdeal t.1 t.2.1 t.2.2)

theorem encodeLayerJ_inj_of_eqMod {q : Nat} (j L : Nat)
    (B : List (Fin q × Fin q × List (Fin q))) (b₁ b₂ : List Bool)
    (hdeg : ∀ t ∈ B, t.2.2.length + 2 = j)
    (hind : ZLinIndep (B.map (fun t => leftNormed t.1 t.2.1 t.2.2)))
    (h1 : b₁.length = B.length * (j * L)) (h2 : b₂.length = B.length * (j * L))
    (heq : Series.EqMod (j + 1) (magnus (encodeLayerJ j L B b₁)) (magnus (encodeLayerJ j L B b₂))) :
    b₁ = b₂ := by
  have hm := encodeLayerJ_magnus j L B b₁ b₂ hdeg h1 h2
  -- Show `linComb (layerDiffs ...) (B.map ...) u = 0` for ALL words `u`!
  have hall_zero : ∀ u : Word q,
      linComb (layerDiffs j L B b₁ b₂) (B.map (fun t => leftNormed t.1 t.2.1 t.2.2)) u = 0 := by
    intro u
    by_cases hlen : u.length = j
    · have hu : u.length < j + 1 := by omega
      rw [← hm u hu]
      exact Series.eqMod_iff_sub_inIdeal.mp heq u hu
    · have hlin_homog : ∀ (cs : List Int) (fs : List (Series q)),
          (∀ f ∈ fs, f u = 0) → linComb cs fs u = 0 := by
        intro cs fs hfs
        induction cs generalizing fs with
        | nil => cases fs <;> rfl
        | cons c cs' ih =>
          cases fs with
          | nil => rfl
          | cons f fs' =>
            simp only [linComb, Series.add, Series.smul, hfs f (List.mem_cons_self ..),
              Int.mul_zero, Int.zero_add]
            exact ih fs' (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
      apply hlin_homog
      intro f hf
      rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
      have htd := hdeg t ht
      exact leftNormed_homog t.1 t.2.1 t.2.2 u (by omega)
  have hdiffs_zero : ∀ c ∈ layerDiffs j L B b₁ b₂, c = 0 :=
    hind (layerDiffs j L B b₁ b₂) (by rw [layerDiffs_length, List.length_map]) hall_zero
  -- Recover b₁ = b₂ chunk-by-chunk from `hdiffs_zero`!
  clear hm hall_zero hind heq hdeg
  induction B generalizing b₁ b₂ with
  | nil => cases b₁ <;> cases b₂ <;> simp at h1 h2 ⊢
  | cons _ rest ih =>
    have hc0 : (bitsVal (b₁.take (j * L)) : Int) - (bitsVal (b₂.take (j * L)) : Int) = 0 :=
      hdiffs_zero _ (List.mem_cons_self ..)
    have hval_eq : bitsVal (b₁.take (j * L)) = bitsVal (b₂.take (j * L)) := by omega
    have htk1 : (b₁.take (j * L)).length = j * L := by
      simp only [List.length_take, h1, List.length_cons, Nat.succ_mul]; omega
    have htk2 : (b₂.take (j * L)).length = j * L := by
      simp only [List.length_take, h2, List.length_cons, Nat.succ_mul]; omega
    have htake_eq : b₁.take (j * L) = b₂.take (j * L) := bitsVal_inj (by omega) hval_eq
    have hdr1 : (b₁.drop (j * L)).length = rest.length * (j * L) := by
      simp only [List.length_drop, h1, List.length_cons, Nat.succ_mul]; omega
    have hdr2 : (b₂.drop (j * L)).length = rest.length * (j * L) := by
      simp only [List.length_drop, h2, List.length_cons, Nat.succ_mul]; omega
    have hdrop_eq := ih (b₁.drop (j * L)) (b₂.drop (j * L)) hdr1 hdr2
      (fun c hc => hdiffs_zero c (List.mem_cons_of_mem _ hc))
    rw [← List.take_append_drop (j * L) b₁, ← List.take_append_drop (j * L) b₂, htake_eq, hdrop_eq]

/-! ### 7. Multi-Layer Encoder (Layers `2 .. k`) & Full Main Theorem -/

/-- Noncomputable choice of the `L_q(j)` left-normed basis brackets from Node 3. -/
noncomputable def basisOf (q j : Nat) (hj : 2 ≤ j) : List (Fin q × Fin q × List (Fin q)) :=
  Classical.choose (exists_leftNormed_basis q j hj)

theorem basisOf_spec (q j : Nat) (hj : 2 ≤ j) :
    (basisOf q j hj).length = L_q q j ∧
    (∀ t ∈ basisOf q j hj, t.2.2.length + 2 = j) ∧
    ZLinIndep ((basisOf q j hj).map (fun t => leftNormed t.1 t.2.1 t.2.2)) :=
  Classical.choose_spec (exists_leftNormed_basis q j hj)

def higherBits (q L : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | j, count + 1 => j * L_q q j * L + higherBits q L (j + 1) count

def higherLen (q L : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | j, count + 1 => L_q q j * (K_exact j * (2 ^ L - 1)) + higherLen q L (j + 1) count

noncomputable def encodeHigherLayers (q L : Nat) :
    (j : Nat) → (2 ≤ j) → (count : Nat) → List Bool → Word q
  | _, _, 0, _ => []
  | j, hj, count + 1, bits =>
    let chunk := j * L_q q j * L
    encodeLayerJ j L (basisOf q j hj) (bits.take chunk) ++
      encodeHigherLayers q L (j + 1) (by omega) count (bits.drop chunk)

theorem encodeHigherLayers_length (q L : Nat) :
    ∀ (j : Nat) (hj : 2 ≤ j) (count : Nat) (bits : List Bool),
      bits.length = higherBits q L j count →
      (encodeHigherLayers q L j hj count bits).length = higherLen q L j count
  | _, _, 0, _, _ => rfl
  | j, hj, count + 1, bits, hlen => by
    simp only [encodeHigherLayers, List.length_append, higherLen, higherBits] at hlen ⊢
    have hsp := basisOf_spec q j hj
    have htk : (bits.take (j * L_q q j * L)).length = (basisOf q j hj).length * (j * L) := by
      simp only [List.length_take, hsp.1]
      have hm : j * L_q q j * L = L_q q j * (j * L) := by
        rw [Nat.mul_comm j (L_q q j), Nat.mul_assoc]
      omega
    have hdr : (bits.drop (j * L_q q j * L)).length = higherBits q L (j + 1) count := by
      simp only [List.length_drop]; omega
    rw [encodeLayerJ_length j L (basisOf q j hj) _ hsp.2.1 htk, hsp.1,
        encodeHigherLayers_length q L (j + 1) (by omega) count _ hdr]

theorem encodeHigherLayers_eqMod_below (q L : Nat) :
    ∀ (j : Nat) (hj : 2 ≤ j) (count : Nat) (b₁ b₂ : List Bool),
      b₁.length = higherBits q L j count → b₂.length = higherBits q L j count →
      Series.EqMod j
        (magnus (encodeHigherLayers q L j hj count b₁))
        (magnus (encodeHigherLayers q L j hj count b₂))
  | _, _, 0, _, _, _, _ => Series.eqMod_refl _ _
  | j, hj, count + 1, b₁, b₂, h1, h2 => by
    simp only [encodeHigherLayers, magnus_append]
    simp only [higherBits] at h1 h2
    have hsp := basisOf_spec q j hj
    have hm : j * L_q q j * L = L_q q j * (j * L) := by
      rw [Nat.mul_comm j (L_q q j), Nat.mul_assoc]
    have htk1 : (b₁.take (j * L_q q j * L)).length = (basisOf q j hj).length * (j * L) := by
      simp only [List.length_take, hsp.1]; omega
    have htk2 : (b₂.take (j * L_q q j * L)).length = (basisOf q j hj).length * (j * L) := by
      simp only [List.length_take, hsp.1]; omega
    have hdr1 : (b₁.drop (j * L_q q j * L)).length = higherBits q L (j + 1) count := by
      simp only [List.length_drop]; omega
    have hdr2 : (b₂.drop (j * L_q q j * L)).length = higherBits q L (j + 1) count := by
      simp only [List.length_drop]; omega
    have hhead := encodeLayerJ_eqMod_below j L (basisOf q j hj) _ _ hsp.2.1 htk1 htk2
    have htail := Series.eqMod_of_le (Nat.le_succ j)
      (encodeHigherLayers_eqMod_below q L (j + 1) (by omega) count _ _ hdr1 hdr2)
    exact Series.eqMod_mul hhead htail

theorem encodeHigherLayers_inj (q L : Nat) :
    ∀ (j : Nat) (hj : 2 ≤ j) (count : Nat) (b₁ b₂ : List Bool),
      b₁.length = higherBits q L j count → b₂.length = higherBits q L j count →
      Series.EqMod (j + count)
        (magnus (encodeHigherLayers q L j hj count b₁))
        (magnus (encodeHigherLayers q L j hj count b₂)) →
      b₁ = b₂
  | _, _, 0, b₁, b₂, h1, h2, _ => by
    simp only [higherBits] at h1 h2
    cases b₁ <;> cases b₂ <;> simp at h1 h2 ⊢
  | j, hj, count + 1, b₁, b₂, h1, h2, heq => by
    simp only [higherBits] at h1 h2
    have hsp := basisOf_spec q j hj
    have hm : j * L_q q j * L = L_q q j * (j * L) := by
      rw [Nat.mul_comm j (L_q q j), Nat.mul_assoc]
    have htk1 : (b₁.take (j * L_q q j * L)).length = (basisOf q j hj).length * (j * L) := by
      simp only [List.length_take, hsp.1]; omega
    have htk2 : (b₂.take (j * L_q q j * L)).length = (basisOf q j hj).length * (j * L) := by
      simp only [List.length_take, hsp.1]; omega
    have hdr1 : (b₁.drop (j * L_q q j * L)).length = higherBits q L (j + 1) count := by
      simp only [List.length_drop]; omega
    have hdr2 : (b₂.drop (j * L_q q j * L)).length = higherBits q L (j + 1) count := by
      simp only [List.length_drop]; omega
    -- Step 1: Truncate to `EqMod (j + 1)`. The tail agrees mod `I^{j+1}`, so right-cancel it!
    have heq_j1 : Series.EqMod (j + 1)
        (magnus (encodeHigherLayers q L j hj (count + 1) b₁))
        (magnus (encodeHigherLayers q L j hj (count + 1) b₂)) :=
      Series.eqMod_of_le (by omega) heq
    simp only [encodeHigherLayers, magnus_append] at heq_j1
    have htail_j1 := encodeHigherLayers_eqMod_below q L (j + 1) (by omega) count _ _ hdr1 hdr2
    have hhead_mul : Series.EqMod (j + 1)
        (Series.mul (magnus (encodeLayerJ j L (basisOf q j hj) (b₁.take (j * L_q q j * L))))
                    (magnus (encodeHigherLayers q L (j + 1) (by omega) count (b₂.drop (j * L_q q j * L)))))
        (Series.mul (magnus (encodeLayerJ j L (basisOf q j hj) (b₂.take (j * L_q q j * L))))
                    (magnus (encodeHigherLayers q L (j + 1) (by omega) count (b₂.drop (j * L_q q j * L))))) :=
      Series.eqMod_trans
        (Series.eqMod_mul (Series.eqMod_refl _ _) (Series.eqMod_symm htail_j1))
        heq_j1
    have hhead_eqMod := eqMod_mul_right_cancel _ (j + 1) hhead_mul
    have htake_eq := encodeLayerJ_inj_of_eqMod j L (basisOf q j hj) _ _ hsp.2.1 hsp.2.2 htk1 htk2 hhead_eqMod
    -- Step 2: Prefix is identical; left-cancel it from `heq` and apply IH!
    simp only [encodeHigherLayers, htake_eq, magnus_append] at heq
    have htail_full := eqMod_mul_left_cancel _ (j + (count + 1)) heq
    have hdrop_eq := encodeHigherLayers_inj q L (j + 1) (by omega) count _ _ hdr1 hdr2
      (Series.eqMod_of_le (by omega) htail_full)
    rw [← List.take_append_drop (j * L_q q j * L) b₁,
        ← List.take_append_drop (j * L_q q j * L) b₂, htake_eq, hdrop_eq]

theorem higherBits_eq_sum (q L : Nat) :
    ∀ (j count : Nat),
      higherBits q L j count =
        ((List.range count).map (fun i => (j + i) * L_q q (j + i))).sum * L
  | _, 0 => by simp [higherBits]
  | j, count + 1 => by
    rw [range_succ_eq_zero_cons count, List.map_cons, List.sum_cons, List.map_map, Nat.add_mul]
    simp only [higherBits, Nat.add_zero, Function.comp_def]
    rw [higherBits_eq_sum q L (j + 1) count]
    congr 2
    apply list_sum_map_congr_nat
    intro i _
    have hadd : j + (i + 1) = j + 1 + i := by omega
    rw [hadd]

theorem higherLen_eq_sum (q L : Nat) :
    ∀ (j count : Nat),
      higherLen q L j count =
        ((List.range count).map (fun i => L_q q (j + i) * K_exact (j + i))).sum * (2 ^ L - 1)
  | _, 0 => by simp [higherLen]
  | j, count + 1 => by
    rw [range_succ_eq_zero_cons count, List.map_cons, List.sum_cons, List.map_map, Nat.add_mul]
    simp only [higherLen, Nat.add_zero, Function.comp_def, Nat.mul_assoc]
    rw [higherLen_eq_sum q L (j + 1) count]
    congr 2
    apply list_sum_map_congr_nat
    intro i _
    have hadd : j + (i + 1) = j + 1 + i := by omega
    rw [hadd]

/-- Full dyadic multi-layer encoder `Φ_{q,k,L,n} : (Fin (E_q q k * L) → Bool) → Word q`. -/
noncomputable def fullEncode (q k L n : Nat) (hq : 2 ≤ q)
    (x : Fin (E_q q k * L) → Bool) : Word q :=
  let bits := List.ofFn x
  let l1 := encodeLayer1 hq L (bits.take ((q - 1) * L))
  let lHi := encodeHigherLayers q L 2 (Nat.le_refl 2) (k - 1) (bits.drop ((q - 1) * L))
  let pad := List.replicate (n - C_qk q k * (2 ^ L - 1)) (⟨0, by omega⟩ : Fin q)
  l1 ++ lHi ++ pad

/-- **MAIN THEOREM (Unconditional Resolution of Nilforoushan–Parvaresh Conjecture 8.1)**:
    For every alphabet size `q ≥ 2`, subsequence length `k ≥ 1`, dyadic scale `L ≥ 1`,
    and word length `n ≥ C_qk q k * (2 ^ L - 1)`:
    1. Every encoded word `fullEncode q k L n hq x` has exact length `n`.
    2. Distinct bitstrings `x ≠ y` in `Fin (E_q q k * L) → Bool` produce words with
       **distinct length-`k` decks** (`DeckEq k (Φ x) (Φ y) → x = y`).
    Hence `D_{q,k}(n) ≥ 2 ^ (E_q q k * L)` unconditionally for all `q ≥ 2, k ≥ 1`. -/
theorem universal_kdeck_lower_bound (q k L n : Nat)
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hn : C_qk q k * (2 ^ L - 1) ≤ n) :
    (∀ x : Fin (E_q q k * L) → Bool, (fullEncode q k L n hq x).length = n) ∧
    (∀ x y : Fin (E_q q k * L) → Bool,
      DeckEq k (fullEncode q k L n hq x) (fullEncode q k L n hq y) → x = y) := by
  have hbits_split : E_q q k * L = (q - 1) * L + higherBits q L 2 (k - 1) := by
    unfold E_q
    rw [Nat.add_mul, higherBits_eq_sum q L 2 (k - 1)]
    congr 2
    apply list_sum_map_congr_nat
    intro i _
    have : 2 + i = i + 2 := by omega
    rw [this]
  have hlen_split : C_qk q k * (2 ^ L - 1) = (q - 1) * (2 ^ L - 1) + higherLen q L 2 (k - 1) := by
    unfold C_qk
    rw [Nat.add_mul, higherLen_eq_sum q L 2 (k - 1)]
    congr 2
    apply list_sum_map_congr_nat
    intro i _
    have : 2 + i = i + 2 := by omega
    rw [this]
  have hlen_eq : ∀ x : Fin (E_q q k * L) → Bool, (fullEncode q k L n hq x).length = n := by
    intro x
    unfold fullEncode
    simp only [List.length_append, List.length_replicate]
    have hof : (List.ofFn x).length = E_q q k * L := List.length_ofFn
    have htk : ((List.ofFn x).take ((q - 1) * L)).length = (q - 1) * L := by
      simp only [List.length_take, hof, hbits_split]; omega
    have hdr : ((List.ofFn x).drop ((q - 1) * L)).length = higherBits q L 2 (k - 1) := by
      simp only [List.length_drop, hof, hbits_split]; omega
    rw [encodeLayer1_length hq L _ htk,
        encodeHigherLayers_length q L 2 (Nat.le_refl 2) (k - 1) _ hdr]
    omega
  refine ⟨hlen_eq, fun x y hdeck => ?_⟩
  -- Step 0: Prove `k ≤ n` from `C_qk q k * (2^L - 1) ≤ n` and apply Manvel's length-k reduction!
  have hpow_ge : 1 ≤ 2 ^ L - 1 := by
    have h2 : 2 ≤ 2 ^ L := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
    omega
  have hk_le_n : k ≤ n := by
    have h1 := k_le_C_qk hq hk
    have h2 : C_qk q k * 1 ≤ C_qk q k * (2 ^ L - 1) := Nat.mul_le_mul_left _ hpow_ge
    omega
  have heq_full : Series.EqMod (k + 1)
      (magnus (fullEncode q k L n hq x)) (magnus (fullEncode q k L n hq y)) :=
    deckEq_implies_eqMod k _ _ (by rw [hlen_eq x, hlen_eq y]) (by rw [hlen_eq x]; exact hk_le_n) hdeck
  -- Right-cancel the identical `0`-padding!
  unfold fullEncode at heq_full
  simp only [magnus_append] at heq_full
  have heq_unpad := eqMod_mul_right_cancel _ (k + 1) heq_full
  let bx := List.ofFn x
  let by_ := List.ofFn y
  have hbx_len : bx.length = E_q q k * L := List.length_ofFn
  have hby_len : by_.length = E_q q k * L := List.length_ofFn
  have htkx : (bx.take ((q - 1) * L)).length = (q - 1) * L := by
    simp only [List.length_take, hbx_len, hbits_split]; omega
  have htky : (by_.take ((q - 1) * L)).length = (q - 1) * L := by
    simp only [List.length_take, hby_len, hbits_split]; omega
  have hdrx : (bx.drop ((q - 1) * L)).length = higherBits q L 2 (k - 1) := by
    simp only [List.length_drop, hbx_len, hbits_split]; omega
  have hdry : (by_.drop ((q - 1) * L)).length = higherBits q L 2 (k - 1) := by
    simp only [List.length_drop, hby_len, hbits_split]; omega
  -- Step 1: Truncate to `EqMod 2`, cancel higher layers (which agree mod `I^2`), recover Layer 1!
  have heq2 : Series.EqMod 2
      (Series.mul (magnus (encodeLayer1 hq L (bx.take ((q - 1) * L))))
                  (magnus (encodeHigherLayers q L 2 (Nat.le_refl 2) (k - 1) (bx.drop ((q - 1) * L)))))
      (Series.mul (magnus (encodeLayer1 hq L (by_.take ((q - 1) * L))))
                  (magnus (encodeHigherLayers q L 2 (Nat.le_refl 2) (k - 1) (by_.drop ((q - 1) * L))))) :=
    Series.eqMod_of_le (by omega) heq_unpad
  have hhi2 := encodeHigherLayers_eqMod_below q L 2 (Nat.le_refl 2) (k - 1) _ _ hdrx hdry
  have hl1_mul := Series.eqMod_trans
    (Series.eqMod_mul (Series.eqMod_refl _ _) (Series.eqMod_symm hhi2)) heq2
  have hl1_eqMod := eqMod_mul_right_cancel _ 2 hl1_mul
  have htake_eq : bx.take ((q - 1) * L) = by_.take ((q - 1) * L) :=
    encodeLayer1_inj_of_eqMod2 hq L _ _ htkx htky hl1_eqMod
  -- Step 2: Left-cancel identical Layer 1 prefix, recover Layers `2 .. k`!
  rw [htake_eq] at heq_unpad
  have hhi_full := eqMod_mul_left_cancel _ (k + 1) heq_unpad
  have hdrop_eq : bx.drop ((q - 1) * L) = by_.drop ((q - 1) * L) :=
    encodeHigherLayers_inj q L 2 (Nat.le_refl 2) (k - 1) _ _ hdrx hdry
      (Series.eqMod_of_le (by omega) hhi_full)
  -- Step 3: Reassemble `List.ofFn x = List.ofFn y` → `x = y`!
  have hlist_eq : List.ofFn x = List.ofFn y := by
    show bx = by_
    rw [← List.take_append_drop ((q - 1) * L) bx,
        ← List.take_append_drop ((q - 1) * L) by_, htake_eq, hdrop_eq]
  funext i
  have hget := congrArg (fun l : List Bool => l[i.val]?) hlist_eq
  simpa [List.getElem?_ofFn] using hget

/-! ### 8. Cardinality Corollary: `2 ^ (E_q q k * L)` Pairwise `k`-Deck-Distinct Words -/

/-- All bitstrings of length `m`. -/
def allBitLists : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allBitLists m).map (false :: ·) ++ (allBitLists m).map (true :: ·)

theorem allBitLists_length : ∀ m : Nat, (allBitLists m).length = 2 ^ m
  | 0 => rfl
  | m + 1 => by
    simp only [allBitLists, List.length_append, List.length_map, allBitLists_length m, Nat.pow_succ]
    omega

theorem allBitLists_nodup : ∀ m : Nat, (allBitLists m).Nodup
  | 0 => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | m + 1 => by
    simp only [allBitLists]
    rw [List.nodup_append]
    refine ⟨(allBitLists_nodup m).map (false :: ·) (fun _ _ hne heq => hne (by injection heq)),
            (allBitLists_nodup m).map (true :: ·) (fun _ _ hne heq => hne (by injection heq)), ?_⟩
    intro x hx y hy heq
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    cases heq

theorem allBitLists_elem_length : ∀ {m : Nat} {bs : List Bool}, bs ∈ allBitLists m → bs.length = m
  | 0, bs, h => by simp only [allBitLists, List.mem_singleton] at h; subst h; rfl
  | m + 1, bs, h => by
    simp only [allBitLists, List.mem_append, List.mem_map] at h
    rcases h with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ <;> simp [allBitLists_elem_length hl]

/-- **Explicit Cardinality Corollary**:
    For all `q ≥ 2`, `k ≥ 1`, `L ≥ 1`, `n ≥ C_qk q k * (2 ^ L - 1)`, there exists a list `W`
    of `2 ^ (E_q q k * L)` words in `Word q`, all of length `n`, that are pairwise `k`-deck-distinct. -/
theorem universal_kdeck_cardinality_lower_bound (q k L n : Nat)
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hn : C_qk q k * (2 ^ L - 1) ≤ n) :
    ∃ W : List (Word q),
      W.length = 2 ^ (E_q q k * L) ∧
      (∀ w ∈ W, w.length = n) ∧
      W.Pairwise (fun w₁ w₂ => ¬ DeckEq k w₁ w₂) := by
  have hmain := universal_kdeck_lower_bound q k L n hq hk hL hn
  let toFn : List Bool → Fin (E_q q k * L) → Bool :=
    fun bs i => bs.getD i.val false
  let W := (allBitLists (E_q q k * L)).map (fun bs => fullEncode q k L n hq (toFn bs))
  refine ⟨W, by simp [W, allBitLists_length], fun w hw => ?_, ?_⟩
  · rcases List.mem_map.mp hw with ⟨bs, _, rfl⟩
    exact hmain.1 (toFn bs)
  · have hpw : ∀ (l : List (List Bool)),
        l.Nodup → (∀ bs ∈ l, bs.length = E_q q k * L) →
        (l.map (fun bs => fullEncode q k L n hq (toFn bs))).Pairwise
          (fun w₁ w₂ => ¬ DeckEq k w₁ w₂) := by
      intro l hnd hlens
      induction l with
      | nil => exact List.Pairwise.nil
      | cons a as ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.pairwise_cons]
        refine ⟨fun w hw hdeck => ?_, ih hnd.2 (fun bs hbs => hlens bs (List.mem_cons_of_mem _ hbs))⟩
        rcases List.mem_map.mp hw with ⟨b, hb, rfl⟩
        have hfn_eq : toFn a = toFn b := hmain.2 (toFn a) (toFn b) hdeck
        have ha_len := hlens a (List.mem_cons_self ..)
        have hb_len := hlens b (List.mem_cons_of_mem _ hb)
        have hab : a = b := by
          apply List.ext_getElem (by omega)
          intro i hi1 hi2
          have hf := congrFun hfn_eq ⟨i, by omega⟩
          simp only [toFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
            List.getElem?_eq_getElem hi2, Option.getD_some] at hf
          exact hf
        exact hnd.1 (hab ▸ hb)
    exact hpw (allBitLists (E_q q k * L)) (allBitLists_nodup _) (fun _ h => allBitLists_elem_length h)

end UniversalKDeck
