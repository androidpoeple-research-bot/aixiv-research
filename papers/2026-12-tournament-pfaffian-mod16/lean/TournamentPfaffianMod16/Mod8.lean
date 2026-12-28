import TournamentPfaffianMod16.Core

namespace TournamentPfaffianMod16

/-! ### Helper lemmas for index skipping, `delTwo`, and `finSum` -/

/-- Order-preserving lift used by `delTwo` to skip two indices `u < v`. -/
def delTwoLift {n : Nat} (u v : Fin (n + 2)) (i : Fin n) : Fin (n + 2) :=
  if i.val < u.val then ⟨i.val, by omega⟩
  else if i.val + 1 < v.val then ⟨i.val + 1, by omega⟩
  else ⟨i.val + 2, by omega⟩

theorem delTwo_eq {n : Nat} (S : Mat (n + 2)) (u v : Fin (n + 2)) (r c : Fin n) :
    delTwo S u v r c = S (delTwoLift u v r) (delTwoLift u v c) := rfl

theorem skipIdx_val {n : Nat} (p : Fin (n + 1)) (a : Fin n) :
    (skipIdx p a).val = if a.val < p.val then a.val else a.val + 1 := by
  unfold skipIdx; split <;> rfl

theorem delTwoLift_val {n : Nat} (u v : Fin (n + 2)) (a : Fin n) :
    (delTwoLift u v a).val =
      if a.val < u.val then a.val else if a.val + 1 < v.val then a.val + 1 else a.val + 2 := by
  unfold delTwoLift; split
  · rfl
  · split <;> rfl

theorem skipIdx_lt_iff {n : Nat} (p : Fin (n + 1)) (a b : Fin n) :
    (skipIdx p a).val < (skipIdx p b).val ↔ a.val < b.val := by
  rw [skipIdx_val, skipIdx_val]
  split <;> split <;> omega

theorem skipIdx_ne {n : Nat} (p : Fin (n + 1)) (a : Fin n) :
    skipIdx p a ≠ p := by
  intro h
  have hv := congrArg Fin.val h
  rw [skipIdx_val] at hv
  split at hv <;> omega

theorem delTwoLift_lt_iff {n : Nat} {u v : Fin (n + 2)} (huv : u.val < v.val) (a b : Fin n) :
    (delTwoLift u v a).val < (delTwoLift u v b).val ↔ a.val < b.val := by
  rw [delTwoLift_val, delTwoLift_val]
  by_cases ha1 : a.val < u.val <;> by_cases ha2 : a.val + 1 < v.val <;>
  by_cases hb1 : b.val < u.val <;> by_cases hb2 : b.val + 1 < v.val <;>
  simp [ha1, ha2, hb1, hb2] <;> omega

theorem delTwoLift_ne_u {n : Nat} {u v : Fin (n + 2)} (_huv : u.val < v.val) (a : Fin n) :
    delTwoLift u v a ≠ u := by
  intro h
  have hv := congrArg Fin.val h
  rw [delTwoLift_val] at hv
  by_cases ha1 : a.val < u.val <;> by_cases ha2 : a.val + 1 < v.val <;>
  simp [ha1, ha2] at hv <;> omega

theorem delTwoLift_ne_v {n : Nat} {u v : Fin (n + 2)} (huv : u.val < v.val) (a : Fin n) :
    delTwoLift u v a ≠ v := by
  intro h
  have hv := congrArg Fin.val h
  rw [delTwoLift_val] at hv
  by_cases ha1 : a.val < u.val <;> by_cases ha2 : a.val + 1 < v.val <;>
  simp [ha1, ha2] at hv <;> omega

theorem delTwoLift_eq_skipIdx {n : Nat} {u v : Fin (n + 2)} (huv : u.val < v.val) (r : Fin n) :
    delTwoLift u v r = skipIdx v (skipIdx ⟨u.val, by omega⟩ r) := by
  apply Fin.ext
  rw [delTwoLift_val, skipIdx_val, skipIdx_val]
  by_cases hr1 : r.val < u.val <;> by_cases hr2 : r.val + 1 < v.val <;>
  simp [hr1, hr2] <;> omega

theorem delTwo_isTournament {n : Nat} {S : Mat (n + 2)} (hS : IsTournament (n + 2) S)
    {u v : Fin (n + 2)} (huv : u.val < v.val) : IsTournament n (delTwo S u v) := by
  rcases hS with ⟨hdiag, hskew, hpm⟩
  refine ⟨fun i => hdiag _, fun i j => hskew _ _, fun i j hne => ?_⟩
  apply hpm
  intro heq
  apply hne
  apply Fin.ext
  have h1 := delTwoLift_lt_iff huv i j
  have h2 := delTwoLift_lt_iff huv j i
  have hv : (delTwoLift u v i).val = (delTwoLift u v j).val := congrArg Fin.val heq
  omega

theorem subMat_transMat (n : Nat) (j : Fin (n + 1)) :
    subMat (transMat (n + 2)) j = transMat n := by
  funext r c
  simp only [subMat, transMat, Fin.val_succ]
  have h1 := skipIdx_lt_iff j r c
  have h2 := skipIdx_lt_iff j c r
  by_cases hrc : r.val < c.val
  · have hrc' : (skipIdx j r).val + 1 < (skipIdx j c).val + 1 := by omega
    simp [hrc, hrc']
  · by_cases hcr : c.val < r.val
    · have hrc' : ¬ (skipIdx j r).val + 1 < (skipIdx j c).val + 1 := by omega
      have hcr' : (skipIdx j c).val + 1 < (skipIdx j r).val + 1 := by omega
      simp [hrc, hcr, hrc', hcr']
    · have hrc' : ¬ (skipIdx j r).val + 1 < (skipIdx j c).val + 1 := by omega
      have hcr' : ¬ (skipIdx j c).val + 1 < (skipIdx j r).val + 1 := by omega
      simp [hrc, hcr, hrc', hcr']

theorem delTwo_transMat {n : Nat} {u v : Fin (n + 2)} (huv : u.val < v.val) :
    delTwo (transMat (n + 2)) u v = transMat n := by
  funext r c
  simp only [delTwo_eq, transMat]
  have h1 := delTwoLift_lt_iff huv r c
  have h2 := delTwoLift_lt_iff huv c r
  by_cases hrc : r.val < c.val
  · have hrc' : (delTwoLift u v r).val < (delTwoLift u v c).val := h1.mpr hrc
    simp [hrc, hrc']
  · by_cases hcr : c.val < r.val
    · have hrc' : ¬ (delTwoLift u v r).val < (delTwoLift u v c).val := fun h => hrc (h1.mp h)
      have hcr' : (delTwoLift u v c).val < (delTwoLift u v r).val := h2.mpr hcr
      simp [hrc, hcr, hrc', hcr']
    · have hrc' : ¬ (delTwoLift u v r).val < (delTwoLift u v c).val := fun h => hrc (h1.mp h)
      have hcr' : ¬ (delTwoLift u v c).val < (delTwoLift u v r).val := fun h => hcr (h2.mp h)
      simp [hrc, hcr, hrc', hcr']

/-- The Pfaffian of the transitive tournament `U_{2k}` is identically `1`. -/
theorem pf_trans (k : Nat) : pf k (transMat (2 * k)) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pf]
    have hcongr : finSum (2 * k + 1) (fun j =>
        signPow j.val * transMat (2 * (k + 1)) ⟨0, by omega⟩ j.succ *
        pf k (subMat (transMat (2 * (k + 1))) j)) =
      finSum (2 * k + 1) (fun j => signPow j.val) := by
      apply finSum_congr
      intro j
      have h0 : transMat (2 * (k + 1)) ⟨0, by omega⟩ j.succ = 1 := by
        simp [transMat]
      have hsub : subMat (transMat (2 * (k + 1))) j = transMat (2 * k) :=
        subMat_transMat (2 * k) j
      rw [h0, hsub, ih]
      omega
    rw [hcongr]
    exact finSum_signPow_odd k

theorem finSum_skip {m : Nat} (p : Fin (m + 1)) (f : Fin (m + 1) → Int) (hp : f p = 0) :
    finSum (m + 1) f = finSum m (fun r => f (skipIdx p r)) := by
  induction m with
  | zero =>
    have hp0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = p := Fin.ext (by omega)
    simp only [finSum, hp0, hp, Int.zero_add]
  | succ m ih =>
    have hstepL : finSum (m + 1 + 1) f = finSum (m + 1) (fun i => f i.castSucc) + f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
    have hstepR : finSum (m + 1) (fun r => f (skipIdx p r)) =
        finSum m (fun r => f (skipIdx p r.castSucc)) + f (skipIdx p ⟨m, Nat.lt_succ_self m⟩) := rfl
    rw [hstepL]
    by_cases hplast : p.val = m + 1
    · have hpeq : (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) = p := Fin.ext hplast.symm
      rw [hpeq, hp, Int.add_zero]
      apply finSum_congr; intro i
      congr 1; apply Fin.ext
      rw [skipIdx_val]; simp only [Fin.val_castSucc]
      have hlt : i.val < p.val := by omega
      simp [hlt]
    · have hplt : p.val < m + 1 := by omega
      let p' : Fin (m + 1) := ⟨p.val, hplt⟩
      have hp' : (fun i : Fin (m + 1) => f i.castSucc) p' = 0 := by
        have : p'.castSucc = p := Fin.ext rfl
        simpa [this] using hp
      rw [ih p' (fun i => f i.castSucc) hp', hstepR]
      have hlast : skipIdx p ⟨m, Nat.lt_succ_self m⟩ = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
        apply Fin.ext; rw [skipIdx_val]
        change (if m < p.val then m else m + 1) = m + 1
        have hnot : ¬ (m < p.val) := by omega
        simp [hnot]
      rw [hlast]
      congr 1
      apply finSum_congr; intro r
      congr 1; apply Fin.ext
      rw [Fin.val_castSucc, skipIdx_val, skipIdx_val]
      simp only [p', Fin.val_castSucc]

theorem finSum_skip_two {m : Nat} {a b : Fin (m + 2)} (hab : a.val < b.val)
    (f : Fin (m + 2) → Int) (ha : f a = 0) (hb : f b = 0) :
    finSum (m + 2) f = finSum m (fun r => f (delTwoLift a b r)) := by
  rw [finSum_skip b f hb]
  let a' : Fin (m + 1) := ⟨a.val, by omega⟩
  have ha' : f (skipIdx b a') = 0 := by
    have : skipIdx b a' = a := by apply Fin.ext; simp [skipIdx, a', hab]
    rw [this]; exact ha
  rw [finSum_skip a' (fun r => f (skipIdx b r)) ha']
  apply finSum_congr; intro r
  rw [delTwoLift_eq_skipIdx hab r]

theorem finSumNat_skip {m : Nat} (p : Fin (m + 1)) (f : Fin (m + 1) → Nat) :
    finSumNat (m + 1) f = finSumNat m (fun r => f (skipIdx p r)) + f p := by
  induction m with
  | zero =>
    have hp0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = p := Fin.ext (by omega)
    simp only [finSumNat, hp0, Nat.zero_add]
  | succ m ih =>
    have hstepL : finSumNat (m + 1 + 1) f = finSumNat (m + 1) (fun i => f i.castSucc) + f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
    have hstepR : finSumNat (m + 1) (fun r => f (skipIdx p r)) =
        finSumNat m (fun r => f (skipIdx p r.castSucc)) + f (skipIdx p ⟨m, Nat.lt_succ_self m⟩) := rfl
    rw [hstepL]
    by_cases hplast : p.val = m + 1
    · have hpeq : (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) = p := Fin.ext hplast.symm
      rw [hpeq]
      congr 1
      apply finSumNat_congr; intro i
      congr 1; apply Fin.ext
      rw [skipIdx_val]; simp only [Fin.val_castSucc]
      have hlt : i.val < p.val := by omega
      simp [hlt]
    · have hplt : p.val < m + 1 := by omega
      let p' : Fin (m + 1) := ⟨p.val, hplt⟩
      rw [ih p' (fun i => f i.castSucc), hstepR]
      have hpeq : p'.castSucc = p := Fin.ext rfl
      have hlast : skipIdx p ⟨m, Nat.lt_succ_self m⟩ = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
        apply Fin.ext; rw [skipIdx_val]
        change (if m < p.val then m else m + 1) = m + 1
        have hnot : ¬ (m < p.val) := by omega
        simp [hnot]
      have hcongr : finSumNat m (fun r : Fin m => f (skipIdx p' r).castSucc) =
          finSumNat m (fun r : Fin m => f (skipIdx p r.castSucc)) := by
        apply finSumNat_congr; intro r
        congr 1; apply Fin.ext
        rw [Fin.val_castSucc, skipIdx_val, skipIdx_val]
        simp only [p', Fin.val_castSucc]
      rw [hpeq, hlast, hcongr]
      omega

theorem finSumNat_skip_two {m : Nat} {a b : Fin (m + 2)} (hab : a.val < b.val)
    (f : Fin (m + 2) → Nat) :
    finSumNat (m + 2) f = finSumNat m (fun r => f (delTwoLift a b r)) + f a + f b := by
  rw [finSumNat_skip b f]
  let a' : Fin (m + 1) := ⟨a.val, by omega⟩
  rw [finSumNat_skip a' (fun r => f (skipIdx b r))]
  have ha' : skipIdx b a' = a := by apply Fin.ext; simp [skipIdx, a', hab]
  rw [ha']
  have hcongr : finSumNat m (fun r => f (skipIdx b (skipIdx a' r))) =
      finSumNat m (fun r => f (delTwoLift a b r)) := by
    apply finSumNat_congr; intro r
    rw [delTwoLift_eq_skipIdx hab r]
  rw [hcongr]

/-! ### Exact single-arc flip identity for the Pfaffian -/

private theorem nat_del_comm (u v r z : Nat) (hu0 : 0 < u) (huv : u < v) :
    let a := u - 1
    let b := v - 1
    let j := if r < a then r else if r + 1 < b then r + 1 else r + 2
    let u' := if a < j then a else a - 1
    let v' := if b < j then b else b - 1
    let d1 := if z < u' then z else if z + 1 < v' then z + 1 else z + 2
    let s1 := if d1 < j then d1 else d1 + 1
    let s2 := (if z < r then z else z + 1) + 1
    let d2 := if s2 < u then s2 else if s2 + 1 < v then s2 + 1 else s2 + 2
    s1 + 1 = d2 := by
  dsimp only
  by_cases h1 : r < u - 1 <;> by_cases h2 : r + 1 < v - 1 <;>
  by_cases h3 : z < r
  all_goals
    simp only [h1, h2, h3, ↓reduceIte]
    repeat (first | split | omega)



/-- Exact single-arc flip formula for any skew-symmetric (or general) matrix `S` and `u < v`. -/
theorem pf_flip : ∀ (k : Nat) (S : Mat (2 * (k + 1))) (u v : Fin (2 * (k + 1))),
    u.val < v.val →
    pf (k + 1) (flipMat S u v) =
      pf (k + 1) S - 2 * signPow (v.val - u.val - 1) * S u v * pf k (delTwo S u v) := by
  intro k
  induction k with
  | zero =>
    intro S u v huv
    have hu0 : u.val = 0 := by omega
    have hv1 : v.val = 1 := by omega
    have hu : u = ⟨0, by decide⟩ := Fin.ext hu0
    have hv : v = ⟨1, by decide⟩ := Fin.ext hv1
    rw [hu, hv]
    simp [pf, finSum, flipMat, signPow]
    omega
  | succ k ih =>
    intro S u v huv
    by_cases hu0 : u.val = 0
    · -- Case 1: u = 0, v = p.succ
      have hueq : u = ⟨0, by omega⟩ := Fin.ext hu0
      rw [hueq]
      let p : Fin (2 * (k + 1) + 1) := ⟨v.val - 1, by omega⟩
      have hveq : v = p.succ := by apply Fin.ext; simp [p]; omega
      have hdiff : pf (k + 2) (flipMat S ⟨0, by omega⟩ v) - pf (k + 2) S =
          finSum (2 * (k + 1) + 1) (fun j =>
            if j = p then -2 * signPow p.val * S ⟨0, by omega⟩ v * pf (k + 1) (subMat S p) else 0) := by
        conv => lhs; rw [pf, pf]
        rw [← finSum_sub]
        apply finSum_congr
        intro j
        have hsub : subMat (flipMat S ⟨0, by omega⟩ v) j = subMat S j := by
          funext r c
          simp only [subMat, flipMat]
          have hnot : ¬ (((skipIdx j r).succ = ⟨0, by omega⟩ ∧ (skipIdx j c).succ = v) ∨
                         ((skipIdx j r).succ = v ∧ (skipIdx j c).succ = ⟨0, by omega⟩)) := by
            intro hc
            rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩
            · have := congrArg Fin.val h1; simp at this
            · have := congrArg Fin.val h2; simp at this
          simp only [hnot, ↓reduceIte]
        rw [hsub]
        by_cases hjp : j = p
        · subst hjp
          have hjsv : p.succ = v := hveq.symm
          have hfl : flipMat S ⟨0, by omega⟩ v ⟨0, by omega⟩ p.succ = - S ⟨0, by omega⟩ v := by
            simp [flipMat, hjsv]
          rw [hfl, hjsv]
          have hmul : signPow p.val * (-S ⟨0, by omega⟩ v) * pf (k + 1) (subMat S p) -
              signPow p.val * S ⟨0, by omega⟩ v * pf (k + 1) (subMat S p) =
              -2 * signPow p.val * S ⟨0, by omega⟩ v * pf (k + 1) (subMat S p) := by
            have h1 : signPow p.val * (-S ⟨0, by omega⟩ v) * pf (k + 1) (subMat S p) =
                -(signPow p.val * S ⟨0, by omega⟩ v * pf (k + 1) (subMat S p)) := by
              rw [Int.mul_neg, Int.neg_mul]
            have h2 : -2 * signPow p.val * S ⟨0, by omega⟩ v * pf (k + 1) (subMat S p) =
                -(2 * (signPow p.val * S ⟨0, by omega⟩ v * pf (k + 1) (subMat S p))) := by
              simp only [Int.neg_mul, Int.mul_assoc]
            rw [h1, h2]; omega
          rw [hmul]; simp
        · have hne : j.succ ≠ v := by
            intro h; apply hjp; apply Fin.ext; have := congrArg Fin.val h; simp [p] at this ⊢; omega
          have hne_0 : j.succ ≠ (⟨0, by omega⟩ : Fin (2 * (k + 2))) := by
            intro h; have := congrArg Fin.val h; simp at this
          have hfl : flipMat S ⟨0, by omega⟩ v ⟨0, by omega⟩ j.succ = S ⟨0, by omega⟩ j.succ := by
            simp only [flipMat, hne, hne_0, and_false, or_self, ↓reduceIte]
          rw [hfl]
          simp [hjp]
      rw [finSum_single] at hdiff
      have hdel : delTwo S ⟨0, by omega⟩ v = subMat S p := by
        funext r c
        simp only [delTwo_eq, subMat]
        have hl : ∀ i : Fin (2 * (k + 1)), delTwoLift ⟨0, by omega⟩ v i = (skipIdx p i).succ := by
          intro i
          apply Fin.ext
          rw [delTwoLift_val, Fin.val_succ, skipIdx_val]
          simp only [p]
          have hnot0 : ¬ i.val < 0 := by omega
          simp only [hnot0, ↓reduceIte]
          split <;> split <;> omega
        rw [hl r, hl c]
      rw [hdel]
      have hpval : v.val - (⟨0, by omega⟩ : Fin (2 * (k + 2))).val - 1 = p.val := by simp [p]
      rw [hpval]
      have hsub_eq : pf (k + 2) (flipMat S ⟨0, by omega⟩ v) =
          pf (k + 2) S - 2 * signPow p.val * S ⟨0, by omega⟩ v * pf (k + 1) (subMat S p) := by
        have : -2 * signPow p.val * S ⟨0, by omega⟩ v * pf (k + 1) (subMat S p) =
            -(2 * signPow p.val * S ⟨0, by omega⟩ v * pf (k + 1) (subMat S p)) := by
          simp only [Int.neg_mul]
        omega
      exact hsub_eq
    · -- Case 2: 0 < u < v
      let a : Fin (2 * (k + 1) + 1) := ⟨u.val - 1, by omega⟩
      let b : Fin (2 * (k + 1) + 1) := ⟨v.val - 1, by omega⟩
      have hab : a.val < b.val := by simp [a, b]; omega
      have hdiff : pf (k + 2) (flipMat S u v) - pf (k + 2) S =
          finSum (2 * (k + 1) + 1) (fun j =>
            signPow j.val * S ⟨0, by omega⟩ j.succ *
            (pf (k + 1) (subMat (flipMat S u v) j) - pf (k + 1) (subMat S j))) := by
        simp only [pf]
        rw [← finSum_sub]
        apply finSum_congr
        intro j
        have hrow0 : flipMat S u v ⟨0, by omega⟩ j.succ = S ⟨0, by omega⟩ j.succ := by
          simp only [flipMat]
          have h0u : (⟨0, by omega⟩ : Fin (2 * (k + 2))) ≠ u := fun h => by have := congrArg Fin.val h; simp at this; omega
          have h0v : (⟨0, by omega⟩ : Fin (2 * (k + 2))) ≠ v := fun h => by have := congrArg Fin.val h; simp at this; omega
          have hnot : ¬ ((⟨0, by omega⟩ = u ∧ j.succ = v) ∨ (⟨0, by omega⟩ = v ∧ j.succ = u)) := by
            intro hc; rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h0u h1
            · exact h0v h1
          simp only [hnot, ↓reduceIte]
        rw [hrow0, Int.mul_sub]
      let g : Fin (2 * k + 1 + 2) → Int := fun j =>
          signPow j.val * S ⟨0, by omega⟩ j.succ *
          (pf (k + 1) (subMat (flipMat S u v) j) - pf (k + 1) (subMat S j))
      have hfa : g a = 0 := by
        dsimp only [g]
        have hsub : subMat (flipMat S u v) a = subMat S a := by
          funext r c
          simp only [subMat, flipMat]
          have hne1 : (skipIdx a r).succ ≠ u := by
            intro h; apply skipIdx_ne a r; apply Fin.ext
            have := congrArg Fin.val h; simp [a] at this ⊢; omega
          have hne2 : (skipIdx a c).succ ≠ u := by
            intro h; apply skipIdx_ne a c; apply Fin.ext
            have := congrArg Fin.val h; simp [a] at this ⊢; omega
          simp [hne1, hne2]
        rw [hsub, Int.sub_self, Int.mul_zero]
      have hfb : g b = 0 := by
        dsimp only [g]
        have hsub : subMat (flipMat S u v) b = subMat S b := by
          funext r c
          simp only [subMat, flipMat]
          have hne1 : (skipIdx b r).succ ≠ v := by
            intro h; apply skipIdx_ne b r; apply Fin.ext
            have := congrArg Fin.val h; simp [b] at this ⊢; omega
          have hne2 : (skipIdx b c).succ ≠ v := by
            intro h; apply skipIdx_ne b c; apply Fin.ext
            have := congrArg Fin.val h; simp [b] at this ⊢; omega
          simp [hne1, hne2]
        rw [hsub, Int.sub_self, Int.mul_zero]
      have hskip2 := finSum_skip_two (m := 2 * k + 1) hab g hfa hfb
      change pf (k + 2) (flipMat S u v) - pf (k + 2) S = finSum (2 * k + 1 + 2) g at hdiff
      rw [hskip2] at hdiff
      dsimp only [g] at hdiff
      have hbody : finSum (2 * k + 1) (fun r =>
          signPow (delTwoLift a b r).val * S ⟨0, by omega⟩ (delTwoLift a b r).succ *
          (pf (k + 1) (subMat (flipMat S u v) (delTwoLift a b r)) -
           pf (k + 1) (subMat S (delTwoLift a b r)))) =
        -2 * signPow (v.val - u.val - 1) * S u v * pf (k + 1) (delTwo S u v) := by
        conv => rhs; rw [pf]
        rw [← finSum_mul_left]
        apply finSum_congr
        intro r
        let j : Fin (2 * (k + 1) + 1) := delTwoLift a b r
        have hj_ne_a : j.val ≠ a.val := fun h => delTwoLift_ne_u hab r (Fin.ext h)
        have hj_ne_b : j.val ≠ b.val := fun h => delTwoLift_ne_v hab r (Fin.ext h)
        have ha_val : a.val = u.val - 1 := rfl
        have hb_val : b.val = v.val - 1 := rfl
        let u' : Fin (2 * (k + 1)) := if h : a.val < j.val then ⟨a.val, by omega⟩ else ⟨a.val - 1, by omega⟩
        let v' : Fin (2 * (k + 1)) := if h : b.val < j.val then ⟨b.val, by omega⟩ else ⟨b.val - 1, by omega⟩
        have hu'_val : u'.val = if a.val < j.val then a.val else a.val - 1 := by
          dsimp only [u']; split <;> rfl
        have hv'_val : v'.val = if b.val < j.val then b.val else b.val - 1 := by
          dsimp only [v']; split <;> rfl
        have huv' : u'.val < v'.val := by
          rw [hu'_val, hv'_val]
          by_cases h1 : a.val < j.val <;> by_cases h2 : b.val < j.val <;> simp [h1, h2] <;> omega
        have hskip_u' : (skipIdx j u').succ = u := by
          apply Fin.ext; rw [Fin.val_succ, skipIdx_val, hu'_val]
          by_cases h1 : a.val < j.val
          · simp only [h1, ↓reduceIte]; omega
          · have hnot : ¬ (a.val - 1 < j.val) := by omega
            simp only [h1, hnot, ↓reduceIte]; omega
        have hskip_v' : (skipIdx j v').succ = v := by
          apply Fin.ext; rw [Fin.val_succ, skipIdx_val, hv'_val]
          by_cases h1 : b.val < j.val
          · simp only [h1, ↓reduceIte]; omega
          · have hnot : ¬ (b.val - 1 < j.val) := by omega
            simp only [h1, hnot, ↓reduceIte]; omega
        have hsub_flip : subMat (flipMat S u v) j = flipMat (subMat S j) u' v' := by
          funext x y
          simp only [subMat, flipMat]
          have h1 : (skipIdx j x).succ = u ↔ x = u' := by
            constructor
            · intro h; apply Fin.ext
              have hv := congrArg Fin.val h; rw [Fin.val_succ, skipIdx_val] at hv
              rw [hu'_val]
              by_cases hc : a.val < j.val <;> simp [hc] <;> split at hv <;> omega
            · intro h; subst h; exact hskip_u'
          have h2 : (skipIdx j y).succ = v ↔ y = v' := by
            constructor
            · intro h; apply Fin.ext
              have hv := congrArg Fin.val h; rw [Fin.val_succ, skipIdx_val] at hv
              rw [hv'_val]
              by_cases hc : b.val < j.val <;> simp [hc] <;> split at hv <;> omega
            · intro h; subst h; exact hskip_v'
          have h3 : (skipIdx j x).succ = v ↔ x = v' := by
            constructor
            · intro h; apply Fin.ext
              have hv := congrArg Fin.val h; rw [Fin.val_succ, skipIdx_val] at hv
              rw [hv'_val]
              by_cases hc : b.val < j.val <;> simp [hc] <;> split at hv <;> omega
            · intro h; subst h; exact hskip_v'
          have h4 : (skipIdx j y).succ = u ↔ y = u' := by
            constructor
            · intro h; apply Fin.ext
              have hv := congrArg Fin.val h; rw [Fin.val_succ, skipIdx_val] at hv
              rw [hu'_val]
              by_cases hc : a.val < j.val <;> simp [hc] <;> split at hv <;> omega
            · intro h; subst h; exact hskip_u'
          simp only [h1, h2, h3, h4]
        change signPow j.val * S ⟨0, by omega⟩ j.succ *
            (pf (k + 1) (subMat (flipMat S u v) j) - pf (k + 1) (subMat S j)) =
          -2 * signPow (v.val - u.val - 1) * S u v *
            (signPow r.val * delTwo S u v ⟨0, Nat.zero_lt_succ _⟩ r.succ * pf k (subMat (delTwo S u v) r))
        rw [hsub_flip, ih (subMat S j) u' v' huv']
        have hSuv : subMat S j u' v' = S u v := by
          simp only [subMat, hskip_u', hskip_v']
        rw [hSuv]
        have hj_val : j.val = if r.val < a.val then r.val else if r.val + 1 < b.val then r.val + 1 else r.val + 2 :=
          delTwoLift_val a b r
        have hdel_comm : delTwo (subMat S j) u' v' = subMat (delTwo S u v) r := by
          funext x y
          simp only [delTwo_eq, subMat]
          have hl : ∀ z : Fin (2 * k),
              (skipIdx j (delTwoLift u' v' z)).succ = delTwoLift u v (skipIdx r z).succ := by
            intro z
            apply Fin.ext
            conv => lhs; rw [Fin.val_succ, skipIdx_val, delTwoLift_val]
            conv => rhs; rw [delTwoLift_val, Fin.val_succ, skipIdx_val]
            rw [hu'_val, hv'_val, hj_val, ha_val, hb_val]
            exact nat_del_comm u.val v.val r.val z.val (by omega) huv
          rw [hl x, hl y]
        rw [hdel_comm]
        have hrow_del : delTwo S u v ⟨0, Nat.zero_lt_succ _⟩ r.succ = S ⟨0, by omega⟩ j.succ := by
          simp only [delTwo_eq]
          have h0 : delTwoLift u v ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, by omega⟩ := by
            apply Fin.ext; rw [delTwoLift_val]
            have h0lt : (0 : Nat) < u.val := by omega
            change (if (0 : Nat) < u.val then 0 else if 0 + 1 < v.val then 1 else 2) = 0
            simp only [h0lt, ↓reduceIte]
          have hr : delTwoLift u v r.succ = j.succ := by
            apply Fin.ext
            rw [delTwoLift_val, Fin.val_succ, Fin.val_succ, hj_val]
            by_cases h1 : r.val < a.val
            · have ha1 : r.val + 1 < u.val := by omega
              simp only [h1, ha1, ↓reduceIte]
            · by_cases h2 : r.val + 1 < b.val
              · have ha1 : ¬ (r.val + 1 < u.val) := by omega
                have ha2 : r.val + 1 + 1 < v.val := by omega
                simp only [h1, h2, ha1, ha2, ↓reduceIte]
              · have ha1 : ¬ (r.val + 1 < u.val) := by omega
                have ha2 : ¬ (r.val + 1 + 1 < v.val) := by omega
                simp only [h1, h2, ha1, ha2, ↓reduceIte]
          rw [h0, hr]
        rw [hrow_del]
        have hsign : signPow j.val * signPow (v'.val - u'.val - 1) =
            signPow (v.val - u.val - 1) * signPow r.val := by
          by_cases hr1 : r.val < a.val
          · have hjr : j.val = r.val := by rw [hj_val]; simp only [hr1, ↓reduceIte]
            have hna : ¬ (a.val < j.val) := by omega
            have hnb : ¬ (b.val < j.val) := by omega
            have hu'v : u'.val = a.val - 1 := by rw [hu'_val]; simp only [hna, ↓reduceIte]
            have hv'v : v'.val = b.val - 1 := by rw [hv'_val]; simp only [hnb, ↓reduceIte]
            have hdiff_eq : v'.val - u'.val - 1 = v.val - u.val - 1 := by omega
            rw [hjr, hdiff_eq, Int.mul_comm]
          · by_cases hr2 : r.val + 1 < b.val
            · have hjr : j.val = r.val + 1 := by rw [hj_val]; simp only [hr1, hr2, ↓reduceIte]
              have hpa : a.val < j.val := by omega
              have hnb : ¬ (b.val < j.val) := by omega
              have hu'v : u'.val = a.val := by rw [hu'_val]; simp only [hpa, ↓reduceIte]
              have hv'v : v'.val = b.val - 1 := by rw [hv'_val]; simp only [hnb, ↓reduceIte]
              have hdiff_eq : v.val - u.val - 1 = (v'.val - u'.val - 1) + 1 := by omega
              rw [hjr, hdiff_eq, signPow_succ, signPow_succ]
              rw [Int.neg_mul, Int.neg_mul, Int.mul_comm (signPow r.val)]
            · have hjr : j.val = r.val + 2 := by rw [hj_val]; simp only [hr1, hr2, ↓reduceIte]
              have hpa : a.val < j.val := by omega
              have hpb : b.val < j.val := by omega
              have hu'v : u'.val = a.val := by rw [hu'_val]; simp only [hpa, ↓reduceIte]
              have hv'v : v'.val = b.val := by rw [hv'_val]; simp only [hpb, ↓reduceIte]
              have hdiff_eq : v'.val - u'.val - 1 = v.val - u.val - 1 := by omega
              have hsp2 : signPow (r.val + 2) = signPow r.val := by
                rw [show r.val + 2 = r.val + 1 + 1 by omega, signPow_succ, signPow_succ, Int.neg_neg]
              rw [hjr, hsp2, hdiff_eq, Int.mul_comm]
        have hsub_cancel : pf (k + 1) (subMat S j) -
            2 * signPow (v'.val - u'.val - 1) * S u v * pf k (subMat (delTwo S u v) r) -
            pf (k + 1) (subMat S j) =
            -(2 * signPow (v'.val - u'.val - 1) * S u v * pf k (subMat (delTwo S u v) r)) := by
          omega
        rw [hsub_cancel]
        let A := signPow j.val
        let B := S ⟨0, by omega⟩ j.succ
        let C := signPow (v'.val - u'.val - 1)
        let D := S u v
        let E := pf k (subMat (delTwo S u v) r)
        let F := signPow (v.val - u.val - 1)
        let G := signPow r.val
        have hAC : A * C = F * G := hsign
        change A * B * -(2 * C * D * E) = -2 * F * D * (G * B * E)
        calc A * B * -(2 * C * D * E)
            = -(A * B * (2 * C * D * E)) := Int.mul_neg _ _
          _ = -(2 * (A * C) * D * (B * E)) := by ac_rfl
          _ = -(2 * (F * G) * D * (B * E)) := by rw [hAC]
          _ = -(2 * F * D * (G * B * E)) := by ac_rfl
          _ = -2 * F * D * (G * B * E) := by simp only [Int.neg_mul]
      rw [hbody] at hdiff
      change pf (k + 1 + 1) (flipMat S u v) - pf (k + 1 + 1) S = _ at hdiff
      have hneg : -2 * signPow (v.val - u.val - 1) * S u v * pf (k + 1) (delTwo S u v) =
          -(2 * signPow (v.val - u.val - 1) * S u v * pf (k + 1) (delTwo S u v)) := by
        simp only [Int.neg_mul]
      omega

/-! ### Inversion count and 3-cycle parity under a single arc flip -/

/-- Indicator `1` if the unordered pair `{a, b}` is an inversion in `S`, else `0`. -/
def invPair {n : Nat} (S : Mat n) (a b : Fin n) : Nat :=
  if (a.val < b.val ∧ S a b = -1) ∨ (b.val < a.val ∧ S b a = -1) then 1 else 0

/-- Total inversions touching `u` or `v` with a third vertex `w ∉ {u, v}`. -/
def invTouch {n : Nat} (S : Mat (n + 2)) (u v : Fin (n + 2)) : Nat :=
  finSumNat n (fun r => invPair S u (delTwoLift u v r) + invPair S v (delTwoLift u v r))

theorem invCount_flip_pos {n : Nat} {S : Mat n} (_hS : IsTournament n S)
    {u v : Fin n} (huv : u.val < v.val) (hpos : S u v = 1) :
    invCount n (flipMat S u v) = invCount n S + 1 := by
  have hsingle : ∀ (i j : Fin n),
      (if i.val < j.val ∧ flipMat S u v i j = -1 then 1 else 0) =
      (if i.val < j.val ∧ S i j = -1 then 1 else 0) +
      (if i = u ∧ j = v then 1 else 0) := by
    intro i j
    by_cases hij : i = u ∧ j = v
    · rcases hij with ⟨rfl, rfl⟩
      simp [flipMat, huv, hpos]
    · have hne_vu : ¬ (i.val < j.val ∧ i = v ∧ j = u) := by
        intro ⟨hlt, rfl, rfl⟩; omega
      by_cases hvu : i = v ∧ j = u
      · rcases hvu with ⟨rfl, rfl⟩
        have hnotlt : ¬ i.val < j.val := by omega
        simp [hnotlt, hij]
      · have hfl : flipMat S u v i j = S i j := by simp [flipMat, hij, hvu]
        simp [hfl, hij]
  simp only [invCount]
  have hrew : finSumNat n (fun i => finSumNat n (fun j => if i.val < j.val ∧ flipMat S u v i j = -1 then 1 else 0)) =
      finSumNat n (fun i => finSumNat n (fun j => if i.val < j.val ∧ S i j = -1 then 1 else 0)) +
      finSumNat n (fun i => finSumNat n (fun j => if i = u ∧ j = v then 1 else 0)) := by
    rw [← finSumNat_add]
    apply finSumNat_congr; intro i
    rw [← finSumNat_add]
    apply finSumNat_congr; intro j
    exact hsingle i j
  rw [hrew]
  congr 1
  have hgen : ∀ (m : Nat) (p : Fin m), finSumNat m (fun r => if r = p then 1 else 0) = 1 := by
    intro m; induction m with
    | zero => intro p; exact Fin.elim0 p
    | succ m ih =>
      intro p; simp only [finSumNat]
      by_cases hp : p.val = m
      · have hpeq : p = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hp; subst hpeq
        have h0 : finSumNat m (fun r : Fin m => if r.castSucc = ⟨m, Nat.lt_succ_self m⟩ then 1 else 0) = 0 := by
          rw [finSumNat_congr (g := fun _ => 0)]
          · exact finSumNat_zero
          · intro r
            have : r.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
            simp [this]
        simp [h0]
      · have hlt : p.val < m := by omega
        have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
        have hcongr : finSumNat m (fun r : Fin m => if r.castSucc = p then 1 else 0) =
            finSumNat m (fun r : Fin m => if r = ⟨p.val, hlt⟩ then 1 else 0) := by
          apply finSumNat_congr; intro r
          by_cases hr : r.val = p.val
          · have h2 : r = ⟨p.val, hlt⟩ := Fin.ext hr
            simp [h2]
          · have h1 : r.castSucc ≠ p := fun h => hr (congrArg Fin.val h)
            have h2 : r ≠ ⟨p.val, hlt⟩ := fun h => hr (congrArg Fin.val h)
            simp [h1, h2]
        rw [hcongr, ih ⟨p.val, hlt⟩]; simp [hne]
  have hinner : finSumNat n (fun i => finSumNat n (fun j => if i = u ∧ j = v then 1 else 0)) =
      finSumNat n (fun i => if i = u then 1 else 0) := by
    apply finSumNat_congr; intro i
    by_cases hi : i = u
    · subst hi; simpa using hgen n v
    · simp [hi, finSumNat_zero]
  rw [hinner, hgen n u]

theorem flipMat_involutive {n : Nat} (S : Mat n) (u v : Fin n) :
    flipMat (flipMat S u v) u v = S := by
  funext i j
  simp only [flipMat]
  split
  · exact Int.neg_neg (S i j)
  · rfl

theorem invCount_flip_neg {n : Nat} {S : Mat n} (hS : IsTournament n S)
    {u v : Fin n} (huv : u.val < v.val) (hneg : S u v = -1) :
    invCount n (flipMat S u v) + 1 = invCount n S := by
  have hS' : IsTournament n (flipMat S u v) :=
    flipMat_isTournament hS (fun h => by have := congrArg Fin.val h; omega)
  have hpos : flipMat S u v u v = 1 := by simp [flipMat, hneg]
  have h := invCount_flip_pos hS' huv hpos
  rw [flipMat_involutive] at h
  omega

theorem invCount_delTwo {n : Nat} (S : Mat (n + 2)) {u v : Fin (n + 2)} (huv : u.val < v.val) :
    invCount (n + 2) S =
      invCount n (delTwo S u v) + (if S u v = -1 then 1 else 0) + invTouch S u v := by
  simp only [invCount]
  rw [finSumNat_skip_two huv]
  have houter : finSumNat n (fun r => finSumNat (n + 2) (fun j => if (delTwoLift u v r).val < j.val ∧ S (delTwoLift u v r) j = -1 then 1 else 0)) =
      finSumNat n (fun r => finSumNat n (fun c => if r.val < c.val ∧ delTwo S u v r c = -1 then 1 else 0)) +
      finSumNat n (fun r => (if (delTwoLift u v r).val < u.val ∧ S (delTwoLift u v r) u = -1 then 1 else 0) +
                            (if (delTwoLift u v r).val < v.val ∧ S (delTwoLift u v r) v = -1 then 1 else 0)) := by
    rw [← finSumNat_add]
    apply finSumNat_congr; intro r
    rw [finSumNat_skip_two huv]
    have hcongr : finSumNat n (fun c => if (delTwoLift u v r).val < (delTwoLift u v c).val ∧ S (delTwoLift u v r) (delTwoLift u v c) = -1 then 1 else 0) =
        finSumNat n (fun c => if r.val < c.val ∧ delTwo S u v r c = -1 then 1 else 0) := by
      apply finSumNat_congr; intro c
      simp only [delTwoLift_lt_iff huv, delTwo_eq]; rfl
    rw [hcongr]; omega
  rw [houter]
  have hu_row : finSumNat (n + 2) (fun j => if u.val < j.val ∧ S u j = -1 then 1 else 0) =
      finSumNat n (fun r => if u.val < (delTwoLift u v r).val ∧ S u (delTwoLift u v r) = -1 then 1 else 0) +
      (if S u v = -1 then 1 else 0) := by
    rw [finSumNat_skip_two huv]
    simp [huv]
  have hv_row : finSumNat (n + 2) (fun j => if v.val < j.val ∧ S v j = -1 then 1 else 0) =
      finSumNat n (fun r => if v.val < (delTwoLift u v r).val ∧ S v (delTwoLift u v r) = -1 then 1 else 0) := by
    rw [finSumNat_skip_two huv]
    have hvu : ¬ v.val < u.val := by omega
    simp [hvu]
  rw [hu_row, hv_row]
  have htouch : invTouch S u v =
      finSumNat n (fun r => (if (delTwoLift u v r).val < u.val ∧ S (delTwoLift u v r) u = -1 then 1 else 0) +
                            (if (delTwoLift u v r).val < v.val ∧ S (delTwoLift u v r) v = -1 then 1 else 0)) +
      finSumNat n (fun r => if u.val < (delTwoLift u v r).val ∧ S u (delTwoLift u v r) = -1 then 1 else 0) +
      finSumNat n (fun r => if v.val < (delTwoLift u v r).val ∧ S v (delTwoLift u v r) = -1 then 1 else 0) := by
    simp only [invTouch]
    rw [← finSumNat_add, ← finSumNat_add]
    apply finSumNat_congr; intro r
    simp only [invPair]
    have hneu : delTwoLift u v r ≠ u := delTwoLift_ne_u huv r
    have hnev : delTwoLift u v r ≠ v := delTwoLift_ne_v huv r
    have h1 : (u.val < (delTwoLift u v r).val ∧ S u (delTwoLift u v r) = -1) → ¬ ((delTwoLift u v r).val < u.val ∧ S (delTwoLift u v r) u = -1) := by omega
    have h2 : (v.val < (delTwoLift u v r).val ∧ S v (delTwoLift u v r) = -1) → ¬ ((delTwoLift u v r).val < v.val ∧ S (delTwoLift u v r) v = -1) := by omega
    by_cases ha1 : u.val < (delTwoLift u v r).val ∧ S u (delTwoLift u v r) = -1 <;>
    by_cases ha2 : (delTwoLift u v r).val < u.val ∧ S (delTwoLift u v r) u = -1 <;>
    by_cases hb1 : v.val < (delTwoLift u v r).val ∧ S v (delTwoLift u v r) = -1 <;>
    by_cases hb2 : (delTwoLift u v r).val < v.val ∧ S (delTwoLift u v r) v = -1 <;>
    simp [ha1, ha2, hb1, hb2] <;> omega
  rw [htouch]
  omega

/-- Indicator `1` if ordered triple `i < j < l` is a directed 3-cycle in `S`. -/
def isC3 {n : Nat} (S : Mat n) (i j l : Fin n) : Nat :=
  if i.val < j.val ∧ j.val < l.val ∧
     ((S i j = 1 ∧ S j l = 1 ∧ S i l = -1) ∨
      (S i j = -1 ∧ S j l = -1 ∧ S i l = 1))
  then 1 else 0

theorem finSumNat_mod2_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i % 2 = g i % 2) :
    finSumNat n f % 2 = finSumNat n g % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumNat]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem between_count {n : Nat} {u v : Fin (n + 2)} (huv : u.val < v.val) :
    finSumNat n (fun r => if u.val < (delTwoLift u v r).val ∧ (delTwoLift u v r).val < v.val then 1 else 0) =
      v.val - u.val - 1 := by
  have hgen : ∀ (m a b : Nat), a ≤ b → b ≤ m →
      finSumNat m (fun r => if a ≤ r.val ∧ r.val < b then 1 else 0) = b - a := by
    intro m
    induction m with
    | zero => intro a b _ _; simp [finSumNat]; omega
    | succ m ih =>
      intro a b hab hbm
      simp only [finSumNat]
      by_cases hb : b = m + 1
      · subst hb
        by_cases ha : a = m + 1
        · subst ha
          have h0 : finSumNat m (fun r : Fin m => if m + 1 ≤ r.val ∧ r.val < m + 1 then 1 else 0) = 0 := by
            rw [finSumNat_congr (g := fun _ => 0)]
            · exact finSumNat_zero
            · intro r; simp
          simp [h0]
        · have hle : a ≤ m := by omega
          have hcongr : finSumNat m (fun r : Fin m => if a ≤ r.castSucc.val ∧ r.castSucc.val < m + 1 then 1 else 0) =
              finSumNat m (fun r : Fin m => if a ≤ r.val ∧ r.val < m then 1 else 0) := by
            apply finSumNat_congr; intro r
            have hlt : r.val < m := r.isLt
            have hlt1 : r.val < m + 1 := by omega
            simp [Fin.val_castSucc, hlt, hlt1]
          rw [hcongr, ih a m hle (Nat.le_refl m)]
          have hlast : a ≤ m ∧ m < m + 1 := ⟨hle, Nat.lt_succ_self m⟩
          simp [hlast]; omega
      · have hle : b ≤ m := by omega
        have hcongr : finSumNat m (fun r : Fin m => if a ≤ r.castSucc.val ∧ r.castSucc.val < b then 1 else 0) =
            finSumNat m (fun r : Fin m => if a ≤ r.val ∧ r.val < b then 1 else 0) := by
          apply finSumNat_congr; intro r; simp [Fin.val_castSucc]
        rw [hcongr, ih a b hab hle]
        have hnot : ¬ (a ≤ m ∧ m < b) := by omega
        simp [hnot]
  have hcongr : finSumNat n (fun r => if u.val < (delTwoLift u v r).val ∧ (delTwoLift u v r).val < v.val then 1 else 0) =
      finSumNat n (fun r => if u.val ≤ r.val ∧ r.val < v.val - 1 then 1 else 0) := by
    apply finSumNat_congr; intro r
    rw [delTwoLift_val]
    by_cases h1 : r.val < u.val <;> by_cases h2 : r.val + 1 < v.val
    · have ha : ¬ (u.val < r.val ∧ r.val < v.val) := by omega
      have hb : ¬ (u.val ≤ r.val ∧ r.val < v.val - 1) := by omega
      simp [h1, ha, hb]
    · have ha : ¬ (u.val < r.val ∧ r.val < v.val) := by omega
      have hb : ¬ (u.val ≤ r.val ∧ r.val < v.val - 1) := by omega
      simp [h1, ha, hb]
    · have ha : u.val < r.val + 1 ∧ r.val + 1 < v.val := by omega
      have hb : u.val ≤ r.val ∧ r.val < v.val - 1 := by omega
      simp [h1, h2, ha, hb]
    · have ha : ¬ (u.val < r.val + 2 ∧ r.val + 2 < v.val) := by omega
      have hb : ¬ (u.val ≤ r.val ∧ r.val < v.val - 1) := by omega
      simp [h1, h2, ha, hb]
  rw [hcongr]
  have h1 := hgen n u.val (v.val - 1) (by omega) (by omega)
  omega

/-- Key mod-2 parity identity for 3-cycles under a single arc flip `(u, v)`. -/
theorem c3Count_flip_parity {n : Nat} {S : Mat (n + 2)} (hS : IsTournament (n + 2) S)
    {u v : Fin (n + 2)} (huv : u.val < v.val) :
    (c3Count (n + 2) (flipMat S u v) + c3Count (n + 2) S) % 2 =
      (invTouch S u v + (v.val - u.val - 1)) % 2 := by
  let S' := flipMat S u v
  have hdiff_triple : ∀ (i j l : Fin (n + 2)),
      (isC3 S' i j l + isC3 S i j l) % 2 =
      (if (i = u ∧ j = v) ∨ (i = u ∧ l = v) ∨ (j = u ∧ l = v)
       then isC3 S' i j l + isC3 S i j l else 0) % 2 := by
    intro i j l
    by_cases hhit : (i = u ∧ j = v) ∨ (i = u ∧ l = v) ∨ (j = u ∧ l = v)
    · simp [hhit]
    · simp only [hhit, ↓reduceIte]
      by_cases hord : i.val < j.val ∧ j.val < l.val
      · have h1 : S' i j = S i j := by
          simp only [S', flipMat]
          have ha : ¬ (i = u ∧ j = v) := fun h => hhit (Or.inl h)
          have hb : ¬ (i = v ∧ j = u) := fun ⟨rfl, rfl⟩ => by omega
          simp [ha, hb]
        have h2 : S' j l = S j l := by
          simp only [S', flipMat]
          have ha : ¬ (j = u ∧ l = v) := fun h => hhit (Or.inr (Or.inr h))
          have hb : ¬ (j = v ∧ l = u) := fun ⟨rfl, rfl⟩ => by omega
          simp [ha, hb]
        have h3 : S' i l = S i l := by
          simp only [S', flipMat]
          have ha : ¬ (i = u ∧ l = v) := fun h => hhit (Or.inr (Or.inl h))
          have hb : ¬ (i = v ∧ l = u) := fun ⟨rfl, rfl⟩ => by omega
          simp [ha, hb]
        have heq : isC3 S' i j l = isC3 S i j l := by simp only [isC3, h1, h2, h3]
        rw [heq]; omega
      · have h1 : isC3 S' i j l = 0 := by
          simp only [isC3]; split
          · next hc => exact absurd ⟨hc.1, hc.2.1⟩ hord
          · rfl
        have h2 : isC3 S i j l = 0 := by
          simp only [isC3]; split
          · next hc => exact absurd ⟨hc.1, hc.2.1⟩ hord
          · rfl
        simp [h1, h2]
  have hsum_mod2 : (c3Count (n + 2) S' + c3Count (n + 2) S) % 2 =
      finSumNat (n + 2) (fun i => finSumNat (n + 2) (fun j => finSumNat (n + 2) (fun l =>
        if (i = u ∧ j = v) ∨ (i = u ∧ l = v) ∨ (j = u ∧ l = v)
        then isC3 S' i j l + isC3 S i j l else 0))) % 2 := by
    have hcomb : c3Count (n + 2) S' + c3Count (n + 2) S =
        finSumNat (n + 2) (fun i => finSumNat (n + 2) (fun j => finSumNat (n + 2) (fun l =>
          isC3 S' i j l + isC3 S i j l))) := by
      simp only [c3Count, isC3]
      rw [← finSumNat_add]
      apply finSumNat_congr; intro i
      rw [← finSumNat_add]
      apply finSumNat_congr; intro j
      rw [← finSumNat_add]
    rw [hcomb]
    apply finSumNat_mod2_congr; intro i
    apply finSumNat_mod2_congr; intro j
    apply finSumNat_mod2_congr; intro l
    exact hdiff_triple i j l
  rw [hsum_mod2]
  -- Split the triple sum into three disjoint mutually-exclusive cases by third vertex w:
  -- (1) i = u, j = v, l = w (v < w)
  -- (2) i = u, j = w, l = v (u < w < v)
  -- (3) i = w, j = u, l = v (w < u)
  have hsplit3 : finSumNat (n + 2) (fun i => finSumNat (n + 2) (fun j => finSumNat (n + 2) (fun l =>
      if (i = u ∧ j = v) ∨ (i = u ∧ l = v) ∨ (j = u ∧ l = v)
      then isC3 S' i j l + isC3 S i j l else 0))) =
      finSumNat n (fun r =>
        let w := delTwoLift u v r
        (isC3 S' u v w + isC3 S u v w) +
        (isC3 S' u w v + isC3 S u w v) +
        (isC3 S' w u v + isC3 S w u v)) := by
    have hsingle : ∀ (m : Nat) (p : Fin m) (f : Fin m → Nat),
        finSumNat m (fun x => if x = p then f x else 0) = f p := by
      intro m; induction m with
      | zero => intro p; exact Fin.elim0 p
      | succ m ih =>
        intro p f; simp only [finSumNat]
        by_cases hp : p.val = m
        · have hpeq : p = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hp; subst hpeq
          have h0 : finSumNat m (fun r : Fin m => if r.castSucc = ⟨m, Nat.lt_succ_self m⟩ then f r.castSucc else 0) = 0 := by
            rw [finSumNat_congr (g := fun _ => 0)]
            · exact finSumNat_zero
            · intro r
              have : r.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
              simp [this]
          simp [h0]
        · have hlt : p.val < m := by omega
          have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
          have hcongr : finSumNat m (fun r : Fin m => if r.castSucc = p then f r.castSucc else 0) =
              finSumNat m (fun r : Fin m => if r = ⟨p.val, hlt⟩ then f r.castSucc else 0) := by
            apply finSumNat_congr; intro r
            by_cases hr : r.val = p.val
            · have h2 : r = ⟨p.val, hlt⟩ := Fin.ext hr
              simp [h2]
            · have h1 : r.castSucc ≠ p := fun h => hr (congrArg Fin.val h)
              have h2 : r ≠ ⟨p.val, hlt⟩ := fun h => hr (congrArg Fin.val h)
              simp [h1, h2]
          rw [hcongr, ih ⟨p.val, hlt⟩ (fun r => f r.castSucc)]
          have : (⟨p.val, hlt⟩ : Fin m).castSucc = p := Fin.ext rfl
          simp [hne, this]
    have hdecomp : ∀ (i j l : Fin (n + 2)),
        (if (i = u ∧ j = v) ∨ (i = u ∧ l = v) ∨ (j = u ∧ l = v)
         then isC3 S' i j l + isC3 S i j l else 0) =
        (if i = u ∧ j = v then isC3 S' u v l + isC3 S u v l else 0) +
        (if i = u ∧ l = v then isC3 S' u j v + isC3 S u j v else 0) +
        (if j = u ∧ l = v then isC3 S' i u v + isC3 S i u v else 0) := by
      intro i j l
      have hne_uv : u ≠ v := fun h => by have := congrArg Fin.val h; omega
      by_cases h1 : i = u ∧ j = v
      · rcases h1 with ⟨rfl, rfl⟩
        by_cases hlv : l = j
        · subst hlv; simp [isC3, hne_uv.symm]
        · simp [hlv, hne_uv.symm]
      · by_cases h2 : i = u ∧ l = v
        · rcases h2 with ⟨rfl, rfl⟩
          have hjv : j ≠ l := fun h => h1 ⟨rfl, h⟩
          by_cases hju : j = i
          · subst hju; simp [isC3, hjv]
          · simp [hjv, hju]
        · by_cases h3 : j = u ∧ l = v
          · rcases h3 with ⟨rfl, rfl⟩
            have hiu : i ≠ j := fun h => h2 ⟨h, rfl⟩
            simp [hiu]
          · simp [h1, h2, h3]
    have hrewrite : finSumNat (n + 2) (fun i => finSumNat (n + 2) (fun j => finSumNat (n + 2) (fun l =>
        if (i = u ∧ j = v) ∨ (i = u ∧ l = v) ∨ (j = u ∧ l = v)
        then isC3 S' i j l + isC3 S i j l else 0))) =
      finSumNat (n + 2) (fun l => isC3 S' u v l + isC3 S u v l) +
      finSumNat (n + 2) (fun j => isC3 S' u j v + isC3 S u j v) +
      finSumNat (n + 2) (fun i => isC3 S' i u v + isC3 S i u v) := by
      have hstep : ∀ (i j : Fin (n + 2)),
          finSumNat (n + 2) (fun l => if (i = u ∧ j = v) ∨ (i = u ∧ l = v) ∨ (j = u ∧ l = v)
            then isC3 S' i j l + isC3 S i j l else 0) =
          (if i = u ∧ j = v then finSumNat (n + 2) (fun l => isC3 S' u v l + isC3 S u v l) else 0) +
          (if i = u then isC3 S' u j v + isC3 S u j v else 0) +
          (if j = u then isC3 S' i u v + isC3 S i u v else 0) := by
        intro i j
        have h1 : finSumNat (n + 2) (fun l => if (i = u ∧ j = v) ∨ (i = u ∧ l = v) ∨ (j = u ∧ l = v)
            then isC3 S' i j l + isC3 S i j l else 0) =
          finSumNat (n + 2) (fun l => if i = u ∧ j = v then isC3 S' u v l + isC3 S u v l else 0) +
          finSumNat (n + 2) (fun l => if i = u ∧ l = v then isC3 S' u j v + isC3 S u j v else 0) +
          finSumNat (n + 2) (fun l => if j = u ∧ l = v then isC3 S' i u v + isC3 S i u v else 0) := by
          rw [← finSumNat_add, ← finSumNat_add]
          apply finSumNat_congr; intro l; exact hdecomp i j l
        rw [h1]
        have ha : finSumNat (n + 2) (fun l => if i = u ∧ j = v then isC3 S' u v l + isC3 S u v l else 0) =
            if i = u ∧ j = v then finSumNat (n + 2) (fun l => isC3 S' u v l + isC3 S u v l) else 0 := by
          by_cases h : i = u ∧ j = v <;> simp [h, finSumNat_zero]
        have hb : finSumNat (n + 2) (fun l => if i = u ∧ l = v then isC3 S' u j v + isC3 S u j v else 0) =
            if i = u then isC3 S' u j v + isC3 S u j v else 0 := by
          by_cases h : i = u
          · simp only [h, true_and, ↓reduceIte]
            exact hsingle (n + 2) v (fun _ => isC3 S' u j v + isC3 S u j v)
          · simp [h, finSumNat_zero]
        have hc : finSumNat (n + 2) (fun l => if j = u ∧ l = v then isC3 S' i u v + isC3 S i u v else 0) =
            if j = u then isC3 S' i u v + isC3 S i u v else 0 := by
          by_cases h : j = u
          · simp only [h, true_and, ↓reduceIte]
            exact hsingle (n + 2) v (fun _ => isC3 S' i u v + isC3 S i u v)
          · simp [h, finSumNat_zero]
        rw [ha, hb, hc]
      have hstep2 : ∀ (i : Fin (n + 2)),
          finSumNat (n + 2) (fun j => finSumNat (n + 2) (fun l =>
            if (i = u ∧ j = v) ∨ (i = u ∧ l = v) ∨ (j = u ∧ l = v)
            then isC3 S' i j l + isC3 S i j l else 0)) =
          (if i = u then finSumNat (n + 2) (fun l => isC3 S' u v l + isC3 S u v l) else 0) +
          (if i = u then finSumNat (n + 2) (fun j => isC3 S' u j v + isC3 S u j v) else 0) +
          (isC3 S' i u v + isC3 S i u v) := by
        intro i
        have h1 : finSumNat (n + 2) (fun j => finSumNat (n + 2) (fun l =>
            if (i = u ∧ j = v) ∨ (i = u ∧ l = v) ∨ (j = u ∧ l = v)
            then isC3 S' i j l + isC3 S i j l else 0)) =
          finSumNat (n + 2) (fun j => if i = u ∧ j = v then finSumNat (n + 2) (fun l => isC3 S' u v l + isC3 S u v l) else 0) +
          finSumNat (n + 2) (fun j => if i = u then isC3 S' u j v + isC3 S u j v else 0) +
          finSumNat (n + 2) (fun j => if j = u then isC3 S' i u v + isC3 S i u v else 0) := by
          rw [← finSumNat_add, ← finSumNat_add]
          apply finSumNat_congr; intro j; exact hstep i j
        rw [h1]
        have ha : finSumNat (n + 2) (fun j => if i = u ∧ j = v then finSumNat (n + 2) (fun l => isC3 S' u v l + isC3 S u v l) else 0) =
            if i = u then finSumNat (n + 2) (fun l => isC3 S' u v l + isC3 S u v l) else 0 := by
          by_cases h : i = u
          · simp only [h, true_and, ↓reduceIte]
            exact hsingle (n + 2) v (fun _ => finSumNat (n + 2) (fun l => isC3 S' u v l + isC3 S u v l))
          · simp [h, finSumNat_zero]
        have hb : finSumNat (n + 2) (fun j => if i = u then isC3 S' u j v + isC3 S u j v else 0) =
            if i = u then finSumNat (n + 2) (fun j => isC3 S' u j v + isC3 S u j v) else 0 := by
          by_cases h : i = u <;> simp [h, finSumNat_zero]
        have hc : finSumNat (n + 2) (fun j => if j = u then isC3 S' i u v + isC3 S i u v else 0) =
            isC3 S' i u v + isC3 S i u v :=
          hsingle (n + 2) u (fun _ => isC3 S' i u v + isC3 S i u v)
        rw [ha, hb, hc]
      have hfinal : finSumNat (n + 2) (fun i => finSumNat (n + 2) (fun j => finSumNat (n + 2) (fun l =>
          if (i = u ∧ j = v) ∨ (i = u ∧ l = v) ∨ (j = u ∧ l = v)
          then isC3 S' i j l + isC3 S i j l else 0))) =
        finSumNat (n + 2) (fun i => if i = u then finSumNat (n + 2) (fun l => isC3 S' u v l + isC3 S u v l) else 0) +
        finSumNat (n + 2) (fun i => if i = u then finSumNat (n + 2) (fun j => isC3 S' u j v + isC3 S u j v) else 0) +
        finSumNat (n + 2) (fun i => isC3 S' i u v + isC3 S i u v) := by
        rw [← finSumNat_add, ← finSumNat_add]
        apply finSumNat_congr; intro i; exact hstep2 i
      rw [hfinal, hsingle (n + 2) u _, hsingle (n + 2) u _]
    rw [hrewrite]
    rw [finSumNat_skip_two huv (fun w => isC3 S' u v w + isC3 S u v w),
        finSumNat_skip_two huv (fun w => isC3 S' u w v + isC3 S u w v),
        finSumNat_skip_two huv (fun w => isC3 S' w u v + isC3 S w u v)]
    have hz1 : isC3 S' u v u + isC3 S u v u = 0 := by
      have hnot : ¬ (u.val < v.val ∧ v.val < u.val) := by omega
      have ha : isC3 S' u v u = 0 := by
        simp only [isC3]; split
        · next h => exact absurd ⟨h.1, h.2.1⟩ hnot
        · rfl
      have hb : isC3 S u v u = 0 := by
        simp only [isC3]; split
        · next h => exact absurd ⟨h.1, h.2.1⟩ hnot
        · rfl
      omega
    have hz2 : isC3 S' u v v + isC3 S u v v = 0 := by simp [isC3]
    have hz3 : isC3 S' u u v + isC3 S u u v = 0 := by simp [isC3]
    have hz6 : isC3 S' v u v + isC3 S v u v = 0 := by
      have hnot : ¬ (v.val < u.val ∧ u.val < v.val) := by omega
      have ha : isC3 S' v u v = 0 := by
        simp only [isC3]; split
        · next h => exact absurd ⟨h.1, h.2.1⟩ hnot
        · rfl
      have hb : isC3 S v u v = 0 := by
        simp only [isC3]; split
        · next h => exact absurd ⟨h.1, h.2.1⟩ hnot
        · rfl
      omega
    rw [hz1, hz2, hz3, hz6]
    simp only [Nat.add_zero]
    rw [← finSumNat_add, ← finSumNat_add]
  rw [hsplit3]
  -- Pointwise mod-2 equality for each third vertex w = delTwoLift u v r
  have hbet := between_count huv
  rw [← hbet]
  simp only [invTouch]
  rw [← finSumNat_add]
  apply finSumNat_mod2_congr
  intro r
  let w := delTwoLift u v r
  have hneu : w ≠ u := delTwoLift_ne_u huv r
  have hnev : w ≠ v := delTwoLift_ne_v huv r
  have hne_uv : u ≠ v := fun h => by have := congrArg Fin.val h; omega
  rcases hS with ⟨_, hskew, hpm⟩
  have hSuv := hpm u v hne_uv
  have hSuw' := hpm u w hneu.symm
  have hSvw' := hpm v w hnev.symm
  have hSwu : S w u = - S u w := hskew w u
  have hSwv : S w v = - S v w := hskew w v
  have hfl_uv : S' u v = - S u v := by simp [S', flipMat]
  have hfl_uw : S' u w = S u w := by simp [S', flipMat, hnev, hneu]
  have hfl_vw : S' v w = S v w := by simp [S', flipMat, hneu, hnev]
  have hfl_wu : S' w u = S w u := by simp [S', flipMat, hneu, hnev]
  have hfl_wv : S' w v = S w v := by simp [S', flipMat, hneu, hnev]
  change ((isC3 S' u v w + isC3 S u v w) + (isC3 S' u w v + isC3 S u w v) + (isC3 S' w u v + isC3 S w u v)) % 2 =
    ((invPair S u w + invPair S v w) + (if u.val < w.val ∧ w.val < v.val then 1 else 0)) % 2
  by_cases hw1 : w.val < u.val
  · have hnot1 : ¬ v.val < w.val := by omega
    have hnot2 : ¬ u.val < w.val := by omega
    have hlt_wv : w.val < v.val := by omega
    simp only [isC3, invPair, hw1, hnot1, hnot2, hlt_wv, huv, hfl_uv, hfl_wu, hfl_wv, hSwu, hSwv]
    rcases hSuv with h1 | h1 <;> rcases hSuw' with h2 | h2 <;> rcases hSvw' with h3 | h3 <;>
      simp [h1, h2, h3]
  · by_cases hw2 : w.val < v.val
    · have hlt_uw : u.val < w.val := by omega
      have hnot1 : ¬ v.val < w.val := by omega
      have hnot3 : ¬ w.val < u.val := by omega
      simp only [isC3, invPair, hlt_uw, hw2, hnot1, hnot3, huv, hfl_uv, hfl_uw, hfl_wv, hSwv]
      rcases hSuv with h1 | h1 <;> rcases hSuw' with h2 | h2 <;> rcases hSvw' with h3 | h3 <;>
        simp [h1, h2, h3]
    · have hlt_vw : v.val < w.val := by omega
      have hlt_uw : u.val < w.val := by omega
      have hnot1 : ¬ w.val < u.val := by omega
      have hnot2 : ¬ w.val < v.val := by omega
      simp only [isC3, invPair, hlt_vw, hlt_uw, hnot1, hnot2, huv, hfl_uv, hfl_uw, hfl_vw]
      rcases hSuv with h1 | h1 <;> rcases hSuw' with h2 | h2 <;> rcases hSvw' with h3 | h3 <;>
        simp [h1, h2, h3]

/-! ### Theorem 1: Universal Signed Mod-8 Pfaffian & Mod-16 Determinant Congruence -/

theorem invCount_zero_imp_trans {n : Nat} {S : Mat n} (hS : IsTournament n S)
    (h0 : invCount n S = 0) : S = transMat n := by
  have hzero_all : ∀ (i j : Fin n), i.val < j.val → S i j ≠ -1 := by
    intro i j hij hneg
    have hge1 : 1 ≤ invCount n S := by
      have hge_elem : ∀ {m : Nat} (f : Fin m → Nat) (p : Fin m), f p ≤ finSumNat m f := by
        intro m; induction m with
        | zero => intro _ p; exact Fin.elim0 p
        | succ m ih =>
          intro f p; simp only [finSumNat]
          by_cases hp : p.val = m
          · have hpeq : p = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hp; subst hpeq; omega
          · have hlt : p.val < m := by omega
            have := ih (fun x => f x.castSucc) ⟨p.val, hlt⟩
            have hpeq : (⟨p.val, hlt⟩ : Fin m).castSucc = p := Fin.ext rfl
            rw [hpeq] at this; omega
      have h1 := hge_elem (fun x => finSumNat n (fun y => if x.val < y.val ∧ S x y = -1 then 1 else 0)) i
      have h2 := hge_elem (fun y => if i.val < y.val ∧ S i y = -1 then 1 else 0) j
      simp [hij, hneg] at h2
      exact Nat.le_trans h2 h1
    omega
  rcases hS with ⟨hdiag, hskew, hpm⟩
  funext i j
  simp only [transMat]
  by_cases h1 : i.val < j.val
  · simp only [h1, ↓reduceIte]
    have hne : i ≠ j := fun h => by subst h; omega
    rcases hpm i j hne with hpos | hneg
    · exact hpos
    · exact absurd hneg (hzero_all i j h1)
  · by_cases h2 : j.val < i.val
    · simp only [h1, h2, ↓reduceIte]
      have hne : j ≠ i := fun h => by subst h; omega
      rcases hpm j i hne with hpos | hneg
      · rw [hskew i j, hpos]
      · exact absurd hneg (hzero_all j i h2)
    · have heq : i = j := Fin.ext (by omega)
      subst heq
      simp [h1, hdiag]

theorem exists_inv_of_pos {n : Nat} {S : Mat n} (hpos : 0 < invCount n S) :
    ∃ (u v : Fin n), u.val < v.val ∧ S u v = -1 := by
  have hex : ∀ {m : Nat} (f : Fin m → Nat), 0 < finSumNat m f → ∃ p : Fin m, 0 < f p := by
    intro m; induction m with
    | zero => intro f h; simp [finSumNat] at h
    | succ m ih =>
      intro f h; simp only [finSumNat] at h
      by_cases hlast : 0 < f ⟨m, Nat.lt_succ_self m⟩
      · exact ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩
      · have hprev : 0 < finSumNat m (fun x => f x.castSucc) := by omega
        rcases ih _ hprev with ⟨p, hp⟩
        exact ⟨p.castSucc, hp⟩
  rcases hex _ hpos with ⟨u, hu⟩
  rcases hex _ hu with ⟨v, hv⟩
  refine ⟨u, v, ?_⟩
  by_cases h : u.val < v.val ∧ S u v = -1
  · exact h
  · simp [h] at hv

theorem c3Count_trans (n : Nat) : c3Count n (transMat n) = 0 := by
  have hzero : ∀ (i j l : Fin n),
      (if i.val < j.val ∧ j.val < l.val ∧
          ((transMat n i j = 1 ∧ transMat n j l = 1 ∧ transMat n i l = -1) ∨
           (transMat n i j = -1 ∧ transMat n j l = -1 ∧ transMat n i l = 1))
       then 1 else 0) = 0 := by
    intro i j l
    by_cases h : i.val < j.val ∧ j.val < l.val
    · have hil : i.val < l.val := by omega
      simp [transMat, h.1, h.2, hil]
    · split
      · next hc => exact absurd ⟨hc.1, hc.2.1⟩ h
      · rfl
  simp only [c3Count]
  rw [finSumNat_congr (g := fun _ => 0)]
  · exact finSumNat_zero
  · intro i
    rw [finSumNat_congr (g := fun _ => 0)]
    · exact finSumNat_zero
    · intro j
      rw [finSumNat_congr (g := fun _ => 0)]
      · exact finSumNat_zero
      · intro l; exact hzero i j l

/-- Theorem 1 (Signed Mod-8 Pfaffian Congruence):
    For every `k` and every tournament `S` on `2*k` vertices,
    `pf k S ≡ (-1)^{inv(S)} * (1 + 4 * c3(S)) (mod 8)`. -/
theorem pf_mod8 : ∀ (k : Nat) (S : Mat (2 * k)), IsTournament (2 * k) S →
    (pf k S - signPow (invCount (2 * k) S) * (1 + 4 * (c3Count (2 * k) S : Int))) % 8 = 0 := by
  intro k
  induction k with
  | zero =>
    intro S _
    simp [pf, invCount, c3Count, finSumNat, signPow]
  | succ k ihk =>
    -- Induct on `m = invCount (2 * (k + 1)) S`
    have hgen : ∀ (m : Nat) (S : Mat (2 * (k + 1))),
        IsTournament (2 * (k + 1)) S → invCount (2 * (k + 1)) S = m →
        (pf (k + 1) S - signPow (invCount (2 * (k + 1)) S) * (1 + 4 * (c3Count (2 * (k + 1)) S : Int))) % 8 = 0 := by
      intro m
      induction m with
      | zero =>
        intro S hS hm
        have htr : S = transMat (2 * (k + 1)) := invCount_zero_imp_trans hS hm
        subst htr
        rw [pf_trans, hm, c3Count_trans]
        simp [signPow]
      | succ m ihm =>
        intro S hS hm
        have hpos : 0 < invCount (2 * (k + 1)) S := by omega
        rcases exists_inv_of_pos hpos with ⟨u, v, huv, hSuv⟩
        let S' := flipMat S u v
        have hne_uv : u ≠ v := fun h => by have := congrArg Fin.val h; omega
        have hS' : IsTournament (2 * (k + 1)) S' := flipMat_isTournament hS hne_uv
        have hinv' : invCount (2 * (k + 1)) S' = m := by
          have h := invCount_flip_neg hS huv hSuv
          dsimp only [S']
          omega
        have hih_S' := ihm S' hS' hinv'
        -- Express S = flipMat S' u v
        have hS_eq : S = flipMat S' u v := (flipMat_involutive S u v).symm
        have hS'uv : S' u v = 1 := by simp [S', flipMat, hSuv]
        have hflip := pf_flip k S' u v huv
        rw [← hS_eq, hS'uv] at hflip
        -- Apply outer IH `ihk` to `delTwo S' u v`
        have hdelS' : IsTournament (2 * k) (delTwo S' u v) := delTwo_isTournament hS' huv
        have hih_del := ihk (delTwo S' u v) hdelS'
        -- Parity of 3-cycles and inversions for S' -> S = flipMat S' u v
        have hc3_par : (c3Count (2 * (k + 1)) S + c3Count (2 * (k + 1)) S') % 2 =
            (invTouch S' u v + (v.val - u.val - 1)) % 2 := by
          have h := c3Count_flip_parity (n := 2 * k) hS' huv
          rw [← hS_eq] at h
          exact h
        have hinv_del : invCount (2 * (k + 1)) S' =
            invCount (2 * k) (delTwo S' u v) + invTouch S' u v := by
          have h := invCount_delTwo (n := 2 * k) S' huv
          rw [hS'uv] at h
          simp only [show ¬ ((1 : Int) = -1) by omega, ↓reduceIte, Nat.add_zero] at h
          exact h
        -- Combine mod-8 equations
        have hsS : signPow (invCount (2 * (k + 1)) S) = - signPow (invCount (2 * (k + 1)) S') := by
          rw [hm, hinv', signPow_succ]
        have hsRel : signPow (invCount (2 * (k + 1)) S') *
            signPow (invCount (2 * k) (delTwo S' u v)) *
            signPow (v.val - u.val - 1) =
            signPow (c3Count (2 * (k + 1)) S + c3Count (2 * (k + 1)) S') := by
          have hp1 : (invCount (2 * (k + 1)) S' + invCount (2 * k) (delTwo S' u v) + (v.val - u.val - 1)) % 2 =
              (c3Count (2 * (k + 1)) S + c3Count (2 * (k + 1)) S') % 2 := by
            omega
          simp only [signPow]
          split <;> split <;> split <;> split <;> omega
        have hpf_del_mod4 : (pf k (delTwo S' u v) - signPow (invCount (2 * k) (delTwo S' u v))) % 4 = 0 := by
          have hsDel_pm : signPow (invCount (2 * k) (delTwo S' u v)) = 1 ∨
              signPow (invCount (2 * k) (delTwo S' u v)) = -1 := by
            simp only [signPow]; split <;> simp
          rcases hsDel_pm with hd | hd <;> rw [hd] at hih_del ⊢ <;> omega
        have hsS'_pm : signPow (invCount (2 * (k + 1)) S') = 1 ∨ signPow (invCount (2 * (k + 1)) S') = -1 := by
          simp only [signPow]; split <;> simp
        have hsDel_pm : signPow (invCount (2 * k) (delTwo S' u v)) = 1 ∨ signPow (invCount (2 * k) (delTwo S' u v)) = -1 := by
          simp only [signPow]; split <;> simp
        have hsGap_pm : signPow (v.val - u.val - 1) = 1 ∨ signPow (v.val - u.val - 1) = -1 := by
          simp only [signPow]; split <;> simp
        rw [hflip, hsS]
        rcases hsS'_pm with h1 | h1 <;> rcases hsDel_pm with h2 | h2 <;> rcases hsGap_pm with h3 | h3 <;>
        · rw [h1] at hih_S' hsRel ⊢
          rw [h2] at hpf_del_mod4 hsRel
          rw [h3] at hsRel ⊢
          simp only [signPow] at hsRel
          split at hsRel <;> omega
    intro S hS
    exact hgen (invCount (2 * (k + 1)) S) S hS rfl

/-- Theorem 1b (Mod-16 Determinant / Pfaffian-Square Congruence):
    For every `k` and every tournament `S` on `2*k` vertices,
    `pf(S)^2 ≡ 1 + 8 * c3(S) (mod 16)`. -/
theorem pf_sq_mod16 (k : Nat) (S : Mat (2 * k)) (hS : IsTournament (2 * k) S) :
    (pf k S * pf k S - (1 + 8 * (c3Count (2 * k) S : Int))) % 16 = 0 := by
  have h8 := pf_mod8 k S hS
  let s : Int := signPow (invCount (2 * k) S)
  let c : Int := (c3Count (2 * k) S : Int)
  have hs_pm : s = 1 ∨ s = -1 := by simp only [s, signPow]; split <;> simp
  have hdiv : ∃ q : Int, pf k S = s * (1 + 4 * c) + 8 * q := by
    refine ⟨(pf k S - s * (1 + 4 * c)) / 8, ?_⟩
    have hrem : (pf k S - s * (1 + 4 * c)) % 8 = 0 := h8
    omega
  rcases hdiv with ⟨q, hq⟩
  rw [hq]
  have hmul_const : ∀ (a b x y : Int), (a * x) * (b * y) = (a * b) * (x * y) := by
    intro a b x y
    calc (a * x) * (b * y) = a * (x * (b * y)) := Int.mul_assoc _ _ _
      _ = a * (b * (x * y)) := by rw [Int.mul_left_comm x b y]
      _ = (a * b) * (x * y) := (Int.mul_assoc _ _ _).symm
  have hm1 : (4 * c) * (4 * c) = 16 * (c * c) := hmul_const 4 4 c c
  have hm2 : (4 * c) * (8 * q) = 32 * (c * q) := hmul_const 4 8 c q
  have hm3 : (8 * q) * (4 * c) = 32 * (c * q) := by rw [Int.mul_comm, hm2]
  have hm4 : (8 * q) * (8 * q) = 64 * (q * q) := hmul_const 8 8 q q
  rcases hs_pm with hs | hs
  · rw [hs]
    have h1 : 1 * (1 + 4 * c) + 8 * q = 1 + 4 * c + 8 * q := by omega
    rw [h1]
    have h2 : (1 + 4 * c + 8 * q) * (1 + 4 * c + 8 * q) =
        1 + 8 * c + 16 * (c * c + q + 4 * (c * q) + 4 * (q * q)) := by
      simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, hm1, hm2, hm3, hm4]
      omega
    rw [h2]; omega
  · rw [hs]
    have h1 : -1 * (1 + 4 * c) + 8 * q = -(1 + 4 * c) + 8 * q := by omega
    rw [h1]
    have h2 : (-(1 + 4 * c) + 8 * q) * (-(1 + 4 * c) + 8 * q) =
        1 + 8 * c + 16 * (c * c - q - 4 * (c * q) + 4 * (q * q)) := by
      have hcomm : (8 * q) * (1 + 4 * c) = (1 + 4 * c) * (8 * q) := Int.mul_comm _ _
      have hsq : (-(1 + 4 * c) + 8 * q) * (-(1 + 4 * c) + 8 * q) =
          (1 + 4 * c) * (1 + 4 * c) - 2 * ((1 + 4 * c) * (8 * q)) + (8 * q) * (8 * q) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, hcomm]
        omega
      rw [hsq]
      simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, hm1, hm2, hm4]
      omega
    rw [h2]; omega

end TournamentPfaffianMod16
