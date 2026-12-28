import TournamentPfaffianMod16.Core
import TournamentPfaffianMod16.Mod8
import TournamentPfaffianMod16.Obstruction

namespace TournamentPfaffianMod16

theorem finSumNat_eq_zero {n : Nat} {f : Fin n → Nat} (h : ∀ i, f i = 0) :
    finSumNat n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumNat, ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

/-! ### Canonical Signed Pfaffian `pStar`, Restricted In-Degrees, and Directed 4-Cycles -/

/-- Canonical signed Pfaffian `P*(S) = (-1)^{inv(S)} * Pf(S)`. -/
def pStar (k : Nat) (S : Mat (2 * k)) : Int :=
  signPow (invCount (2 * k) S) * pf k S

/-- In-degree of vertex `w` from `V \ {u, v}` in an `(n+2)`-vertex tournament `S`. -/
def inDegRest {n : Nat} (S : Mat (n + 2)) (u v w : Fin (n + 2)) : Nat :=
  finSumNat n (fun x => if S (delTwoLift u v x) w = 1 then 1 else 0)

/-- Indicator that `{a, b, c, d}` (`a < b < c < d`) induces a strong 4-tournament
    (equivalently, contains a unique directed 4-cycle). -/
def isStrong4 {n : Nat} (S : Mat n) (a b c d : Fin n) : Nat :=
  if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
     let da := (if S a b = 1 then 1 else 0) + (if S a c = 1 then 1 else 0) + (if S a d = 1 then 1 else 0)
     let db := (if S b a = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) + (if S b d = 1 then 1 else 0)
     let dc := (if S c a = 1 then 1 else 0) + (if S c b = 1 then 1 else 0) + (if S c d = 1 then 1 else 0)
     let dd := (if S d a = 1 then 1 else 0) + (if S d b = 1 then 1 else 0) + (if S d c = 1 then 1 else 0)
     (da = 1 ∨ da = 2) ∧ (db = 1 ∨ db = 2) ∧ (dc = 1 ∨ dc = 2) ∧ (dd = 1 ∨ dd = 2)
  then 1 else 0

/-- Order-independent indicator that 4 distinct vertices `u, v, x, y` induce a strong 4-tournament. -/
def isStrong4U {n : Nat} (S : Mat n) (u v x y : Fin n) : Nat :=
  let du := (if S u v = 1 then 1 else 0) + (if S u x = 1 then 1 else 0) + (if S u y = 1 then 1 else 0)
  let dv := (if S v u = 1 then 1 else 0) + (if S v x = 1 then 1 else 0) + (if S v y = 1 then 1 else 0)
  let dx := (if S x u = 1 then 1 else 0) + (if S x v = 1 then 1 else 0) + (if S x y = 1 then 1 else 0)
  let dy := (if S y u = 1 then 1 else 0) + (if S y v = 1 then 1 else 0) + (if S y x = 1 then 1 else 0)
  if (du = 1 ∨ du = 2) ∧ (dv = 1 ∨ dv = 2) ∧ (dx = 1 ∨ dx = 2) ∧ (dy = 1 ∨ dy = 2) then 1 else 0

/-- Order-independent indicator that 3 distinct vertices `a, b, c` form a directed 3-cycle. -/
def isC3U {n : Nat} (S : Mat n) (a b c : Fin n) : Nat :=
  if (S a b = 1 ∧ S b c = 1 ∧ S c a = 1) ∨ (S a b = -1 ∧ S b c = -1 ∧ S c a = -1) then 1 else 0

/-- Number of directed 4-cycles in `S`. -/
def c4Count (n : Nat) (S : Mat n) : Nat :=
  finSumNat n (fun a =>
    finSumNat n (fun b =>
      finSumNat n (fun c =>
        finSumNat n (fun d => isStrong4 S a b c d))))

/-! ### Theorem 1(2): Exact Arc-Flip Recurrence for `pStar` -/

theorem invTouch_parity_eq_inDegRest {n : Nat} {S : Mat (n + 2)} (hS : IsTournament (n + 2) S)
    {u v : Fin (n + 2)} (huv : u.val < v.val) :
    (invTouch S u v + (v.val - u.val - 1)) % 2 =
      (inDegRest S u v u + inDegRest S u v v) % 2 := by
  rcases hS with ⟨_, hskew, hpm⟩
  have hbet : v.val - u.val - 1 =
      finSumNat n (fun x => if u.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < v.val then 1 else 0) :=
    (between_count huv).symm
  rw [invTouch, hbet, inDegRest, inDegRest, ← finSumNat_add, ← finSumNat_add]
  apply finSumNat_mod2_congr
  intro x
  have hne_u : delTwoLift u v x ≠ u := delTwoLift_ne_u huv x
  have hne_v : delTwoLift u v x ≠ v := delTwoLift_ne_v huv x
  generalize delTwoLift u v x = w at hne_u hne_v ⊢
  have hwu := hpm w u hne_u
  have hwv := hpm w v hne_v
  have huw : S u w = - S w u := hskew u w
  have hvw : S v w = - S w v := hskew v w
  have hlt_u : w.val ≠ u.val := fun h => hne_u (Fin.ext h)
  have hlt_v : w.val ≠ v.val := fun h => hne_v (Fin.ext h)
  simp only [invPair]
  have hu_iff : u.val < w.val ↔ ¬ w.val < u.val := by omega
  have hv_iff : v.val < w.val ↔ ¬ w.val < v.val := by omega
  rcases hwu with hwu1 | hwu2 <;> rcases hwv with hwv1 | hwv2
  · rw [hwu1] at huw; rw [hwv1] at hvw
    by_cases h1 : w.val < u.val <;> by_cases h2 : w.val < v.val <;>
      simp [hwu1, hwv1, huw, hvw, hu_iff, hv_iff, h1, h2] <;> omega
  · rw [hwu1] at huw; rw [hwv2] at hvw
    by_cases h1 : w.val < u.val <;> by_cases h2 : w.val < v.val <;>
      simp [hwu1, hwv2, huw, hvw, hu_iff, hv_iff, h1, h2] <;> omega
  · rw [hwu2] at huw; rw [hwv1] at hvw
    by_cases h1 : w.val < u.val <;> by_cases h2 : w.val < v.val <;>
      simp [hwu2, hwv1, huw, hvw, hu_iff, hv_iff, h1, h2] <;> omega
  · rw [hwu2] at huw; rw [hwv2] at hvw
    by_cases h1 : w.val < u.val <;> by_cases h2 : w.val < v.val <;>
      simp [hwu2, hwv2, huw, hvw, hu_iff, hv_iff, h1, h2] <;> omega

/-- Theorem 1(2): Exact arc-flip recurrence for `P*(S)` on any arc `(u, v)` with `u < v` and `S u v = 1`. -/
theorem pStar_flip_add {k : Nat} {S : Mat (2 * (k + 1))} (hS : IsTournament (2 * (k + 1)) S)
    {u v : Fin (2 * (k + 1))} (huv : u.val < v.val) (hpos : S u v = 1) :
    pStar (k + 1) (flipMat S u v) + pStar (k + 1) S =
      2 * signPow (inDegRest S u v u + inDegRest S u v v) * pStar k (delTwo S u v) := by
  unfold pStar
  have hpf := pf_flip k S u v huv
  rw [hpos, Int.mul_one] at hpf
  have hinv_flip : invCount (2 * (k + 1)) (flipMat S u v) = invCount (2 * (k + 1)) S + 1 :=
    invCount_flip_pos hS huv hpos
  have hinv_del : invCount (2 * (k + 1)) S =
      invCount (2 * k) (delTwo S u v) + invTouch S u v := by
    have hd := invCount_delTwo S huv
    rw [hpos] at hd
    simp only [show (1 : Int) ≠ -1 by omega, ↓reduceIte, Nat.add_zero] at hd
    exact hd
  have hpar := invTouch_parity_eq_inDegRest hS huv
  rw [hinv_flip, hpf, signPow_succ]
  have hsp_mul : signPow (invCount (2 * (k + 1)) S) * signPow (v.val - u.val - 1) =
      signPow (invCount (2 * k) (delTwo S u v)) * signPow (inDegRest S u v u + inDegRest S u v v) := by
    rw [hinv_del, ← signPow_add, ← signPow_add]
    have hmod : (invCount (2 * k) (delTwo S u v) + invTouch S u v + (v.val - u.val - 1)) % 2 =
        (invCount (2 * k) (delTwo S u v) + (inDegRest S u v u + inDegRest S u v v)) % 2 := by
      omega
    simp only [signPow, hmod]
  have h1 : -signPow (invCount (2 * (k + 1)) S) *
        (pf (k + 1) S - 2 * signPow (v.val - u.val - 1) * pf k (delTwo S u v)) +
      signPow (invCount (2 * (k + 1)) S) * pf (k + 1) S =
      2 * (signPow (invCount (2 * (k + 1)) S) * signPow (v.val - u.val - 1)) * pf k (delTwo S u v) := by
    generalize signPow (invCount (2 * (k + 1)) S) = a
    generalize signPow (v.val - u.val - 1) = b
    generalize pf (k + 1) S = p
    generalize pf k (delTwo S u v) = q
    have e1 : -a * (p - 2 * b * q) = -(a * p) + 2 * (a * b) * q := by
      rw [Int.neg_mul, Int.mul_sub, Int.neg_sub]
      have : a * (2 * b * q) = 2 * (a * b) * q := by
        rw [← Int.mul_assoc, Int.mul_left_comm a 2 b, Int.mul_assoc]
      rw [this]; omega
    rw [e1]; omega
  rw [h1, hsp_mul]
  let s1 := signPow (invCount (2 * k) (delTwo S u v))
  let s2 := signPow (inDegRest S u v u + inDegRest S u v v)
  let q := pf k (delTwo S u v)
  rw [Int.mul_comm s1 s2, ← Int.mul_assoc, Int.mul_assoc (2 * s2) s1 q]

/-! ### Exact `c3` and Mod-2 `c4` Arc-Flip Decompositions -/

/-- Count of vertices `x ∈ V \ {u, v}` forming a 3-cycle with `{u, v}` in either `S` or `flipMat S u v`
    (equivalently `x ∈ C ∪ D`, i.e., `S u x ≠ S v x`). -/
def cdCount {n : Nat} (S : Mat (n + 2)) (u v : Fin (n + 2)) : Nat :=
  finSumNat n (fun x => if S u (delTwoLift u v x) ≠ S v (delTwoLift u v x) then 1 else 0)

/-- Number of 3-cycles in `S` containing vertex `w` and two vertices from `V \ {u, v}`. -/
def c3Touch {n : Nat} (S : Mat (n + 2)) (u v w : Fin (n + 2)) : Nat :=
  finSumNat n (fun x =>
    finSumNat n (fun y =>
      if x.val < y.val then isC3U S w (delTwoLift u v x) (delTwoLift u v y) else 0))

theorem cdCount_parity_eq_inDegRest {n : Nat} {S : Mat (n + 2)} (hS : IsTournament (n + 2) S)
    {u v : Fin (n + 2)} (huv : u.val < v.val) :
    cdCount S u v % 2 = (inDegRest S u v u + inDegRest S u v v) % 2 := by
  rcases hS with ⟨_, hskew, hpm⟩
  rw [cdCount, inDegRest, inDegRest, ← finSumNat_add]
  apply finSumNat_mod2_congr
  intro x
  have hne_u := delTwoLift_ne_u huv x
  have hne_v := delTwoLift_ne_v huv x
  generalize delTwoLift u v x = w at hne_u hne_v ⊢
  have hwu := hpm w u hne_u
  have hwv := hpm w v hne_v
  have huw : S u w = - S w u := hskew u w
  have hvw : S v w = - S w v := hskew v w
  rcases hwu with h1 | h1 <;> rcases hwv with h2 | h2 <;> simp [huw, hvw, h1, h2]

theorem isC3_eq_zero_of_not_lt {n : Nat} (S : Mat n) {a b c : Fin n}
    (h : ¬ (a.val < b.val ∧ b.val < c.val)) : isC3 S a b c = 0 := by
  unfold isC3
  by_cases h1 : a.val < b.val
  · by_cases h2 : b.val < c.val
    · exact absurd ⟨h1, h2⟩ h
    · simp [h1, h2]
  · simp [h1]

theorem isC3_eq_isC3U {n : Nat} {S : Mat n} (hS : IsTournament n S)
    {a b c : Fin n} (hab : a.val < b.val) (hbc : b.val < c.val) :
    isC3 S a b c = isC3U S a b c := by
  have hca : S c a = - S a c := hS.2.1 c a
  have hne : a ≠ c := fun h => by have := congrArg Fin.val h; omega
  rcases hS.2.2 a c hne with hac | hac <;>
    simp [isC3, isC3U, hab, hbc, hca, hac]

theorem isC3U_symm_ab {n : Nat} {S : Mat n} (hS : IsTournament n S) (a b c : Fin n) :
    isC3U S a b c = isC3U S b a c := by
  have h1 := hS.2.1 a b
  have h2 := hS.2.1 b c
  have h3 := hS.2.1 c a
  by_cases hab : a = b
  · subst hab; simp [isC3U, hS.1]
  by_cases hbc : b = c
  · subst hbc; simp [isC3U, hS.1]
  by_cases hca : c = a
  · subst hca; simp [isC3U, hS.1]
  rcases hS.2.2 a b hab with e1 | e1 <;>
  rcases hS.2.2 b c hbc with e2 | e2 <;>
  rcases hS.2.2 c a hca with e3 | e3 <;>
    simp [isC3U, e1, e2, e3, hS.2.1 b a, hS.2.1 c b, hS.2.1 a c]

theorem isC3U_cyc {n : Nat} (S : Mat n) (a b c : Fin n) :
    isC3U S a b c = isC3U S b c a := by
  simp only [isC3U]
  by_cases h : (S a b = 1 ∧ S b c = 1 ∧ S c a = 1) ∨ (S a b = -1 ∧ S b c = -1 ∧ S c a = -1)
  · have h' : (S b c = 1 ∧ S c a = 1 ∧ S a b = 1) ∨ (S b c = -1 ∧ S c a = -1 ∧ S a b = -1) := by
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h2, h3, h1⟩
      · exact Or.inr ⟨h2, h3, h1⟩
    simp [h, h']
  · have h' : ¬((S b c = 1 ∧ S c a = 1 ∧ S a b = 1) ∨ (S b c = -1 ∧ S c a = -1 ∧ S a b = -1)) := by
      intro hc; apply h
      rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h3, h1, h2⟩
      · exact Or.inr ⟨h3, h1, h2⟩
    simp [h, h']

/-- Helper: number of unordered pairs `{x < y}` in `Fin n` where `P x` and `P y` both hold
    equals `r * (r - 1) / 2` where `r = #{x | P x}`. -/
theorem pairs_of_pred {n : Nat} (P : Fin n → Bool) :
    2 * finSumNat n (fun x => finSumNat n (fun y => if x.val < y.val ∧ P x = true ∧ P y = true then 1 else 0)) =
      finSumNat n (fun x => if P x = true then 1 else 0) *
      (finSumNat n (fun x => if P x = true then 1 else 0) - 1) := by
  induction n with
  | zero => simp [finSumNat]
  | succ m ih =>
    let P' : Fin m → Bool := fun x => P x.castSucc
    have ih' := ih P'
    let r := finSumNat m (fun x => if P' x = true then 1 else 0)
    have hsplit : finSumNat (m + 1) (fun x => finSumNat (m + 1) (fun y =>
        if x.val < y.val ∧ P x = true ∧ P y = true then 1 else 0)) =
      finSumNat m (fun x => finSumNat m (fun y =>
        if x.val < y.val ∧ P' x = true ∧ P' y = true then 1 else 0)) +
      (if P ⟨m, Nat.lt_succ_self m⟩ = true then r else 0) := by
      simp only [finSumNat]
      have hlast : finSumNat m (fun y =>
          if m < y.castSucc.val ∧ P ⟨m, Nat.lt_succ_self m⟩ = true ∧ P y.castSucc = true then 1 else 0) = 0 := by
        apply finSumNat_eq_zero; intro y
        have hy : y.val < m := y.isLt
        have hnot : ¬ (m < y.castSucc.val) := by simp only [Fin.val_castSucc]; omega
        simp only [hnot, false_and, ↓reduceIte]
      rw [hlast]
      simp only [Nat.lt_irrefl, false_and, ↓reduceIte, Nat.add_zero]
      rw [finSumNat_add]
      congr 1
      cases hPm : P ⟨m, Nat.lt_succ_self m⟩
      · simp only [Bool.false_eq_true, and_false, ↓reduceIte]
        exact finSumNat_eq_zero (fun _ => rfl)
      · simp only [↓reduceIte]
        apply finSumNat_congr; intro x
        have hx : x.val < m := x.isLt
        simp [hx, P']
    rw [hsplit]
    have hr_succ : finSumNat (m + 1) (fun x => if P x = true then 1 else 0) =
        r + (if P ⟨m, Nat.lt_succ_self m⟩ = true then 1 else 0) := by
      simp only [finSumNat]; rfl
    rw [hr_succ]
    cases hPm : P ⟨m, Nat.lt_succ_self m⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih'
    · simp only [↓reduceIte, Nat.add_sub_cancel]
      have hstep : (r + 1) * r = r * (r - 1) + 2 * r := by
        cases r with
        | zero => simp
        | succ t =>
          simp only [Nat.add_sub_cancel]
          have e1 : (t + 1 + 1) * (t + 1) = (t + 1) * t + 2 * (t + 1) := by
            have := Nat.add_mul t 2 (t + 1)
            rw [Nat.mul_comm t (t + 1)] at this
            omega
          exact e1
      have hih_r : 2 * finSumNat m (fun x => finSumNat m (fun y =>
          if x.val < y.val ∧ P' x = true ∧ P' y = true then 1 else 0)) = r * (r - 1) := ih'
      omega

/-- Exact `c3(S') + c3(S)` decomposition under flipping arc `(u, v)`. -/
theorem c3Count_flip_add_exact {n : Nat} {S : Mat (n + 2)} (hS : IsTournament (n + 2) S)
    {u v : Fin (n + 2)} (huv : u.val < v.val) :
    c3Count (n + 2) (flipMat S u v) + c3Count (n + 2) S =
      2 * c3Count n (delTwo S u v) + 2 * (c3Touch S u v u + c3Touch S u v v) + cdCount S u v := by
  let S' := flipMat S u v
  have hS' : IsTournament (n + 2) S' := by
    rcases hS with ⟨hd, hs, hp⟩
    refine ⟨fun i => ?_, fun i j => ?_, fun i j hne => ?_⟩
    · simp only [S', flipMat]
      split
      · rw [hd]; simp
      · exact hd i
    · simp only [S', flipMat]
      by_cases h1 : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
      · have h2 : (j = u ∧ i = v) ∨ (j = v ∧ i = u) := by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        simp [h1, h2, hs i j]
      · have h2 : ¬((j = u ∧ i = v) ∨ (j = v ∧ i = u)) := by intro hc; apply h1; rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        simp [h1, h2, hs i j]
    · simp only [S', flipMat]
      split
      · rcases hp i j hne with h | h <;> simp [h]
      · exact hp i j hne
  have hsplit_any : ∀ (T : Mat (n + 2)), IsTournament (n + 2) T →
      c3Count (n + 2) T =
        c3Count n (delTwo T u v) +
        c3Touch T u v u + c3Touch T u v v +
        finSumNat n (fun x => isC3U T u v (delTwoLift u v x)) := by
    intro T hT
    -- Decompose the triple sum `c3Count (n+2) T` by membership of `{u, v}`
    have htriple : c3Count (n + 2) T =
        finSumNat (n + 2) (fun i => finSumNat (n + 2) (fun j => finSumNat (n + 2) (fun l => isC3 T i j l))) := rfl
    rw [htriple]
    -- Split outer index `i` via `finSumNat_skip_two huv`
    have h1 : ∀ f : Fin (n + 2) → Nat,
        finSumNat (n + 2) f = finSumNat n (fun x => f (delTwoLift u v x)) + f u + f v := fun f => finSumNat_skip_two huv f
    -- Apply to i, j, l systematically:
    -- Better: split `finSumNat (n+2) i` into `i ∉ {u,v}`, `i = u`, `i = v`,
    -- then split `j` and `l` similarly, and simplify every term where `i ≥ j` or `j ≥ l`!
    rw [finSumNat_skip_two huv]
    -- Term A: i = delTwoLift x
    have hA : finSumNat n (fun x => finSumNat (n + 2) (fun j => finSumNat (n + 2) (fun l => isC3 T (delTwoLift u v x) j l))) =
        c3Count n (delTwo T u v) +
        finSumNat n (fun x => finSumNat n (fun y =>
          (if (delTwoLift u v x).val < u.val ∧ u.val < (delTwoLift u v y).val then isC3U T u (delTwoLift u v x) (delTwoLift u v y) else 0) +
          (if (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < u.val then isC3U T u (delTwoLift u v x) (delTwoLift u v y) else 0))) +
        finSumNat n (fun x => finSumNat n (fun y =>
          (if (delTwoLift u v x).val < v.val ∧ v.val < (delTwoLift u v y).val then isC3U T v (delTwoLift u v x) (delTwoLift u v y) else 0) +
          (if (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < v.val then isC3U T v (delTwoLift u v x) (delTwoLift u v y) else 0))) +
        finSumNat n (fun x => if (delTwoLift u v x).val < u.val then isC3U T u v (delTwoLift u v x) else 0) := by
      -- For fixed x, split j and l using `finSumNat_skip_two huv`
      have hinner : ∀ x : Fin n,
          finSumNat (n + 2) (fun j => finSumNat (n + 2) (fun l => isC3 T (delTwoLift u v x) j l)) =
          finSumNat n (fun y => finSumNat n (fun z => isC3 (delTwo T u v) x y z)) +
          finSumNat n (fun y =>
            (if (delTwoLift u v x).val < u.val ∧ u.val < (delTwoLift u v y).val then isC3U T u (delTwoLift u v x) (delTwoLift u v y) else 0) +
            (if (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < u.val then isC3U T u (delTwoLift u v x) (delTwoLift u v y) else 0)) +
          finSumNat n (fun y =>
            (if (delTwoLift u v x).val < v.val ∧ v.val < (delTwoLift u v y).val then isC3U T v (delTwoLift u v x) (delTwoLift u v y) else 0) +
            (if (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < v.val then isC3U T v (delTwoLift u v x) (delTwoLift u v y) else 0)) +
          (if (delTwoLift u v x).val < u.val then isC3U T u v (delTwoLift u v x) else 0) := by
        intro x
        rw [finSumNat_skip_two huv]
        -- 3 parts for j: delTwoLift y, u, v
        have hj1 : finSumNat n (fun y => finSumNat (n + 2) (fun l => isC3 T (delTwoLift u v x) (delTwoLift u v y) l)) =
            finSumNat n (fun y => finSumNat n (fun z => isC3 (delTwo T u v) x y z)) +
            finSumNat n (fun y => if (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < u.val then isC3U T u (delTwoLift u v x) (delTwoLift u v y) else 0) +
            finSumNat n (fun y => if (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < v.val then isC3U T v (delTwoLift u v x) (delTwoLift u v y) else 0) := by
          have : ∀ y : Fin n,
              finSumNat (n + 2) (fun l => isC3 T (delTwoLift u v x) (delTwoLift u v y) l) =
              finSumNat n (fun z => isC3 (delTwo T u v) x y z) +
              (if (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < u.val then isC3U T u (delTwoLift u v x) (delTwoLift u v y) else 0) +
              (if (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < v.val then isC3U T v (delTwoLift u v x) (delTwoLift u v y) else 0) := by
            intro y
            rw [finSumNat_skip_two huv]
            congr 1
            · congr 1
              · apply finSumNat_congr; intro z
                simp only [isC3, delTwo_eq, delTwoLift_lt_iff huv]; rfl
              · by_cases hxy : (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < u.val
                · simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
                  exact (isC3_eq_isC3U hT hxy.1 hxy.2).trans ((isC3U_cyc T _ _ _).trans (isC3U_cyc T _ _ _))
                · simp only [hxy, ↓reduceIte]
                  exact isC3_eq_zero_of_not_lt T hxy
            · by_cases hxy : (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < v.val
              · simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
                exact (isC3_eq_isC3U hT hxy.1 hxy.2).trans ((isC3U_cyc T _ _ _).trans (isC3U_cyc T _ _ _))
              · simp only [hxy, ↓reduceIte]
                exact isC3_eq_zero_of_not_lt T hxy
          rw [finSumNat_congr this]
          rw [finSumNat_add, finSumNat_add]
        have hj2 : finSumNat (n + 2) (fun l => isC3 T (delTwoLift u v x) u l) =
            finSumNat n (fun y => if (delTwoLift u v x).val < u.val ∧ u.val < (delTwoLift u v y).val then isC3U T u (delTwoLift u v x) (delTwoLift u v y) else 0) +
            (if (delTwoLift u v x).val < u.val then isC3U T u v (delTwoLift u v x) else 0) := by
          rw [finSumNat_skip_two huv]
          have hlu : isC3 T (delTwoLift u v x) u u = 0 := by simp [isC3]
          rw [hlu, Nat.add_zero]
          congr 1
          · apply finSumNat_congr; intro y
            by_cases hxy : (delTwoLift u v x).val < u.val ∧ u.val < (delTwoLift u v y).val
            · simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
              exact (isC3_eq_isC3U hT hxy.1 hxy.2).trans (isC3U_symm_ab hT _ _ _)
            · simp only [hxy, ↓reduceIte]
              exact isC3_eq_zero_of_not_lt T hxy
          · by_cases hxu : (delTwoLift u v x).val < u.val
            · simp only [hxu, ↓reduceIte]
              rw [isC3_eq_isC3U hT hxu huv, isC3U_cyc]
            · simp only [hxu, ↓reduceIte]
              exact isC3_eq_zero_of_not_lt T (fun h => hxu h.1)
        have hj3 : finSumNat (n + 2) (fun l => isC3 T (delTwoLift u v x) v l) =
            finSumNat n (fun y => if (delTwoLift u v x).val < v.val ∧ v.val < (delTwoLift u v y).val then isC3U T v (delTwoLift u v x) (delTwoLift u v y) else 0) := by
          rw [finSumNat_skip_two huv]
          have hlu : isC3 T (delTwoLift u v x) v u = 0 :=
            isC3_eq_zero_of_not_lt T (by omega)
          have hlv : isC3 T (delTwoLift u v x) v v = 0 := by simp [isC3]
          simp only [hlu, hlv, Nat.add_zero]
          apply finSumNat_congr; intro y
          by_cases hxy : (delTwoLift u v x).val < v.val ∧ v.val < (delTwoLift u v y).val
          · simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
            exact (isC3_eq_isC3U hT hxy.1 hxy.2).trans (isC3U_symm_ab hT _ _ _)
          · simp only [hxy, ↓reduceIte]
            exact isC3_eq_zero_of_not_lt T hxy
        rw [hj1, hj2, hj3, finSumNat_add, finSumNat_add]
        omega
      rw [finSumNat_congr hinner]
      rw [finSumNat_add, finSumNat_add, finSumNat_add]
      rfl
    -- Term B: i = u
    have hB : finSumNat (n + 2) (fun j => finSumNat (n + 2) (fun l => isC3 T u j l)) =
        finSumNat n (fun x => finSumNat n (fun y =>
          if u.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < (delTwoLift u v y).val
          then isC3U T u (delTwoLift u v x) (delTwoLift u v y) else 0)) +
        finSumNat n (fun x =>
          if u.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < v.val then isC3U T u v (delTwoLift u v x) else 0) +
        finSumNat n (fun x =>
          if v.val < (delTwoLift u v x).val then isC3U T u v (delTwoLift u v x) else 0) := by
      rw [finSumNat_skip_two huv]
      have hju : finSumNat (n + 2) (fun l => isC3 T u u l) = 0 := by
        apply finSumNat_eq_zero; intro l; simp [isC3]
      rw [hju, Nat.add_zero]
      have hjv : finSumNat (n + 2) (fun l => isC3 T u v l) =
          finSumNat n (fun x => if v.val < (delTwoLift u v x).val then isC3U T u v (delTwoLift u v x) else 0) := by
        rw [finSumNat_skip_two huv]
        have h1 : isC3 T u v u = 0 := isC3_eq_zero_of_not_lt T (by omega)
        have h2 : isC3 T u v v = 0 := isC3_eq_zero_of_not_lt T (by omega)
        simp only [h1, h2, Nat.add_zero]
        apply finSumNat_congr; intro x
        by_cases hvx : v.val < (delTwoLift u v x).val
        · simp only [hvx, ↓reduceIte]
          exact isC3_eq_isC3U hT huv hvx
        · simp only [hvx, ↓reduceIte]
          exact isC3_eq_zero_of_not_lt T (fun h => hvx h.2)
      rw [hjv]
      congr 1
      have hrest : ∀ x : Fin n,
          finSumNat (n + 2) (fun l => isC3 T u (delTwoLift u v x) l) =
          finSumNat n (fun y =>
            if u.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < (delTwoLift u v y).val
            then isC3U T u (delTwoLift u v x) (delTwoLift u v y) else 0) +
          (if u.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < v.val then isC3U T u v (delTwoLift u v x) else 0) := by
        intro x
        rw [finSumNat_skip_two huv]
        have hlu : isC3 T u (delTwoLift u v x) u = 0 := isC3_eq_zero_of_not_lt T (by omega)
        rw [hlu, Nat.add_zero]
        congr 1
        · apply finSumNat_congr; intro y
          by_cases hxy : u.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < (delTwoLift u v y).val
          · simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
            exact isC3_eq_isC3U hT hxy.1 hxy.2
          · simp only [hxy, ↓reduceIte]
            exact isC3_eq_zero_of_not_lt T hxy
        · by_cases hxv : u.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < v.val
          · simp only [hxv.1, hxv.2, and_self, ↓reduceIte]
            exact (isC3_eq_isC3U hT hxv.1 hxv.2).trans
              ((isC3U_cyc T _ _ _).trans ((isC3U_cyc T _ _ _).trans (isC3U_symm_ab hT _ _ _)))
          · simp only [hxv, ↓reduceIte]
            exact isC3_eq_zero_of_not_lt T hxv
      rw [finSumNat_congr hrest]
      exact finSumNat_add _ _
    -- Term C: i = v
    have hC : finSumNat (n + 2) (fun j => finSumNat (n + 2) (fun l => isC3 T v j l)) =
        finSumNat n (fun x => finSumNat n (fun y =>
          if v.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < (delTwoLift u v y).val
          then isC3U T v (delTwoLift u v x) (delTwoLift u v y) else 0)) := by
      rw [finSumNat_skip_two huv]
      have hju : finSumNat (n + 2) (fun l => isC3 T v u l) = 0 := by
        apply finSumNat_eq_zero; intro l; exact isC3_eq_zero_of_not_lt T (by omega)
      have hjv : finSumNat (n + 2) (fun l => isC3 T v v l) = 0 := by
        apply finSumNat_eq_zero; intro l; exact isC3_eq_zero_of_not_lt T (by omega)
      simp only [hju, hjv, Nat.add_zero]
      apply finSumNat_congr; intro x
      rw [finSumNat_skip_two huv]
      have hlu : isC3 T v (delTwoLift u v x) u = 0 := isC3_eq_zero_of_not_lt T (by omega)
      have hlv : isC3 T v (delTwoLift u v x) v = 0 := isC3_eq_zero_of_not_lt T (by omega)
      simp only [hlu, hlv, Nat.add_zero]
      apply finSumNat_congr; intro y
      by_cases hxy : v.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < (delTwoLift u v y).val
      · simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
        exact isC3_eq_isC3U hT hxy.1 hxy.2
      · simp only [hxy, ↓reduceIte]
        exact isC3_eq_zero_of_not_lt T hxy
    rw [hA, hB, hC]
    -- Recombine the 3 cases of w relative to {x < y} for u, v, and x relative to {u < v}
    have hcomb_u :
        finSumNat n (fun x => finSumNat n (fun y =>
          (if (delTwoLift u v x).val < u.val ∧ u.val < (delTwoLift u v y).val then isC3U T u (delTwoLift u v x) (delTwoLift u v y) else 0) +
          (if (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < u.val then isC3U T u (delTwoLift u v x) (delTwoLift u v y) else 0))) +
        finSumNat n (fun x => finSumNat n (fun y =>
          if u.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < (delTwoLift u v y).val
          then isC3U T u (delTwoLift u v x) (delTwoLift u v y) else 0)) =
        c3Touch T u v u := by
      rw [c3Touch, ← finSumNat_add]
      apply finSumNat_congr; intro x
      rw [← finSumNat_add]
      apply finSumNat_congr; intro y
      have hlt := delTwoLift_lt_iff huv x y
      have hxu : (delTwoLift u v x).val ≠ u.val := fun h => delTwoLift_ne_u huv x (Fin.ext h)
      have hyu : (delTwoLift u v y).val ≠ u.val := fun h => delTwoLift_ne_u huv y (Fin.ext h)
      by_cases hxy : x.val < y.val
      · have hxy' : (delTwoLift u v x).val < (delTwoLift u v y).val := hlt.mpr hxy
        simp only [hxy, ↓reduceIte]
        repeat (split <;> try omega)
      · have hxy' : ¬ (delTwoLift u v x).val < (delTwoLift u v y).val := fun h => hxy (hlt.mp h)
        simp only [hxy, ↓reduceIte]
        repeat (split <;> try omega)
    have hcomb_v :
        finSumNat n (fun x => finSumNat n (fun y =>
          (if (delTwoLift u v x).val < v.val ∧ v.val < (delTwoLift u v y).val then isC3U T v (delTwoLift u v x) (delTwoLift u v y) else 0) +
          (if (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < v.val then isC3U T v (delTwoLift u v x) (delTwoLift u v y) else 0))) +
        finSumNat n (fun x => finSumNat n (fun y =>
          if v.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < (delTwoLift u v y).val
          then isC3U T v (delTwoLift u v x) (delTwoLift u v y) else 0)) =
        c3Touch T u v v := by
      rw [c3Touch, ← finSumNat_add]
      apply finSumNat_congr; intro x
      rw [← finSumNat_add]
      apply finSumNat_congr; intro y
      have hlt := delTwoLift_lt_iff huv x y
      have hxv : (delTwoLift u v x).val ≠ v.val := fun h => delTwoLift_ne_v huv x (Fin.ext h)
      have hyv : (delTwoLift u v y).val ≠ v.val := fun h => delTwoLift_ne_v huv y (Fin.ext h)
      by_cases hxy : x.val < y.val
      · have hxy' : (delTwoLift u v x).val < (delTwoLift u v y).val := hlt.mpr hxy
        simp only [hxy, ↓reduceIte]
        repeat (split <;> try omega)
      · have hxy' : ¬ (delTwoLift u v x).val < (delTwoLift u v y).val := fun h => hxy (hlt.mp h)
        simp only [hxy, ↓reduceIte]
        repeat (split <;> try omega)
    have hcomb_uv :
        finSumNat n (fun x => if (delTwoLift u v x).val < u.val then isC3U T u v (delTwoLift u v x) else 0) +
        finSumNat n (fun x => if u.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < v.val then isC3U T u v (delTwoLift u v x) else 0) +
        finSumNat n (fun x => if v.val < (delTwoLift u v x).val then isC3U T u v (delTwoLift u v x) else 0) =
        finSumNat n (fun x => isC3U T u v (delTwoLift u v x)) := by
      rw [← finSumNat_add, ← finSumNat_add]
      apply finSumNat_congr; intro x
      have hxu : (delTwoLift u v x).val ≠ u.val := fun h => delTwoLift_ne_u huv x (Fin.ext h)
      have hxv : (delTwoLift u v x).val ≠ v.val := fun h => delTwoLift_ne_v huv x (Fin.ext h)
      repeat (split <;> try omega)
    omega
  rw [hsplit_any S' hS', hsplit_any S hS]
  have hdel_eq : delTwo S' u v = delTwo S u v := by
    funext r c
    simp only [delTwo_eq, S', flipMat]
    have h1 : delTwoLift u v r ≠ u := delTwoLift_ne_u huv r
    have h2 : delTwoLift u v r ≠ v := delTwoLift_ne_v huv r
    simp [h1, h2]
  have htouch_u : c3Touch S' u v u = c3Touch S u v u := by
    apply finSumNat_congr; intro x; apply finSumNat_congr; intro y
    split
    · simp only [isC3U, S', flipMat]
      have hx1 := delTwoLift_ne_u huv x; have hx2 := delTwoLift_ne_v huv x
      have hy1 := delTwoLift_ne_u huv y; have hy2 := delTwoLift_ne_v huv y
      simp [hx1, hx2, hy1, hy2]
    · rfl
  have htouch_v : c3Touch S' u v v = c3Touch S u v v := by
    apply finSumNat_congr; intro x; apply finSumNat_congr; intro y
    split
    · simp only [isC3U, S', flipMat]
      have hx1 := delTwoLift_ne_u huv x; have hx2 := delTwoLift_ne_v huv x
      have hy1 := delTwoLift_ne_u huv y; have hy2 := delTwoLift_ne_v huv y
      simp [hx1, hx2, hy1, hy2]
    · rfl
  have huv_sum :
      finSumNat n (fun x => isC3U S' u v (delTwoLift u v x)) +
      finSumNat n (fun x => isC3U S u v (delTwoLift u v x)) = cdCount S u v := by
    rw [cdCount, ← finSumNat_add]
    apply finSumNat_congr; intro x
    have hne_uw' : u ≠ delTwoLift u v x := (delTwoLift_ne_u huv x).symm
    have hne_vw' : v ≠ delTwoLift u v x := (delTwoLift_ne_v huv x).symm
    generalize delTwoLift u v x = w at hne_uw' hne_vw' ⊢
    have hne_uv : u ≠ v := fun h => by have := congrArg Fin.val h; omega
    have hwu : S w u = - S u w := hS.2.1 w u
    have hS'uv : S' u v = - S u v := by simp [S', flipMat]
    have hS'vw : S' v w = S v w := by simp [S', flipMat, hne_vw'.symm, hne_uw'.symm]
    have hS'wu : S' w u = S w u := by simp [S', flipMat, hne_uw'.symm, hne_vw'.symm]
    rcases hS.2.2 u v hne_uv with e1 | e1 <;>
    rcases hS.2.2 u w hne_uw' with e2 | e2 <;>
    rcases hS.2.2 v w hne_vw' with e3 | e3 <;>
      simp [isC3U, hS'uv, hS'vw, hS'wu, hwu, e1, e2, e3]
  rw [hdel_eq, htouch_u, htouch_v]
  omega

/-- Pointwise 32-case mod-2 four-vertex identity: for any distinct `u, v, x, y` in a tournament `S`,
    flipping arc `(u, v)` changes the strong-4 indicator of `{u, v, x, y}` by
    `isC3U S u x y + isC3U S v x y + 1[x ∈ C∪D ∧ y ∈ C∪D] (mod 2)`. -/
theorem fourVertex_mod2_identity {n : Nat} {S : Mat n} (hS : IsTournament n S)
    {u v x y : Fin n} (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y)
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    (isStrong4U (flipMat S u v) u v x y + isStrong4U S u v x y) % 2 =
      (isC3U S u x y + isC3U S v x y +
        if S u x ≠ S v x ∧ S u y ≠ S v y then 1 else 0) % 2 := by
  have hS'uv : flipMat S u v u v = - S u v := by simp [flipMat]
  have hS'vu : flipMat S u v v u = - S v u := by simp [flipMat]
  have hS'ux : flipMat S u v u x = S u x := by simp [flipMat, hvx.symm, hux.symm]
  have hS'xu : flipMat S u v x u = S x u := by simp [flipMat, hvx.symm, hux.symm]
  have hS'uy : flipMat S u v u y = S u y := by simp [flipMat, hvy.symm, huy.symm]
  have hS'yu : flipMat S u v y u = S y u := by simp [flipMat, hvy.symm, huy.symm]
  have hS'vx : flipMat S u v v x = S v x := by simp [flipMat, hux.symm, hvx.symm]
  have hS'xv : flipMat S u v x v = S x v := by simp [flipMat, hux.symm, hvx.symm]
  have hS'vy : flipMat S u v v y = S v y := by simp [flipMat, huy.symm, hvy.symm]
  have hS'yv : flipMat S u v y v = S y v := by simp [flipMat, huy.symm, hvy.symm]
  have hS'xy : flipMat S u v x y = S x y := by simp [flipMat, hux.symm, hvx.symm, huy.symm, hvy.symm]
  have hS'yx : flipMat S u v y x = S y x := by simp [flipMat, hux.symm, hvx.symm, huy.symm, hvy.symm]
  have hs1 := hS.2.1 v u
  have hs2 := hS.2.1 x u
  have hs3 := hS.2.1 y u
  have hs4 := hS.2.1 x v
  have hs5 := hS.2.1 y v
  have hs6 := hS.2.1 y x
  rcases hS.2.2 u v huv with e1 | e1 <;>
  rcases hS.2.2 u x hux with e2 | e2 <;>
  rcases hS.2.2 u y huy with e3 | e3 <;>
  rcases hS.2.2 v x hvx with e4 | e4 <;>
  rcases hS.2.2 v y hvy with e5 | e5 <;>
  rcases hS.2.2 x y hxy with e6 | e6 <;>
    simp [isStrong4U, isC3U, hS'uv, hS'vu, hS'ux, hS'xu, hS'uy, hS'yu,
          hS'vx, hS'xv, hS'vy, hS'yv, hS'xy, hS'yx,
          hs1, hs2, hs3, hs4, hs5, hs6, e1, e2, e3, e4, e5, e6]

theorem isStrong4U_perm {n : Nat} (S : Mat n) (a b c d : Fin n) :
    isStrong4U S a b c d = isStrong4U S b a c d ∧
    isStrong4U S a b c d = isStrong4U S a c b d ∧
    isStrong4U S a b c d = isStrong4U S a b d c := by
  refine ⟨?_, ?_, ?_⟩
  · unfold isStrong4U; dsimp only
    by_cases h : ((if S a b = 1 then 1 else 0) + (if S a c = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) = 1 ∨
                  (if S a b = 1 then 1 else 0) + (if S a c = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) = 2) ∧
                 ((if S b a = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) = 1 ∨
                  (if S b a = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) = 2) ∧
                 ((if S c a = 1 then 1 else 0) + (if S c b = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 1 ∨
                  (if S c a = 1 then 1 else 0) + (if S c b = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 2) ∧
                 ((if S d a = 1 then 1 else 0) + (if S d b = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) = 1 ∨
                  (if S d a = 1 then 1 else 0) + (if S d b = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) = 2)
    · simp only [h]
      have h' : ((if S b a = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) = 1 ∨
                 (if S b a = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) = 2) ∧
                ((if S a b = 1 then 1 else 0) + (if S a c = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) = 1 ∨
                 (if S a b = 1 then 1 else 0) + (if S a c = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) = 2) ∧
                ((if S c b = 1 then 1 else 0) + (if S c a = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 1 ∨
                 (if S c b = 1 then 1 else 0) + (if S c a = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 2) ∧
                ((if S d b = 1 then 1 else 0) + (if S d a = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) = 1 ∨
                 (if S d b = 1 then 1 else 0) + (if S d a = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) = 2) := by omega
      simp only [h']
    · simp only [h]
      have h' : ¬(((if S b a = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) = 1 ∨
                   (if S b a = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) = 2) ∧
                  ((if S a b = 1 then 1 else 0) + (if S a c = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) = 1 ∨
                   (if S a b = 1 then 1 else 0) + (if S a c = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) = 2) ∧
                  ((if S c b = 1 then 1 else 0) + (if S c a = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 1 ∨
                   (if S c b = 1 then 1 else 0) + (if S c a = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 2) ∧
                  ((if S d b = 1 then 1 else 0) + (if S d a = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) = 1 ∨
                   (if S d b = 1 then 1 else 0) + (if S d a = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) = 2)) := by omega
      simp only [h']
  · unfold isStrong4U; dsimp only
    by_cases h : ((if S a b = 1 then 1 else 0) + (if S a c = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) = 1 ∨
                  (if S a b = 1 then 1 else 0) + (if S a c = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) = 2) ∧
                 ((if S b a = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) = 1 ∨
                  (if S b a = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) = 2) ∧
                 ((if S c a = 1 then 1 else 0) + (if S c b = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 1 ∨
                  (if S c a = 1 then 1 else 0) + (if S c b = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 2) ∧
                 ((if S d a = 1 then 1 else 0) + (if S d b = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) = 1 ∨
                  (if S d a = 1 then 1 else 0) + (if S d b = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) = 2)
    · simp only [h]
      have h' : ((if S a c = 1 then 1 else 0) + (if S a b = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) = 1 ∨
                 (if S a c = 1 then 1 else 0) + (if S a b = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) = 2) ∧
                ((if S c a = 1 then 1 else 0) + (if S c b = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 1 ∨
                 (if S c a = 1 then 1 else 0) + (if S c b = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 2) ∧
                ((if S b a = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) = 1 ∨
                 (if S b a = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) = 2) ∧
                ((if S d a = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) + (if S d b = 1 then 1 else 0) = 1 ∨
                 (if S d a = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) + (if S d b = 1 then 1 else 0) = 2) := by omega
      simp only [h']
    · simp only [h]
      have h' : ¬(((if S a c = 1 then 1 else 0) + (if S a b = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) = 1 ∨
                   (if S a c = 1 then 1 else 0) + (if S a b = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) = 2) ∧
                  ((if S c a = 1 then 1 else 0) + (if S c b = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 1 ∨
                   (if S c a = 1 then 1 else 0) + (if S c b = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 2) ∧
                  ((if S b a = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) = 1 ∨
                   (if S b a = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) = 2) ∧
                  ((if S d a = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) + (if S d b = 1 then 1 else 0) = 1 ∨
                   (if S d a = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) + (if S d b = 1 then 1 else 0) = 2)) := by omega
      simp only [h']
  · unfold isStrong4U; dsimp only
    by_cases h : ((if S a b = 1 then 1 else 0) + (if S a c = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) = 1 ∨
                  (if S a b = 1 then 1 else 0) + (if S a c = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) = 2) ∧
                 ((if S b a = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) = 1 ∨
                  (if S b a = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) = 2) ∧
                 ((if S c a = 1 then 1 else 0) + (if S c b = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 1 ∨
                  (if S c a = 1 then 1 else 0) + (if S c b = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 2) ∧
                 ((if S d a = 1 then 1 else 0) + (if S d b = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) = 1 ∨
                  (if S d a = 1 then 1 else 0) + (if S d b = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) = 2)
    · simp only [h]
      have h' : ((if S a b = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) + (if S a c = 1 then 1 else 0) = 1 ∨
                 (if S a b = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) + (if S a c = 1 then 1 else 0) = 2) ∧
                ((if S b a = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) = 1 ∨
                 (if S b a = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) = 2) ∧
                ((if S d a = 1 then 1 else 0) + (if S d b = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) = 1 ∨
                 (if S d a = 1 then 1 else 0) + (if S d b = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) = 2) ∧
                ((if S c a = 1 then 1 else 0) + (if S c b = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 1 ∨
                 (if S c a = 1 then 1 else 0) + (if S c b = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 2) := by omega
      simp only [h']
    · simp only [h]
      have h' : ¬(((if S a b = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) + (if S a c = 1 then 1 else 0) = 1 ∨
                   (if S a b = 1 then 1 else 0) + (if S a d = 1 then 1 else 0) + (if S a c = 1 then 1 else 0) = 2) ∧
                  ((if S b a = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) = 1 ∨
                   (if S b a = 1 then 1 else 0) + (if S b d = 1 then 1 else 0) + (if S b c = 1 then 1 else 0) = 2) ∧
                  ((if S d a = 1 then 1 else 0) + (if S d b = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) = 1 ∨
                   (if S d a = 1 then 1 else 0) + (if S d b = 1 then 1 else 0) + (if S d c = 1 then 1 else 0) = 2) ∧
                  ((if S c a = 1 then 1 else 0) + (if S c b = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 1 ∨
                   (if S c a = 1 then 1 else 0) + (if S c b = 1 then 1 else 0) + (if S c d = 1 then 1 else 0) = 2)) := by omega
      simp only [h']

/-- Mod-2 change in `c4Count` under flipping arc `(u, v)`. -/
theorem c4Count_flip_parity {n : Nat} {S : Mat (n + 2)} (hS : IsTournament (n + 2) S)
    {u v : Fin (n + 2)} (huv : u.val < v.val) :
    (c4Count (n + 2) (flipMat S u v) + c4Count (n + 2) S) % 2 =
      (c3Touch S u v u + c3Touch S u v v + cdCount S u v * (cdCount S u v - 1) / 2) % 2 := by
  let S' := flipMat S u v
  -- Any 4-tuple not containing BOTH u and v has identical isStrong4 in S' and S,
  -- so its contribution to `c4(S') + c4(S)` is even (0 mod 2)!
  -- Only 4-tuples containing BOTH u and v can differ, and each such 4-tuple corresponds
  -- uniquely to a pair `x < y` in `Fin n` via `{u, v, delTwoLift x, delTwoLift y}`.
  have hsum_mod2 :
      (c4Count (n + 2) S' + c4Count (n + 2) S) % 2 =
      (finSumNat n (fun x => finSumNat n (fun y =>
        if x.val < y.val then
          isStrong4U S' u v (delTwoLift u v x) (delTwoLift u v y) +
          isStrong4U S u v (delTwoLift u v x) (delTwoLift u v y)
        else 0))) % 2 := by
    -- Express `c4(S') + c4(S)` as a single 4-fold sum of `(isStrong4 S' + isStrong4 S)`.
    -- Every term where `¬(u ∈ {a,b,c,d} ∧ v ∈ {a,b,c,d})` has `isStrong4 S' = isStrong4 S`, hence sum is `2 * ... ≡ 0 (mod 2)`.
    have h4eq : ∀ (a b c d : Fin (n + 2)),
        (isStrong4 S' a b c d + isStrong4 S a b c d) % 2 =
        if (a = u ∨ b = u ∨ c = u ∨ d = u) ∧ (a = v ∨ b = v ∨ c = v ∨ d = v)
        then (isStrong4 S' a b c d + isStrong4 S a b c d) % 2
        else 0 := by
      intro a b c d
      split
      · rfl
      · rename_i hnot
        have heq : isStrong4 S' a b c d = isStrong4 S a b c d := by
          have hpair : ∀ p q : Fin (n + 2),
              (p = a ∨ p = b ∨ p = c ∨ p = d) → (q = a ∨ q = b ∨ q = c ∨ q = d) →
              S' p q = S p q := by
            intro p q hp hq
            simp only [S', flipMat]
            split
            · rename_i hfl
              exfalso; apply hnot
              rcases hfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨by rcases hp with rfl | rfl | rfl | rfl <;> simp, by rcases hq with rfl | rfl | rfl | rfl <;> simp⟩
              · exact ⟨by rcases hq with rfl | rfl | rfl | rfl <;> simp, by rcases hp with rfl | rfl | rfl | rfl <;> simp⟩
            · rfl
          simp only [isStrong4,
            hpair a b (Or.inl rfl) (Or.inr (Or.inl rfl)),
            hpair a c (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))),
            hpair a d (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))),
            hpair b a (Or.inr (Or.inl rfl)) (Or.inl rfl),
            hpair b c (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))),
            hpair b d (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))),
            hpair c a (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl),
            hpair c b (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)),
            hpair c d (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))),
            hpair d a (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl),
            hpair d b (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)),
            hpair d c (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl)))]
        rw [heq]; omega
    -- Now notice that for `a < b < c < d` with `u, v ∈ {a, b, c, d}` and `u < v`,
    -- there are exactly 6 possible positions of `(u, v)` among `(a, b, c, d)`:
    -- (a,b)=(u,v), (a,c)=(u,v), (a,d)=(u,v), (b,c)=(u,v), (b,d)=(u,v), (c,d)=(u,v).
    -- In every case, `isStrong4 T a b c d = isStrong4U T u v x y` where `x < y` are the other two vertices!
    let F (a b c d : Fin (n + 2)) : Nat :=
      if (a = u ∨ b = u ∨ c = u ∨ d = u) ∧ (a = v ∨ b = v ∨ c = v ∨ d = v)
      then isStrong4 S' a b c d + isStrong4 S a b c d
      else 0
    have hstep1 : (c4Count (n + 2) S' + c4Count (n + 2) S) % 2 =
        (finSumNat (n + 2) (fun a => finSumNat (n + 2) (fun b =>
          finSumNat (n + 2) (fun c => finSumNat (n + 2) (fun d => F a b c d))))) % 2 := by
      simp only [c4Count]
      rw [← finSumNat_add]
      apply finSumNat_mod2_congr; intro a
      rw [← finSumNat_add]
      apply finSumNat_mod2_congr; intro b
      rw [← finSumNat_add]
      apply finSumNat_mod2_congr; intro c
      rw [← finSumNat_add]
      apply finSumNat_mod2_congr; intro d
      simp only [F]
      rw [h4eq a b c d]
      split <;> rfl
    rw [hstep1]
    -- Show the 4-fold sum of `F` equals the 2-fold sum over `x < y` of `isStrong4U S' u v + isStrong4U S u v` EXACTLY!
    have hF_exact :
        finSumNat (n + 2) (fun a => finSumNat (n + 2) (fun b =>
          finSumNat (n + 2) (fun c => finSumNat (n + 2) (fun d => F a b c d)))) =
        finSumNat n (fun x => finSumNat n (fun y =>
          if x.val < y.val then
            isStrong4U S' u v (delTwoLift u v x) (delTwoLift u v y) +
            isStrong4U S u v (delTwoLift u v x) (delTwoLift u v y)
          else 0)) := by
      -- Helper: for any `a < b < c < d`, `isStrong4 T a b c d = isStrong4U T a b c d`
      have hst : ∀ (T : Mat (n + 2)) (a b c d : Fin (n + 2)),
          a.val < b.val → b.val < c.val → c.val < d.val →
          isStrong4 T a b c d = isStrong4U T a b c d := by
        intro T a b c d h1 h2 h3; simp [isStrong4, isStrong4U, h1, h2, h3]
      have hst_zero : ∀ (T : Mat (n + 2)) a b c d, ¬(a.val < b.val ∧ b.val < c.val ∧ c.val < d.val) → isStrong4 T a b c d = 0 := by
        intro T a b c d hnot
        unfold isStrong4
        by_cases h1 : a.val < b.val
        · by_cases h2 : b.val < c.val
          · by_cases h3 : c.val < d.val
            · exact absurd ⟨h1, h2, h3⟩ hnot
            · simp [h1, h2, h3]
          · simp [h1, h2]
        · simp [h1]
      have hF_zero_order : ∀ a b c d, ¬(a.val < b.val ∧ b.val < c.val ∧ c.val < d.val) → F a b c d = 0 := by
        intro a b c d hnot
        simp only [F, hst_zero S' a b c d hnot, hst_zero S a b c d hnot, Nat.add_zero, ite_self]
      -- Helper: symmetry of `isStrong4U` for all 6 shuffles of `(u, v)` and `(x, y)`
      have hperm_ab : ∀ T x y, isStrong4U T u v x y = isStrong4U T u v x y := fun _ _ _ => rfl
      have hperm_ac : ∀ T x y, isStrong4U T u x v y = isStrong4U T u v x y := fun T x y => (isStrong4U_perm T u x v y).2.1
      have hperm_ad : ∀ T x y, isStrong4U T u x y v = isStrong4U T u v x y := fun T x y => by
        rw [(isStrong4U_perm T u x y v).2.2, (isStrong4U_perm T u x v y).2.1]
      have hperm_bc : ∀ T x y, isStrong4U T x u v y = isStrong4U T u v x y := fun T x y => by
        rw [(isStrong4U_perm T x u v y).1, (isStrong4U_perm T u x v y).2.1]
      have hperm_bd : ∀ T x y, isStrong4U T x u y v = isStrong4U T u v x y := fun T x y => by
        rw [(isStrong4U_perm T x u y v).1, (isStrong4U_perm T u x y v).2.2, (isStrong4U_perm T u x v y).2.1]
      have hperm_cd : ∀ T x y, isStrong4U T x y u v = isStrong4U T u v x y := fun T x y => by
        rw [(isStrong4U_perm T x y u v).2.1, (isStrong4U_perm T x u y v).1,
            (isStrong4U_perm T u x y v).2.2, (isStrong4U_perm T u x v y).2.1]
      -- Split `a` via `finSumNat_skip_two huv`:
      -- a = v gives 0 (since u < v < b < c < d cannot contain u)
      -- a = u gives 3 subcases: (u,v,x,y), (u,x,v,y), (u,x,y,v)
      -- a = delTwoLift x gives 3 subcases: (x,u,v,y), (x,u,y,v), (x,y,u,v)
      let G (x y : Fin n) : Nat :=
        isStrong4U S' u v (delTwoLift u v x) (delTwoLift u v y) +
        isStrong4U S u v (delTwoLift u v x) (delTwoLift u v y)
      rw [finSumNat_skip_two huv]
      -- a = v: always 0
      have hav : finSumNat (n + 2) (fun b => finSumNat (n + 2) (fun c => finSumNat (n + 2) (fun d => F v b c d))) = 0 := by
        apply finSumNat_eq_zero; intro b; apply finSumNat_eq_zero; intro c; apply finSumNat_eq_zero; intro d
        by_cases hord : v.val < b.val ∧ b.val < c.val ∧ c.val < d.val
        · simp only [F]
          have hnu : ¬(v = u ∨ b = u ∨ c = u ∨ d = u) := by
            intro hc; rcases hc with rfl | rfl | rfl | rfl <;> omega
          simp [hnu]
        · exact hF_zero_order v b c d hord
      rw [hav, Nat.add_zero]
      -- a = u:
      have hau : finSumNat (n + 2) (fun b => finSumNat (n + 2) (fun c => finSumNat (n + 2) (fun d => F u b c d))) =
          finSumNat n (fun x => finSumNat n (fun y =>
            (if v.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < (delTwoLift u v y).val then G x y else 0) +
            (if u.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < v.val ∧ v.val < (delTwoLift u v y).val then G x y else 0) +
            (if u.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < v.val then G x y else 0))) := by
        rw [finSumNat_skip_two huv]
        have hbu : finSumNat (n + 2) (fun c => finSumNat (n + 2) (fun d => F u u c d)) = 0 := by
          apply finSumNat_eq_zero; intro c; apply finSumNat_eq_zero; intro d
          exact hF_zero_order u u c d (by omega)
        rw [hbu, Nat.add_zero]
        -- b = v:
        have hbv : finSumNat (n + 2) (fun c => finSumNat (n + 2) (fun d => F u v c d)) =
            finSumNat n (fun x => finSumNat n (fun y =>
              if v.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < (delTwoLift u v y).val then G x y else 0)) := by
          rw [finSumNat_skip_two huv]
          have hcu : finSumNat (n + 2) (fun d => F u v u d) = 0 := by
            apply finSumNat_eq_zero; intro d; exact hF_zero_order u v u d (by omega)
          have hcv : finSumNat (n + 2) (fun d => F u v v d) = 0 := by
            apply finSumNat_eq_zero; intro d; exact hF_zero_order u v v d (by omega)
          simp only [hcu, hcv, Nat.add_zero]
          apply finSumNat_congr; intro x
          rw [finSumNat_skip_two huv]
          have hdu : F u v (delTwoLift u v x) u = 0 := hF_zero_order _ _ _ _ (by omega)
          have hdv : F u v (delTwoLift u v x) v = 0 := hF_zero_order _ _ _ _ (by omega)
          simp only [hdu, hdv, Nat.add_zero]
          apply finSumNat_congr; intro y
          by_cases hord : v.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < (delTwoLift u v y).val
          · simp only [hord, ↓reduceIte, F, true_or, or_true, and_self, G]
            rw [hst S' _ _ _ _ huv hord.1 hord.2, hst S _ _ _ _ huv hord.1 hord.2]
          · simp only [hord, ↓reduceIte]
            exact hF_zero_order _ _ _ _ (fun h => hord ⟨h.2.1, h.2.2⟩)
        -- b = delTwoLift x:
        have hbx : finSumNat n (fun x => finSumNat (n + 2) (fun c => finSumNat (n + 2) (fun d => F u (delTwoLift u v x) c d))) =
            finSumNat n (fun x => finSumNat n (fun y =>
              (if u.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < v.val ∧ v.val < (delTwoLift u v y).val then G x y else 0) +
              (if u.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < v.val then G x y else 0))) := by
          apply finSumNat_congr; intro x
          rw [finSumNat_skip_two huv]
          have hcu : finSumNat (n + 2) (fun d => F u (delTwoLift u v x) u d) = 0 := by
            apply finSumNat_eq_zero; intro d; exact hF_zero_order _ _ _ _ (by omega)
          rw [hcu, Nat.add_zero]
          have hcv : finSumNat (n + 2) (fun d => F u (delTwoLift u v x) v d) =
              finSumNat n (fun y =>
                if u.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < v.val ∧ v.val < (delTwoLift u v y).val then G x y else 0) := by
            rw [finSumNat_skip_two huv]
            have hdu : F u (delTwoLift u v x) v u = 0 := hF_zero_order _ _ _ _ (by omega)
            have hdv : F u (delTwoLift u v x) v v = 0 := hF_zero_order _ _ _ _ (by omega)
            simp only [hdu, hdv, Nat.add_zero]
            apply finSumNat_congr; intro y
            by_cases hord : u.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < v.val ∧ v.val < (delTwoLift u v y).val
            · simp only [hord, ↓reduceIte, F, true_or, or_true, and_self, G]
              rw [hst S' _ _ _ _ hord.1 hord.2.1 hord.2.2, hst S _ _ _ _ hord.1 hord.2.1 hord.2.2,
                  hperm_ac S', hperm_ac S]
            · simp only [hord, ↓reduceIte]
              exact hF_zero_order _ _ _ _ hord
          have hcy : finSumNat n (fun y => finSumNat (n + 2) (fun d => F u (delTwoLift u v x) (delTwoLift u v y) d)) =
              finSumNat n (fun y =>
                if u.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < v.val then G x y else 0) := by
            apply finSumNat_congr; intro y
            rw [finSumNat_skip_two huv]
            have hdu : F u (delTwoLift u v x) (delTwoLift u v y) u = 0 := hF_zero_order _ _ _ _ (by omega)
            have hdz : finSumNat n (fun z => F u (delTwoLift u v x) (delTwoLift u v y) (delTwoLift u v z)) = 0 := by
              apply finSumNat_eq_zero; intro z
              simp only [F]
              have hnv : ¬(u = v ∨ delTwoLift u v x = v ∨ delTwoLift u v y = v ∨ delTwoLift u v z = v) := by
                intro hc
                rcases hc with h | h | h | h
                · have := congrArg Fin.val h; omega
                · exact delTwoLift_ne_v huv x h
                · exact delTwoLift_ne_v huv y h
                · exact delTwoLift_ne_v huv z h
              simp [hnv]
            simp only [hdz, hdu, Nat.zero_add, Nat.add_zero]
            by_cases hord : u.val < (delTwoLift u v x).val ∧ (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < v.val
            · simp only [hord, ↓reduceIte, F, true_or, or_true, and_self, G]
              rw [hst S' _ _ _ _ hord.1 hord.2.1 hord.2.2, hst S _ _ _ _ hord.1 hord.2.1 hord.2.2,
                  hperm_ad S', hperm_ad S]
            · simp only [hord, ↓reduceIte]
              exact hF_zero_order _ _ _ _ hord
          rw [hcv, hcy, Nat.add_comm, ← finSumNat_add]
        rw [hbv, hbx]
        rw [← finSumNat_add]
        apply finSumNat_congr; intro x
        rw [← finSumNat_add]
        apply finSumNat_congr; intro y
        omega
      -- a = delTwoLift x:
      have hax : finSumNat n (fun x => finSumNat (n + 2) (fun b => finSumNat (n + 2) (fun c => finSumNat (n + 2) (fun d => F (delTwoLift u v x) b c d)))) =
          finSumNat n (fun x => finSumNat n (fun y =>
            (if (delTwoLift u v x).val < u.val ∧ v.val < (delTwoLift u v y).val then G x y else 0) +
            (if (delTwoLift u v x).val < u.val ∧ u.val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < v.val then G x y else 0) +
            (if (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < u.val then G x y else 0))) := by
        apply finSumNat_congr; intro x
        rw [finSumNat_skip_two huv]
        have hbv : finSumNat (n + 2) (fun c => finSumNat (n + 2) (fun d => F (delTwoLift u v x) v c d)) = 0 := by
          apply finSumNat_eq_zero; intro c; apply finSumNat_eq_zero; intro d
          by_cases hord : (delTwoLift u v x).val < v.val ∧ v.val < c.val ∧ c.val < d.val
          · simp only [F]
            have hnu : ¬(delTwoLift u v x = u ∨ v = u ∨ c = u ∨ d = u) := by
              intro hc; rcases hc with h | h | h | h
              · exact delTwoLift_ne_u huv x h
              · have := congrArg Fin.val h; omega
              · have := congrArg Fin.val h; omega
              · have := congrArg Fin.val h; omega
            simp [hnu]
          · exact hF_zero_order _ _ _ _ hord
        rw [hbv, Nat.add_zero]
        -- b = u:
        have hbu : finSumNat (n + 2) (fun c => finSumNat (n + 2) (fun d => F (delTwoLift u v x) u c d)) =
            finSumNat n (fun y =>
              (if (delTwoLift u v x).val < u.val ∧ v.val < (delTwoLift u v y).val then G x y else 0) +
              (if (delTwoLift u v x).val < u.val ∧ u.val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < v.val then G x y else 0)) := by
          rw [finSumNat_skip_two huv]
          have hcu : finSumNat (n + 2) (fun d => F (delTwoLift u v x) u u d) = 0 := by
            apply finSumNat_eq_zero; intro d; exact hF_zero_order _ _ _ _ (by omega)
          rw [hcu, Nat.add_zero]
          have hcv : finSumNat (n + 2) (fun d => F (delTwoLift u v x) u v d) =
              finSumNat n (fun y => if (delTwoLift u v x).val < u.val ∧ v.val < (delTwoLift u v y).val then G x y else 0) := by
            rw [finSumNat_skip_two huv]
            have hdu : F (delTwoLift u v x) u v u = 0 := hF_zero_order _ _ _ _ (by omega)
            have hdv : F (delTwoLift u v x) u v v = 0 := hF_zero_order _ _ _ _ (by omega)
            simp only [hdu, hdv, Nat.add_zero]
            apply finSumNat_congr; intro y
            by_cases hord : (delTwoLift u v x).val < u.val ∧ v.val < (delTwoLift u v y).val
            · simp only [hord, ↓reduceIte, F, true_or, or_true, and_self, G]
              rw [hst S' _ _ _ _ hord.1 huv hord.2, hst S _ _ _ _ hord.1 huv hord.2,
                  hperm_bc S', hperm_bc S]
            · simp only [hord, ↓reduceIte]
              exact hF_zero_order _ _ _ _ (fun h => hord ⟨h.1, h.2.2⟩)
          have hcy : finSumNat n (fun y => finSumNat (n + 2) (fun d => F (delTwoLift u v x) u (delTwoLift u v y) d)) =
              finSumNat n (fun y => if (delTwoLift u v x).val < u.val ∧ u.val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < v.val then G x y else 0) := by
            apply finSumNat_congr; intro y
            rw [finSumNat_skip_two huv]
            have hdu : F (delTwoLift u v x) u (delTwoLift u v y) u = 0 := hF_zero_order _ _ _ _ (by omega)
            have hdz : finSumNat n (fun z => F (delTwoLift u v x) u (delTwoLift u v y) (delTwoLift u v z)) = 0 := by
              apply finSumNat_eq_zero; intro z
              simp only [F]
              have hnv : ¬(delTwoLift u v x = v ∨ u = v ∨ delTwoLift u v y = v ∨ delTwoLift u v z = v) := by
                intro hc; rcases hc with h | h | h | h
                · exact delTwoLift_ne_v huv x h
                · have := congrArg Fin.val h; omega
                · exact delTwoLift_ne_v huv y h
                · exact delTwoLift_ne_v huv z h
              simp [hnv]
            simp only [hdz, hdu, Nat.zero_add, Nat.add_zero]
            by_cases hord : (delTwoLift u v x).val < u.val ∧ u.val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < v.val
            · simp only [hord, ↓reduceIte, F, true_or, or_true, and_self, G]
              rw [hst S' _ _ _ _ hord.1 hord.2.1 hord.2.2, hst S _ _ _ _ hord.1 hord.2.1 hord.2.2,
                  hperm_bd S', hperm_bd S]
            · simp only [hord, ↓reduceIte]
              exact hF_zero_order _ _ _ _ hord
          rw [hcv, hcy, Nat.add_comm, ← finSumNat_add]
        -- b = delTwoLift y:
        have hby : finSumNat n (fun y => finSumNat (n + 2) (fun c => finSumNat (n + 2) (fun d => F (delTwoLift u v x) (delTwoLift u v y) c d))) =
            finSumNat n (fun y => if (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < u.val then G x y else 0) := by
          apply finSumNat_congr; intro y
          rw [finSumNat_skip_two huv]
          have hcv : finSumNat (n + 2) (fun d => F (delTwoLift u v x) (delTwoLift u v y) v d) = 0 := by
            apply finSumNat_eq_zero; intro d
            by_cases hord : (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < v.val ∧ v.val < d.val
            · simp only [F]
              have hnu : ¬(delTwoLift u v x = u ∨ delTwoLift u v y = u ∨ v = u ∨ d = u) := by
                intro hc; rcases hc with h | h | h | h
                · exact delTwoLift_ne_u huv x h
                · exact delTwoLift_ne_u huv y h
                · have := congrArg Fin.val h; omega
                · have := congrArg Fin.val h; omega
              simp [hnu]
            · exact hF_zero_order _ _ _ _ hord
          have hcz : finSumNat n (fun z => finSumNat (n + 2) (fun d => F (delTwoLift u v x) (delTwoLift u v y) (delTwoLift u v z) d)) = 0 := by
            apply finSumNat_eq_zero; intro z; apply finSumNat_eq_zero; intro d
            simp only [F]
            have hnot : ¬((delTwoLift u v x = u ∨ delTwoLift u v y = u ∨ delTwoLift u v z = u ∨ d = u) ∧
                          (delTwoLift u v x = v ∨ delTwoLift u v y = v ∨ delTwoLift u v z = v ∨ d = v)) := by
              intro ⟨h1, h2⟩
              have hdu : d = u := by
                rcases h1 with h | h | h | h
                · exact absurd h (delTwoLift_ne_u huv x)
                · exact absurd h (delTwoLift_ne_u huv y)
                · exact absurd h (delTwoLift_ne_u huv z)
                · exact h
              have hdv : d = v := by
                rcases h2 with h | h | h | h
                · exact absurd h (delTwoLift_ne_v huv x)
                · exact absurd h (delTwoLift_ne_v huv y)
                · exact absurd h (delTwoLift_ne_v huv z)
                · exact h
              have : u = v := hdu.symm.trans hdv
              have := congrArg Fin.val this; omega
            simp [hnot]
          simp only [hcz, hcv, Nat.zero_add, Nat.add_zero]
          -- c = u:
          rw [finSumNat_skip_two huv]
          have hdu : F (delTwoLift u v x) (delTwoLift u v y) u u = 0 := hF_zero_order _ _ _ _ (by omega)
          have hdz : finSumNat n (fun z => F (delTwoLift u v x) (delTwoLift u v y) u (delTwoLift u v z)) = 0 := by
            apply finSumNat_eq_zero; intro z
            simp only [F]
            have hnv : ¬(delTwoLift u v x = v ∨ delTwoLift u v y = v ∨ u = v ∨ delTwoLift u v z = v) := by
              intro hc; rcases hc with h | h | h | h
              · exact delTwoLift_ne_v huv x h
              · exact delTwoLift_ne_v huv y h
              · have := congrArg Fin.val h; omega
              · exact delTwoLift_ne_v huv z h
            simp [hnv]
          simp only [hdz, hdu, Nat.zero_add, Nat.add_zero]
          by_cases hord : (delTwoLift u v x).val < (delTwoLift u v y).val ∧ (delTwoLift u v y).val < u.val
          · simp only [hord, ↓reduceIte, F, true_or, or_true, and_self, G]
            rw [hst S' _ _ _ _ hord.1 hord.2 huv, hst S _ _ _ _ hord.1 hord.2 huv,
                hperm_cd S', hperm_cd S]
          · simp only [hord, ↓reduceIte]
            exact hF_zero_order _ _ _ _ (fun h => hord ⟨h.1, h.2.1⟩)
        rw [hbu, hby, Nat.add_comm, ← finSumNat_add]
      rw [hax, hau, ← finSumNat_add]
      apply finSumNat_congr; intro x
      rw [← finSumNat_add]
      apply finSumNat_congr; intro y
      change _ = if x.val < y.val then G x y else 0
      have hlt := delTwoLift_lt_iff huv x y
      have hxu : (delTwoLift u v x).val ≠ u.val := fun h => delTwoLift_ne_u huv x (Fin.ext h)
      have hxv : (delTwoLift u v x).val ≠ v.val := fun h => delTwoLift_ne_v huv x (Fin.ext h)
      have hyu : (delTwoLift u v y).val ≠ u.val := fun h => delTwoLift_ne_u huv y (Fin.ext h)
      have hyv : (delTwoLift u v y).val ≠ v.val := fun h => delTwoLift_ne_v huv y (Fin.ext h)
      by_cases hxy : x.val < y.val
      · have hxy' : (delTwoLift u v x).val < (delTwoLift u v y).val := hlt.mpr hxy
        simp only [hxy, ↓reduceIte]
        repeat (split <;> try omega)
      · have hxy' : ¬ (delTwoLift u v x).val < (delTwoLift u v y).val := fun h => hxy (hlt.mp h)
        simp only [hxy, ↓reduceIte]
        repeat (split <;> try omega)
    rw [hF_exact]
  rw [hsum_mod2]
  -- Apply `fourVertex_mod2_identity` pointwise for every `x < y`!
  have hpointwise :
      (finSumNat n (fun x => finSumNat n (fun y =>
        if x.val < y.val then
          isStrong4U S' u v (delTwoLift u v x) (delTwoLift u v y) +
          isStrong4U S u v (delTwoLift u v x) (delTwoLift u v y)
        else 0))) % 2 =
      (finSumNat n (fun x => finSumNat n (fun y =>
        if x.val < y.val then
          isC3U S u (delTwoLift u v x) (delTwoLift u v y) +
          isC3U S v (delTwoLift u v x) (delTwoLift u v y) +
          (if S u (delTwoLift u v x) ≠ S v (delTwoLift u v x) ∧
              S u (delTwoLift u v y) ≠ S v (delTwoLift u v y) then 1 else 0)
        else 0))) % 2 := by
    apply finSumNat_mod2_congr; intro x
    apply finSumNat_mod2_congr; intro y
    by_cases hxy : x.val < y.val
    · simp only [hxy, ↓reduceIte]
      have hne_uv : u ≠ v := fun h => by have := congrArg Fin.val h; omega
      have hne_ux : u ≠ delTwoLift u v x := (delTwoLift_ne_u huv x).symm
      have hne_uy : u ≠ delTwoLift u v y := (delTwoLift_ne_u huv y).symm
      have hne_vx : v ≠ delTwoLift u v x := (delTwoLift_ne_v huv x).symm
      have hne_vy : v ≠ delTwoLift u v y := (delTwoLift_ne_v huv y).symm
      have hne_xy : delTwoLift u v x ≠ delTwoLift u v y := by
        intro heq
        have h1 := (delTwoLift_lt_iff huv x y).mpr hxy
        have h2 := congrArg Fin.val heq
        omega
      exact fourVertex_mod2_identity hS hne_uv hne_ux hne_uy hne_vx hne_vy hne_xy
    · simp [hxy]
  rw [hpointwise]
  -- Split the RHS sum into `c3Touch u + c3Touch v + pairs_of_CD`
  let P : Fin n → Bool := fun x => decide (S u (delTwoLift u v x) ≠ S v (delTwoLift u v x))
  have hP_count : finSumNat n (fun x => if P x = true then 1 else 0) = cdCount S u v := by
    apply finSumNat_congr; intro x; simp [P]
  have hpairs := pairs_of_pred P
  rw [hP_count] at hpairs
  have hpairs_div : finSumNat n (fun x => finSumNat n (fun y =>
      if x.val < y.val ∧ P x = true ∧ P y = true then 1 else 0)) =
      cdCount S u v * (cdCount S u v - 1) / 2 := by omega
  have hrhs_split :
      finSumNat n (fun x => finSumNat n (fun y =>
        if x.val < y.val then
          isC3U S u (delTwoLift u v x) (delTwoLift u v y) +
          isC3U S v (delTwoLift u v x) (delTwoLift u v y) +
          (if S u (delTwoLift u v x) ≠ S v (delTwoLift u v x) ∧
              S u (delTwoLift u v y) ≠ S v (delTwoLift u v y) then 1 else 0)
        else 0)) =
      c3Touch S u v u + c3Touch S u v v + cdCount S u v * (cdCount S u v - 1) / 2 := by
    rw [← hpairs_div, c3Touch, c3Touch, ← finSumNat_add, ← finSumNat_add]
    apply finSumNat_congr; intro x
    rw [← finSumNat_add, ← finSumNat_add]
    apply finSumNat_congr; intro y
    by_cases hxy : x.val < y.val
    · simp only [hxy, true_and, ↓reduceIte, P, decide_eq_true_eq]
    · simp [hxy]
  rw [hrhs_split]

/-! ### Theorem 2: Universal Mod-16 Pfaffian Law & Mod-32 Determinant Congruence -/

theorem c4Count_trans (n : Nat) : c4Count n (transMat n) = 0 := by
  simp only [c4Count]
  apply finSumNat_eq_zero; intro a
  apply finSumNat_eq_zero; intro b
  apply finSumNat_eq_zero; intro c
  apply finSumNat_eq_zero; intro d
  unfold isStrong4
  by_cases h1 : a.val < b.val
  · by_cases h2 : b.val < c.val
    · by_cases h3 : c.val < d.val
      · have e1 : transMat n a b = 1 := by simp [transMat, h1]
        have e2 : transMat n a c = 1 := by simp [transMat]; omega
        have e3 : transMat n a d = 1 := by simp [transMat]; omega
        simp [h1, h2, h3, e1, e2, e3]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

theorem two_signPow_mod16 (r : Nat) :
    (2 * signPow r - (2 - 4 * (r : Int) + 8 * ((r * (r - 1) / 2 : Nat) : Int))) % 16 = 0 := by
  have hmod : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  have hpair : 2 * (r * (r - 1) / 2) = r * (r - 1) := by
    have hev : (r * (r - 1)) % 2 = 0 := by
      cases r with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_comm]
        exact mul_succ_even m
    omega
  -- Write `r = 4 * q + rem`
  have hdiv : r = 4 * (r / 4) + r % 4 := (Nat.div_add_mod r 4).symm
  generalize hq : r / 4 = q at hdiv
  rcases hmod with hr | hr | hr | hr <;> rw [hr] at hdiv
  · have hsp : signPow r = 1 := by simp [signPow]; omega
    have hbin : (r * (r - 1) / 2) % 2 = 0 := by
      have : r * (r - 1) = 4 * q * (4 * q - 1) := by rw [hdiv, Nat.add_zero]
      have h4 : (4 * q * (4 * q - 1)) % 4 = 0 := by
        rw [Nat.mul_assoc]; exact Nat.mul_mod_right 4 _
      omega
    rw [hsp]; omega
  · have hsp : signPow r = -1 := by simp [signPow]; omega
    have hbin : (r * (r - 1) / 2) % 2 = 0 := by
      have : r * (r - 1) = (4 * q + 1) * (4 * q) := by rw [hdiv]; simp
      have h4 : ((4 * q + 1) * (4 * q)) % 4 = 0 := by
        rw [Nat.mul_comm, Nat.mul_assoc]; exact Nat.mul_mod_right 4 _
      omega
    rw [hsp]; omega
  · have hsp : signPow r = 1 := by simp [signPow]; omega
    have hbin : (r * (r - 1) / 2) % 2 = 1 := by
      have : r * (r - 1) = (4 * q + 2) * (4 * q + 1) := by rw [hdiv]; simp
      have hexp : (4 * q + 2) * (4 * q + 1) = 4 * (4 * q * q + 3 * q) + 2 := by
        have e1 : (4 * q + 2) * (4 * q + 1) = 4 * q * (4 * q) + 4 * q * 1 + 2 * (4 * q) + 2 * 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have e2 : 4 * q * (4 * q) = 4 * (4 * q * q) := by
          calc 4 * q * (4 * q) = 4 * (q * (4 * q)) := Nat.mul_assoc 4 q (4 * q)
            _ = 4 * (4 * (q * q)) := by rw [Nat.mul_left_comm q 4 q]
            _ = 4 * (4 * q * q) := by rw [Nat.mul_assoc 4 q q]
        omega
      omega
    rw [hsp]; omega
  · have hsp : signPow r = -1 := by simp [signPow]; omega
    have hbin : (r * (r - 1) / 2) % 2 = 1 := by
      have : r * (r - 1) = (4 * q + 3) * (4 * q + 2) := by rw [hdiv]; simp
      have hexp : (4 * q + 3) * (4 * q + 2) = 4 * (4 * q * q + 5 * q + 1) + 2 := by
        have e1 : (4 * q + 3) * (4 * q + 2) = 4 * q * (4 * q) + 4 * q * 2 + 3 * (4 * q) + 3 * 2 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have e2 : 4 * q * (4 * q) = 4 * (4 * q * q) := by
          calc 4 * q * (4 * q) = 4 * (q * (4 * q)) := Nat.mul_assoc 4 q (4 * q)
            _ = 4 * (4 * (q * q)) := by rw [Nat.mul_left_comm q 4 q]
            _ = 4 * (4 * q * q) := by rw [Nat.mul_assoc 4 q q]
        omega
      omega
    rw [hsp]; omega

/-- Theorem 2a (Universal Mod-16 Tournament Pfaffian Congruence):
    For every `k` and every `2*k`-vertex tournament `S`,
    `P*(S) ≡ 1 - 4 * c3(S) + 8 * c4(S) (mod 16)`. -/
theorem pStar_mod16 : ∀ (k : Nat) (S : Mat (2 * k)), IsTournament (2 * k) S →
    (pStar k S - (1 - 4 * (c3Count (2 * k) S : Int) + 8 * (c4Count (2 * k) S : Int))) % 16 = 0 := by
  intro k
  induction k with
  | zero =>
    intro S _
    simp [pStar, signPow, invCount, pf, c3Count, c4Count, finSumNat]
  | succ k _ihk =>
    -- Strong induction on `invCount (2 * (k + 1)) S`
    suffices h : ∀ (m : Nat) (S : Mat (2 * (k + 1))),
        IsTournament (2 * (k + 1)) S → invCount (2 * (k + 1)) S = m →
        (pStar (k + 1) S - (1 - 4 * (c3Count (2 * (k + 1)) S : Int) + 8 * (c4Count (2 * (k + 1)) S : Int))) % 16 = 0 by
      intro S hS
      exact h (invCount (2 * (k + 1)) S) S hS rfl
    intro m
    induction m with
    | zero =>
      intro S hS hinv
      have htr : S = transMat (2 * (k + 1)) := invCount_zero_imp_trans hS hinv
      subst htr
      simp only [pStar, hinv, signPow, Nat.zero_mod, ↓reduceIte, Int.one_mul,
                 pf_trans, c3Count_trans, c4Count_trans]
      decide
    | succ m ihm =>
      intro S hS hinv
      have hpos : 0 < invCount (2 * (k + 1)) S := by omega
      obtain ⟨u, v, huv, hneg⟩ := exists_inv_of_pos hpos
      let S0 := flipMat S u v
      have hS0 : IsTournament (2 * (k + 1)) S0 := by
        rcases hS with ⟨hd, hs, hp⟩
        refine ⟨fun i => ?_, fun i j => ?_, fun i j hne => ?_⟩
        · simp only [S0, flipMat]; split
          · rw [hd]; simp
          · exact hd i
        · simp only [S0, flipMat]
          by_cases h1 : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
          · have h2 : (j = u ∧ i = v) ∨ (j = v ∧ i = u) := by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
            simp [h1, h2, hs i j]
          · have h2 : ¬((j = u ∧ i = v) ∨ (j = v ∧ i = u)) := by intro hc; apply h1; rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
            simp [h1, h2, hs i j]
        · simp only [S0, flipMat]; split
          · rcases hp i j hne with h | h <;> simp [h]
          · exact hp i j hne
      have hS0_pos : S0 u v = 1 := by simp [S0, flipMat, hneg]
      have hflip_back : flipMat S0 u v = S := flipMat_involutive S u v
      have hinv0 : invCount (2 * (k + 1)) S0 = m := by
        have hfn : invCount (2 * (k + 1)) S0 + 1 = invCount (2 * (k + 1)) S := invCount_flip_neg hS huv hneg
        omega
      have ih0 := ihm S0 hS0 hinv0
      -- Exact arc-flip recurrence on S0 -> S
      have hrec := pStar_flip_add hS0 huv hS0_pos
      rw [hflip_back] at hrec
      -- Mod-8 law on `delTwo S0 u v`
      have hdel_t : IsTournament (2 * k) (delTwo S0 u v) := delTwo_isTournament hS0 huv
      have hmod8 := pf_mod8 k (delTwo S0 u v) hdel_t
      have hpstar_mod8 : (pStar k (delTwo S0 u v) - (1 + 4 * (c3Count (2 * k) (delTwo S0 u v) : Int))) % 8 = 0 := by
        unfold pStar
        have hsp_sq : signPow (invCount (2 * k) (delTwo S0 u v)) = 1 ∨ signPow (invCount (2 * k) (delTwo S0 u v)) = -1 := by
          unfold signPow; split <;> simp
        rcases hsp_sq with hsp1 | hsp1 <;> rw [hsp1] at hmod8 ⊢ <;> omega
      -- Parity of inDegRest = cdCount
      have hcd_par := cdCount_parity_eq_inDegRest hS0 huv
      let r := cdCount S0 u v
      have hsp_eq : signPow (inDegRest S0 u v u + inDegRest S0 u v v) = signPow r := by
        dsimp only [r]; simp only [signPow, hcd_par]
      rw [hsp_eq] at hrec
      -- Combine mod-8 law with `2 * signPow r` mod 16
      have hprod_mod16 :
          (2 * signPow r * pStar k (delTwo S0 u v) -
            (2 * signPow r - 8 * (c3Count (2 * k) (delTwo S0 u v) : Int))) % 16 = 0 := by
        have hsp_val : signPow r = 1 ∨ signPow r = -1 := by unfold signPow; split <;> simp
        rcases hsp_val with h1 | h1 <;> rw [h1] <;> omega
      -- Exact c3 sum and mod-2 c4 sum on S0 -> S
      have hc3_sum := c3Count_flip_add_exact hS0 huv
      rw [hflip_back] at hc3_sum
      have hc4_par := c4Count_flip_parity hS0 huv
      rw [hflip_back] at hc4_par
      have h2sp := two_signPow_mod16 r
      -- Put everything together mod 16!
      change (pStar (k + 1) S - (1 - 4 * (c3Count (2 * (k + 1)) S : Int) + 8 * (c4Count (2 * (k + 1)) S : Int))) % 16 = 0
      have hc3_sum' : c3Count (2 * (k + 1)) S + c3Count (2 * (k + 1)) S0 =
          2 * c3Count (2 * k) (delTwo S0 u v) + 2 * (c3Touch S0 u v u + c3Touch S0 u v v) + r := hc3_sum
      have hc4_par' : (c4Count (2 * (k + 1)) S + c4Count (2 * (k + 1)) S0) % 2 =
          (c3Touch S0 u v u + c3Touch S0 u v v + r * (r - 1) / 2) % 2 := hc4_par
      omega

/-- Theorem 2b (Universal Mod-32 Tournament Determinant Congruence):
    Since `det(S) = P*(S)^2`, `P*(S)^2 ≡ 1 - 8 * c3(S) + 16 * (c3(S) + c4(S)) (mod 32)`. -/
theorem pStar_sq_mod32 (k : Nat) (S : Mat (2 * k)) (hS : IsTournament (2 * k) S) :
    (pStar k S * pStar k S -
      (1 - 8 * (c3Count (2 * k) S : Int) + 16 * ((c3Count (2 * k) S : Int) + (c4Count (2 * k) S : Int)))) % 32 = 0 := by
  have h16 := pStar_mod16 k S hS
  let P := pStar k S
  let c3 : Int := (c3Count (2 * k) S : Int)
  let c4 : Int := (c4Count (2 * k) S : Int)
  have hq : ∃ q : Int, P = 1 - 4 * c3 + 8 * c4 + 16 * q :=
    ⟨(P - (1 - 4 * c3 + 8 * c4)) / 16, by omega⟩
  rcases hq with ⟨q, hP⟩
  change (P * P - (1 - 8 * c3 + 16 * (c3 + c4))) % 32 = 0
  rw [hP]
  -- Expand `(1 - 4*c3 + 8*c4 + 16*q)^2` mod 32:
  -- `= 1 - 8*c3 + 16*c4 + 16*c3^2 + 32*(...)` and `16*c3^2 ≡ 16*c3 (mod 32)` since `c3^2 ≡ c3 (mod 2)`!
  have hc3_sq : (16 * (c3 * c3) - 16 * c3) % 32 = 0 := by
    have hpar : c3 % 2 = 0 ∨ c3 % 2 = 1 := by omega
    rcases hpar with h0 | h1
    · have : c3 = 2 * (c3 / 2) := by omega
      rw [this]
      have hmul : ∀ t : Int, 16 * (2 * t * (2 * t)) = 32 * (2 * t * t) := fun t => by
        calc 16 * (2 * t * (2 * t))
            = 16 * (2 * (t * (2 * t))) := by rw [Int.mul_assoc 2 t (2 * t)]
          _ = 16 * (2 * (2 * (t * t))) := by rw [Int.mul_left_comm t 2 t]
          _ = 16 * ((2 * 2) * (t * t)) := by rw [← Int.mul_assoc 2 2 (t * t)]
          _ = 16 * (4 * (t * t)) := rfl
          _ = (16 * 4) * (t * t) := (Int.mul_assoc 16 4 (t * t)).symm
          _ = (32 * 2) * (t * t) := rfl
          _ = 32 * (2 * (t * t)) := Int.mul_assoc 32 2 (t * t)
          _ = 32 * (2 * t * t) := by rw [Int.mul_assoc 2 t t]
      have := hmul (c3 / 2)
      omega
    · have : c3 = 2 * (c3 / 2) + 1 := by omega
      rw [this]
      have hsq : ∀ t : Int, (2 * t + 1) * (2 * t + 1) = 4 * (t * t) + 4 * t + 1 := fun t => by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have e : 2 * t * (2 * t) = 4 * (t * t) := by
          calc 2 * t * (2 * t) = 2 * (t * (2 * t)) := Int.mul_assoc 2 t (2 * t)
            _ = 2 * (2 * (t * t)) := by rw [Int.mul_left_comm t 2 t]
            _ = 4 * (t * t) := (Int.mul_assoc 2 2 (t * t)).symm
        omega
      rw [hsq (c3 / 2)]; omega
  let A : Int := 1 - 4 * c3 + 8 * c4
  have h1 : (A + 16 * q) * (A + 16 * q) = A * A + 32 * (A * q + 8 * q * q) := by
    have e1 : (16 * q) * (16 * q) = 32 * (8 * q * q) := by
      calc (16 * q) * (16 * q) = 16 * (q * (16 * q)) := Int.mul_assoc 16 q (16 * q)
        _ = 16 * (16 * (q * q)) := by rw [Int.mul_left_comm q 16 q]
        _ = (16 * 16) * (q * q) := (Int.mul_assoc 16 16 (q * q)).symm
        _ = (32 * 8) * (q * q) := rfl
        _ = 32 * (8 * (q * q)) := Int.mul_assoc 32 8 (q * q)
        _ = 32 * (8 * q * q) := by rw [← Int.mul_assoc 8 q q]
    have e2 : A * (16 * q) = 16 * (A * q) := Int.mul_left_comm A 16 q
    have e2' : (16 * q) * A = 16 * (A * q) := by rw [Int.mul_comm (16 * q) A, e2]
    have e3 : 32 * (A * q + 8 * q * q) = 32 * (A * q) + 32 * (8 * q * q) := Int.mul_add _ _ _
    calc (A + 16 * q) * (A + 16 * q)
        = A * (A + 16 * q) + (16 * q) * (A + 16 * q) := Int.add_mul _ _ _
      _ = (A * A + A * (16 * q)) + ((16 * q) * A + (16 * q) * (16 * q)) := by
          rw [Int.mul_add A A (16 * q), Int.mul_add (16 * q) A (16 * q)]
      _ = (A * A + 16 * (A * q)) + (16 * (A * q) + 32 * (8 * q * q)) := by
          rw [e2, e2', e1]
      _ = A * A + (32 * (A * q) + 32 * (8 * q * q)) := by omega
      _ = A * A + 32 * (A * q + 8 * q * q) := by rw [← e3]
  have h2 : A * A = 1 - 8 * c3 + 16 * c4 + 16 * (c3 * c3) + 32 * (2 * c4 * c4 - 2 * c3 * c4) := by
    simp only [A]
    let x : Int := 1 - 4 * c3
    have e1 : (x + 8 * c4) * (x + 8 * c4) = x * x + 16 * (x * c4) + 64 * (c4 * c4) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have ea : 8 * c4 * (8 * c4) = 64 * (c4 * c4) := by
        calc 8 * c4 * (8 * c4) = 8 * (c4 * (8 * c4)) := Int.mul_assoc 8 c4 (8 * c4)
          _ = 8 * (8 * (c4 * c4)) := by rw [Int.mul_left_comm c4 8 c4]
          _ = 64 * (c4 * c4) := (Int.mul_assoc 8 8 (c4 * c4)).symm
      have eb1 : x * (8 * c4) = 8 * (x * c4) := Int.mul_left_comm x 8 c4
      have eb2 : 8 * c4 * x = 8 * (x * c4) := by rw [Int.mul_comm (8 * c4) x, eb1]
      omega
    have e2 : x * x = 1 - 8 * c3 + 16 * (c3 * c3) := by
      simp only [x]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have ea : 4 * c3 * (4 * c3) = 16 * (c3 * c3) := by
        calc 4 * c3 * (4 * c3) = 4 * (c3 * (4 * c3)) := Int.mul_assoc 4 c3 (4 * c3)
          _ = 4 * (4 * (c3 * c3)) := by rw [Int.mul_left_comm c3 4 c3]
          _ = 16 * (c3 * c3) := (Int.mul_assoc 4 4 (c3 * c3)).symm
      omega
    have e3 : 16 * (x * c4) = 16 * c4 - 64 * (c3 * c4) := by
      simp only [x]
      rw [Int.sub_mul, Int.mul_sub]
      have ea : 16 * (4 * c3 * c4) = 64 * (c3 * c4) := by
        calc 16 * (4 * c3 * c4) = 16 * (4 * (c3 * c4)) := by rw [Int.mul_assoc 4 c3 c4]
          _ = (16 * 4) * (c3 * c4) := (Int.mul_assoc 16 4 (c3 * c4)).symm
          _ = 64 * (c3 * c4) := rfl
      omega
    have e4 : 32 * (2 * c4 * c4 - 2 * c3 * c4) = 64 * (c4 * c4) - 64 * (c3 * c4) := by
      rw [Int.mul_sub, Int.mul_assoc 2 c4 c4, Int.mul_assoc 2 c3 c4,
          ← Int.mul_assoc 32 2 (c4 * c4), ← Int.mul_assoc 32 2 (c3 * c4)]
      rfl
    rw [e1, e2, e3, e4]; omega
  rw [h1, h2]
  omega

/-- Exact 3-cycle count for near-regular `2*k`-tournaments: `c3(S) = 2 * C(k+1, 3)`. -/
theorem near_regular_c3_exact (k : Nat) (S : Mat (2 * k))
    (hS : IsTournament (2 * k) S) (hnr : IsNearRegular k S) :
    c3Count (2 * k) S = 2 * ((k + 1) * k * (k - 1) / 6) := by
  cases k with
  | zero =>
    simp [c3Count, finSumNat]
  | succ m =>
    have hkbs := kendall_babington_smith S hS
    have hsum := sum_outDeg_twice S hS
    have hquad : ∀ v : Fin (2 * (m + 1)),
        outDeg (2 * (m + 1)) S v * (outDeg (2 * (m + 1)) S v - 1) + 2 * m * m =
        m * (m - 1) + 2 * m * outDeg (2 * (m + 1)) S v := by
      intro v
      rcases hnr v with hd | hd
      · simp only [Nat.add_sub_cancel] at hd; rw [hd]
      · rw [hd]; simp only [Nat.add_sub_cancel]
        cases m with
        | zero => simp
        | succ r =>
          simp only [Nat.add_sub_cancel]
          have e1 : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by
            have h1 := Nat.add_mul r 2 (r + 1)
            rw [Nat.mul_comm r (r + 1)] at h1; exact h1
          have e2 : 2 * (r + 1) * (r + 1 + 1) = 2 * (r + 1) * (r + 1) + 2 * (r + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          omega
    have hsum_quad :
        finSumNat (2 * (m + 1)) (fun v => outDeg (2 * (m + 1)) S v * (outDeg (2 * (m + 1)) S v - 1)) +
        2 * (m + 1) * (2 * m * m) =
        2 * (m + 1) * (m * (m - 1)) + 2 * m * finSumNat (2 * (m + 1)) (fun v => outDeg (2 * (m + 1)) S v) := by
      have h1 := finSumNat_congr hquad
      rw [finSumNat_add, finSumNat_const, finSumNat_add, finSumNat_const, finSumNat_mul_left] at h1
      exact h1
    have hsum_d : 2 * m * finSumNat (2 * (m + 1)) (fun v => outDeg (2 * (m + 1)) S v) =
        m * (2 * (m + 1) * (2 * (m + 1) - 1)) := by
      calc 2 * m * finSumNat (2 * (m + 1)) (fun v => outDeg (2 * (m + 1)) S v)
          = m * (2 * finSumNat (2 * (m + 1)) (fun v => outDeg (2 * (m + 1)) S v)) := by
            rw [Nat.mul_comm 2 m, Nat.mul_assoc]
        _ = m * (2 * (m + 1) * (2 * (m + 1) - 1)) := by rw [hsum]
    rw [hsum_d] at hsum_quad
    have hdd : finSumNat (2 * (m + 1)) (fun v => outDeg (2 * (m + 1)) S v * (outDeg (2 * (m + 1)) S v - 1)) =
        2 * (m + 1) * m * m := by
      have haux : 2 * (m + 1) * (m * (m - 1)) + m * (2 * (m + 1) * (2 * (m + 1) - 1)) =
          2 * (m + 1) * m * m + 2 * (m + 1) * (2 * m * m) := by
        cases m with
        | zero => simp
        | succ r =>
          simp only [Nat.add_sub_cancel]
          have hsub : 2 * (r + 1 + 1) - 1 = 2 * r + 3 := by omega
          rw [hsub]
          generalize 2 * (r + 1 + 1) = A
          have e1 : A * ((r + 1) * r) + (r + 1) * (A * (2 * r + 3)) =
              A * ((r + 1) * r + (r + 1) * (2 * r + 3)) := by
            rw [Nat.mul_left_comm (r + 1) A (2 * r + 3), ← Nat.mul_add]
          have e2 : (r + 1) * r + (r + 1) * (2 * r + 3) = 3 * ((r + 1) * (r + 1)) := by
            rw [← Nat.mul_add]
            have : r + (2 * r + 3) = 3 * (r + 1) := by omega
            rw [this, Nat.mul_left_comm]
          have e3 : A * (r + 1) * (r + 1) + A * (2 * (r + 1) * (r + 1)) =
              A * (3 * ((r + 1) * (r + 1))) := by
            have a1 : A * (r + 1) * (r + 1) = A * ((r + 1) * (r + 1)) := Nat.mul_assoc _ _ _
            have a2 : 2 * (r + 1) * (r + 1) = 2 * ((r + 1) * (r + 1)) := Nat.mul_assoc _ _ _
            rw [a1, a2, ← Nat.mul_add]
            have : (r + 1) * (r + 1) + 2 * ((r + 1) * (r + 1)) = 3 * ((r + 1) * (r + 1)) := by omega
            rw [this]
          rw [e1, e2, e3]
      omega
    rw [hdd] at hkbs
    have hc3_6 : 6 * c3Count (2 * (m + 1)) S = 2 * (m * (m + 1) * (m + 2)) := by
      have hsub1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have hsub2 : 2 * (m + 1) - 2 = 2 * m := by omega
      rw [hsub1, hsub2] at hkbs
      have hexpand : 2 * (m + 1) * (2 * m + 1) * (2 * m) =
          2 * (m * (m + 1) * (m + 2)) + 3 * (2 * (m + 1) * m * m) := by
        have l1 : 2 * (m + 1) * (2 * m + 1) * (2 * m) = 2 * m * (m + 1) * (4 * m + 2) := by
          calc 2 * (m + 1) * (2 * m + 1) * (2 * m)
              = (2 * m) * (2 * (m + 1) * (2 * m + 1)) := Nat.mul_comm _ _
            _ = (2 * m) * ((m + 1) * (2 * (2 * m + 1))) := by
                congr 1; rw [Nat.mul_assoc, Nat.mul_left_comm 2 (m + 1) (2 * m + 1)]
            _ = 2 * m * (m + 1) * (2 * (2 * m + 1)) := (Nat.mul_assoc _ _ _).symm
            _ = 2 * m * (m + 1) * (4 * m + 2) := by congr 1; omega
        have r1 : 3 * (2 * (m + 1) * m * m) = 2 * m * (m + 1) * (3 * m) := by
          calc 3 * (2 * (m + 1) * m * m)
              = (2 * (m + 1) * m) * (3 * m) := by
                rw [Nat.mul_comm 3, Nat.mul_assoc, Nat.mul_comm m 3]
            _ = (2 * m * (m + 1)) * (3 * m) := by
                congr 1; rw [Nat.mul_assoc, Nat.mul_comm (m + 1) m, ← Nat.mul_assoc]
        have hass : 2 * (m * (m + 1) * (m + 2)) = 2 * m * (m + 1) * (m + 2) := by
          rw [Nat.mul_assoc 2 m (m + 1), Nat.mul_assoc 2 (m * (m + 1)) (m + 2)]
        rw [l1, r1, hass, ← Nat.mul_add]
        congr 1; omega
      omega
    have hdiv6 := mul_three_consec_div6 m
    have hprod_eq : (m + 1 + 1) * (m + 1) * (m + 1 - 1) = m * (m + 1) * (m + 2) := by
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_comm (m + 2) (m + 1), Nat.mul_comm ((m + 1) * (m + 2)) m, Nat.mul_assoc]
    rw [hprod_eq]
    omega

/-- Corollary 2c: Near-regular mod-16 Pfaffian & mod-32 determinant laws. -/
theorem near_regular_pStar_mod16 (k : Nat) (S : Mat (2 * k))
    (hS : IsTournament (2 * k) S) (hnr : IsNearRegular k S) :
    (pStar k S - (1 + 8 * ((((k + 1) * k * (k - 1) / 6 : Nat) : Int) + (c4Count (2 * k) S : Int)))) % 16 = 0 := by
  have h16 := pStar_mod16 k S hS
  have hc3 := near_regular_c3_exact k S hS hnr
  rw [hc3] at h16
  omega

theorem near_regular_pStar_sq_mod32 (k : Nat) (S : Mat (2 * k))
    (hS : IsTournament (2 * k) S) (hnr : IsNearRegular k S) :
    (pStar k S * pStar k S -
      (1 + 16 * ((((k + 1) * k * (k - 1) / 6 : Nat) : Int) + (c4Count (2 * k) S : Int)))) % 32 = 0 := by
  have h32 := pStar_sq_mod32 k S hS
  have hc3 := near_regular_c3_exact k S hS hnr
  rw [hc3] at h32
  omega

end TournamentPfaffianMod16
