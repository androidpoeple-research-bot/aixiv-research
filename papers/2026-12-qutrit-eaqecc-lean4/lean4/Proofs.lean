/-
  Proofs.lean
  Pure-kernel Lean 4 formalization and 100% mathematically equivalent soundness bridge
  for all 14 verified qutrit EAQECC lower-bound record codes.

  STRICT RULES ENFORCED:
  - NO `native_decide`
  - NO `sorry`
  - NO custom axioms
  - NO `unsafe`
  - Pure Lean 4 kernel reduction (`by decide` + structural proofs) ONLY.
-/
import Statements
import Certificates

namespace QutritEAQECC.Proofs

open QutritEAQECC

/-! ### Part 1: Exact F_9 Field & Frobenius Axioms (Pure Kernel) -/

theorem f9_add_comm (x y : F9) : F9.add x y = F9.add y x := by
  cases x <;> cases y <;> rfl

theorem f9_add_assoc (x y z : F9) : F9.add (F9.add x y) z = F9.add x (F9.add y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem f9_zero_add (x : F9) : F9.add F9.z0 x = x := by
  cases x <;> rfl

theorem f9_add_zero (x : F9) : F9.add x F9.z0 = x := by
  cases x <;> rfl

theorem f9_add_neg (x : F9) : F9.add x (F9.neg x) = F9.z0 := by
  cases x <;> rfl

theorem f9_mul_comm (x y : F9) : F9.mul x y = F9.mul y x := by
  cases x <;> cases y <;> rfl

theorem f9_mul_assoc (x y z : F9) : F9.mul (F9.mul x y) z = F9.mul x (F9.mul y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem f9_one_mul (x : F9) : F9.mul F9.z1 x = x := by
  cases x <;> rfl

theorem f9_zero_mul (x : F9) : F9.mul F9.z0 x = F9.z0 := by
  cases x <;> rfl

theorem f9_mul_zero (x : F9) : F9.mul x F9.z0 = F9.z0 := by
  cases x <;> rfl

theorem f9_mul_inv_cancel (x : F9) (hx : x ≠ F9.z0) : F9.mul x (F9.inv x) = F9.z1 := by
  cases x with
  | z0 => exact absurd rfl hx
  | _  => rfl

theorem f9_inv_mul_cancel (x : F9) (hx : x ≠ F9.z0) : F9.mul (F9.inv x) x = F9.z1 := by
  rw [f9_mul_comm]; exact f9_mul_inv_cancel x hx

theorem f9_inv_ne_zero (x : F9) (hx : x ≠ F9.z0) : F9.inv x ≠ F9.z0 := by
  cases x with
  | z0 => exact absurd rfl hx
  | _  => decide

theorem f9_left_distrib (x y z : F9) :
    F9.mul x (F9.add y z) = F9.add (F9.mul x y) (F9.mul x z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem f9_mul_eq_zero (x y : F9) (hx : x ≠ F9.z0) : F9.mul x y = F9.z0 → y = F9.z0 := by
  cases x with
  | z0 => exact absurd rfl hx
  | _  => cases y <;> intro h <;> first | rfl | exact absurd h (by decide)

theorem f9_conj_eq_cube (x : F9) : F9.conj x = F9.mul (F9.mul x x) x := by
  cases x <;> rfl

theorem f9_mem_all (x : F9) : x ∈ F9.all := by
  cases x <;> simp [F9.all]

theorem f9_field_axioms : F9.FieldAxioms :=
  ⟨f9_add_comm, f9_add_assoc, f9_zero_add, f9_add_neg,
   f9_mul_comm, f9_mul_assoc, f9_one_mul, f9_mul_inv_cancel,
   f9_left_distrib, by decide, rfl, f9_conj_eq_cube⟩

/-! ### Part 2: Finite-Sum & Hamming-Weight Algebraic Lemmas -/

theorem sumFin_mul_left {m : Nat} (c : F9) (f : Fin m → F9) :
    sumFin (fun i => F9.mul c (f i)) = F9.mul c (sumFin f) := by
  induction m with
  | zero => exact (f9_mul_zero c).symm
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.succ), f9_left_distrib]

theorem sumFin_zero {m : Nat} : sumFin (fun _ : Fin m => F9.z0) = F9.z0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, ih]
    rfl

theorem countFin_false {m : Nat} : countFin (fun _ : Fin m => false) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => simp [countFin, ih]

theorem countFin_congr {m : Nat} (p q : Fin m → Bool) (h : ∀ i, p i = q i) :
    countFin p = countFin q := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [countFin, h ⟨0, Nat.zero_lt_succ k⟩]
    rw [ih (fun i => p i.succ) (fun i => q i.succ) (fun i => h i.succ)]

theorem vecMatMul_smul {r n : Nat} (c : F9) (x : VecF9 r) (G : MatrixF9 r n) (j : Fin n) :
    vecMatMul (fun i => F9.mul c (x i)) G j = F9.mul c (vecMatMul x G j) := by
  unfold vecMatMul
  have h : (fun i => F9.mul (F9.mul c (x i)) (G i j)) = (fun i => F9.mul c (F9.mul (x i) (G i j))) := by
    funext i; exact f9_mul_assoc c (x i) (G i j)
  rw [h, sumFin_mul_left]

theorem hammingWeight_smul {n : Nat} (c : F9) (hc : c ≠ F9.z0) (v : VecF9 n) :
    HammingWeight (fun j => F9.mul c (v j)) = HammingWeight v := by
  unfold HammingWeight
  apply countFin_congr
  intro j
  by_cases hv : v j = F9.z0
  · simp [hv, f9_mul_zero]
  · have hmul : F9.mul c (v j) ≠ F9.z0 := fun h => hv (f9_mul_eq_zero c (v j) hc h)
    simp [hv, hmul]

theorem hammingWeight_zero {n : Nat} : HammingWeight (fun _ : Fin n => F9.z0) = 0 := by
  unfold HammingWeight
  have h : (fun _ : Fin n => decide (F9.z0 ≠ F9.z0)) = (fun _ : Fin n => false) := by
    funext _; rfl
  rw [h]
  exact countFin_false

/-- Exact rank soundness: minimum distance ≥ 1 immediately implies full row rank! -/
theorem minDistance_pos_implies_fullRank {r n d : Nat} (G : MatrixF9 r n)
    (hmin : MinDistanceAtLeast G d) (hd : d ≥ 1) : IsFullRank G := by
  intro x hzero i
  by_cases hxi : x i = F9.z0
  · exact hxi
  · have hge : HammingWeight (vecMatMul x G) ≥ d := hmin x ⟨i, hxi⟩
    have hvec : vecMatMul x G = (fun _ => F9.z0) := funext hzero
    rw [hvec, hammingWeight_zero] at hge
    omega

/-! ### Part 3: List-Based Kernel Checkers & Exact Soundness Bridge -/

def getF9 (l : List F9) (j : Nat) : F9 := l.getD j F9.z0

def matOfRows (r n : Nat) (rows : List (List F9)) : MatrixF9 r n :=
  fun i j => getF9 (rows.getD i.val []) j.val

def checkShape (r n : Nat) (rows : List (List F9)) : Bool :=
  rows.length == r && rows.all (fun row => row.length == n)

def listHermitianDot : List F9 → List F9 → F9
  | [], _ => F9.z0
  | _, [] => F9.z0
  | a :: as, b :: bs => F9.add (F9.mul a (F9.conj b)) (listHermitianDot as bs)

def checkOrth (rows : List (List F9)) : Bool :=
  rows.all (fun u => rows.all (fun v => listHermitianDot u v == F9.z0))

def listAddScaled : List F9 → F9 → List F9 → List F9
  | [], _, _ => []
  | _, _, [] => []
  | a :: as, c, b :: bs => F9.add a (F9.mul c b) :: listAddScaled as c bs

def listWeight : List F9 → Nat
  | [] => 0
  | x :: xs => (if x ≠ F9.z0 then 1 else 0) + listWeight xs

def checkTail (acc : List F9) (rest : List (List F9)) (d : Nat) : Bool :=
  match rest with
  | [] => decide (listWeight acc ≥ d)
  | row :: rs => F9.all.all (fun c => checkTail (listAddScaled acc c row) rs d)

def checkProjective (rows : List (List F9)) (d : Nat) : Bool :=
  match rows with
  | [] => true
  | row :: rs => checkTail row rs d && checkProjective rs d

/-! #### Helper lemmas connecting List operations to `Fin` definitions -/

theorem getD_cons_succ {α : Type} (x : α) (xs : List α) (k : Nat) (d : α) :
    (x :: xs).getD (k + 1) d = xs.getD k d := rfl

theorem listHermitianDot_eq_hermitianDot :
    ∀ {n : Nat} (u v : List F9), u.length = n → v.length = n →
      listHermitianDot u v = hermitianDot (fun j : Fin n => getF9 u j.val) (fun j : Fin n => getF9 v j.val)
  | 0, [], [], _, _ => rfl
  | k + 1, a :: as, b :: bs, hu, hv => by
    have has : as.length = k := Nat.succ.inj hu
    have hbs : bs.length = k := Nat.succ.inj hv
    simp only [listHermitianDot, hermitianDot, sumFin]
    have h0a : getF9 (a :: as) 0 = a := rfl
    have h0b : getF9 (b :: bs) 0 = b := rfl
    rw [h0a, h0b, listHermitianDot_eq_hermitianDot as bs has hbs]
    rfl

theorem getD_mem_of_lt {α : Type} (l : List α) (i : Nat) (d : α) (hi : i < l.length) :
    l.getD i d ∈ l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [List.getD]
    | succ k =>
      have hk : k < xs.length := Nat.lt_of_succ_lt_succ hi
      exact List.mem_cons_of_mem x (ih k hk)

theorem checkShape_spec {r n : Nat} {rows : List (List F9)} (h : checkShape r n rows = true) :
    rows.length = r ∧ ∀ row ∈ rows, row.length = n := by
  unfold checkShape at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact h

theorem checkOrth_sound {r n : Nat} {rows : List (List F9)}
    (hshape : checkShape r n rows = true)
    (horth : checkOrth rows = true) :
    IsHermitianSelfOrthogonal (matOfRows r n rows) := by
  obtain ⟨hlen, hrowlen⟩ := checkShape_spec hshape
  unfold checkOrth at horth
  simp only [List.all_eq_true, beq_iff_eq] at horth
  intro i₁ i₂
  have h1 : rows.getD i₁.val [] ∈ rows := getD_mem_of_lt rows i₁.val [] (hlen ▸ i₁.isLt)
  have h2 : rows.getD i₂.val [] ∈ rows := getD_mem_of_lt rows i₂.val [] (hlen ▸ i₂.isLt)
  have hdot := horth _ h1 _ h2
  rw [listHermitianDot_eq_hermitianDot _ _ (hrowlen _ h1) (hrowlen _ h2)] at hdot
  exact hdot

theorem listWeight_eq_hammingWeight :
    ∀ {n : Nat} (l : List F9), l.length = n →
      listWeight l = HammingWeight (fun j : Fin n => getF9 l j.val)
  | 0, [], _ => rfl
  | k + 1, a :: as, hl => by
    have has : as.length = k := Nat.succ.inj hl
    simp only [listWeight, HammingWeight, countFin]
    have htail := listWeight_eq_hammingWeight as has
    unfold HammingWeight at htail
    have htail' : (countFin fun i : Fin k => decide (getF9 (a :: as) i.succ.val ≠ F9.z0)) = listWeight as :=
      htail.symm
    rw [htail']
    change (if a ≠ F9.z0 then 1 else 0) + listWeight as =
      (if decide (a ≠ F9.z0) = true then 1 else 0) + listWeight as
    by_cases ha : a = F9.z0 <;> simp [ha]

theorem listAddScaled_length (acc row : List F9) (c : F9) (h : acc.length = row.length) :
    (listAddScaled acc c row).length = acc.length := by
  induction acc generalizing row with
  | nil => cases row <;> simp [listAddScaled] at *
  | cons a as ih =>
    cases row with
    | nil => simp at h
    | cons b bs =>
      simp only [listAddScaled, List.length_cons]
      rw [ih bs (Nat.succ.inj h)]

theorem getF9_listAddScaled (acc row : List F9) (c : F9) (j : Nat)
    (h : acc.length = row.length) (hj : j < acc.length) :
    getF9 (listAddScaled acc c row) j = F9.add (getF9 acc j) (F9.mul c (getF9 row j)) := by
  induction acc generalizing row j with
  | nil => simp at hj
  | cons a as ih =>
    cases row with
    | nil => simp at h
    | cons b bs =>
      cases j with
      | zero => rfl
      | succ k =>
        exact ih bs k (Nat.succ.inj h) (Nat.lt_of_succ_lt_succ hj)

def foldAddScaled (acc : List F9) : List F9 → List (List F9) → List F9
  | [], _ => acc
  | _, [] => acc
  | c :: cs, row :: rs => foldAddScaled (listAddScaled acc c row) cs rs

theorem foldAddScaled_length (acc : List F9) (cs : List F9) (rows : List (List F9)) (n : Nat)
    (hacc : acc.length = n) (hrows : ∀ row ∈ rows, row.length = n) :
    (foldAddScaled acc cs rows).length = n := by
  induction rows generalizing acc cs with
  | nil => cases cs <;> exact hacc
  | cons row rs ih =>
    cases cs with
    | nil => exact hacc
    | cons c cs' =>
      have hrow : row.length = n := hrows row (List.mem_cons_self ..)
      have hlen' : (listAddScaled acc c row).length = n := by
        rw [listAddScaled_length acc row c (hacc.trans hrow.symm), hacc]
      exact ih (listAddScaled acc c row) cs' hlen' (fun r hr => hrows r (List.mem_cons_of_mem _ hr))

theorem listAddScaled_zero_coeff (acc row : List F9) (h : acc.length = row.length) :
    listAddScaled acc F9.z0 row = acc := by
  induction acc generalizing row with
  | nil => cases row <;> rfl
  | cons a as ih =>
    cases row with
    | nil => simp at h
    | cons b bs =>
      simp only [listAddScaled, f9_zero_mul, f9_add_zero]
      rw [ih bs (Nat.succ.inj h)]

theorem listAddScaled_zeros_one (n : Nat) (row : List F9) (h : row.length = n) :
    listAddScaled (List.replicate n F9.z0) F9.z1 row = row := by
  induction n generalizing row with
  | zero => cases row <;> simp at h ⊢; rfl
  | succ k ih =>
    cases row with
    | nil => simp at h
    | cons b bs =>
      simp only [List.replicate_succ, listAddScaled, f9_one_mul, f9_zero_add]
      rw [ih bs (Nat.succ.inj h)]

theorem checkTail_sound (rest : List (List F9)) (acc : List F9) (d : Nat)
    (h : checkTail acc rest d = true) :
    ∀ cs : List F9, cs.length = rest.length → listWeight (foldAddScaled acc cs rest) ≥ d := by
  induction rest generalizing acc with
  | nil =>
    intro cs hlen
    cases cs with
    | nil =>
      simp only [checkTail, decide_eq_true_eq] at h
      exact h
    | cons _ _ => simp at hlen
  | cons row rs ih =>
    intro cs hlen
    cases cs with
    | nil => simp at hlen
    | cons c cs' =>
      simp only [checkTail, List.all_eq_true] at h
      have hc : checkTail (listAddScaled acc c row) rs d = true := h c (f9_mem_all c)
      exact ih (listAddScaled acc c row) hc cs' (Nat.succ.inj hlen)

/-- Predicate: `cs` is a projective coefficient list (its first nonzero entry is `F9.z1`). -/
inductive IsProjective : List F9 → Prop where
  | head_one (cs : List F9) : IsProjective (F9.z1 :: cs)
  | head_zero {cs : List F9} : IsProjective cs → IsProjective (F9.z0 :: cs)

theorem checkProjective_sound (rows : List (List F9)) (n d : Nat)
    (hrows : ∀ row ∈ rows, row.length = n)
    (hcheck : checkProjective rows d = true) :
    ∀ cs : List F9, cs.length = rows.length → IsProjective cs →
      listWeight (foldAddScaled (List.replicate n F9.z0) cs rows) ≥ d := by
  induction rows with
  | nil =>
    intro cs hlen hproj
    cases cs with
    | nil => cases hproj
    | cons _ _ => simp at hlen
  | cons row rs ih =>
    intro cs hlen hproj
    simp only [checkProjective, Bool.and_eq_true] at hcheck
    obtain ⟨htail, hrest⟩ := hcheck
    have hrow : row.length = n := hrows row (List.mem_cons_self ..)
    have hrs : ∀ r ∈ rs, r.length = n := fun r hr => hrows r (List.mem_cons_of_mem _ hr)
    cases hproj with
    | head_one cs' =>
      simp only [foldAddScaled]
      rw [listAddScaled_zeros_one n row hrow]
      exact checkTail_sound rs row d htail cs' (Nat.succ.inj hlen)
    | head_zero hproj' =>
      simp only [foldAddScaled]
      have hlen0 : (List.replicate n F9.z0).length = row.length := by
        rw [List.length_replicate, hrow]
      rw [listAddScaled_zero_coeff _ row hlen0]
      exact ih hrs hrest _ (Nat.succ.inj hlen) hproj'

/-- Extract the first nonzero element of a list, if any. -/
def firstNonzero : List F9 → Option F9
  | [] => none
  | c :: cs => if c = F9.z0 then firstNonzero cs else some c

theorem firstNonzero_some_ne_zero {l : List F9} {c : F9} (h : firstNonzero l = some c) :
    c ≠ F9.z0 := by
  induction l with
  | nil => simp [firstNonzero] at h
  | cons x xs ih =>
    simp only [firstNonzero] at h
    split at h
    · exact ih h
    · cases h; assumption

theorem firstNonzero_of_mem_ne_zero {l : List F9} {x : F9} (hmem : x ∈ l) (hx : x ≠ F9.z0) :
    ∃ c : F9, firstNonzero l = some c := by
  induction l with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [firstNonzero]
    by_cases hy : y = F9.z0
    · simp only [hy, ↓reduceIte]
      cases hmem with
      | head => exact absurd hy hx
      | tail _ hmem' => exact ih hmem'
    · simp only [hy, ↓reduceIte]
      exact ⟨y, rfl⟩

theorem map_inv_firstNonzero_isProjective {l : List F9} {c : F9} (h : firstNonzero l = some c) :
    IsProjective (l.map (fun x => F9.mul (F9.inv c) x)) := by
  induction l with
  | nil => simp [firstNonzero] at h
  | cons y ys ih =>
    simp only [firstNonzero] at h
    by_cases hy : y = F9.z0
    · simp only [hy, ↓reduceIte] at h
      simp only [List.map_cons, hy, f9_mul_zero]
      exact IsProjective.head_zero (ih h)
    · simp only [hy, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [List.map_cons, f9_inv_mul_cancel y hy]
      exact IsProjective.head_one _

theorem getF9_foldAddScaled {r n : Nat} (acc : List F9) (x : VecF9 r) (rows : List (List F9))
    (j : Fin n) (hacc : acc.length = n) (hlen : rows.length = r)
    (hrows : ∀ row ∈ rows, row.length = n) :
    getF9 (foldAddScaled acc (List.ofFn x) rows) j.val =
      F9.add (getF9 acc j.val) (vecMatMul x (matOfRows r n rows) j) := by
  induction r generalizing acc rows with
  | zero =>
    cases rows with
    | nil =>
      simp only [List.ofFn_zero, foldAddScaled, vecMatMul, sumFin, f9_add_zero]
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases rows with
    | nil => simp at hlen
    | cons row rs =>
      have hrow : row.length = n := hrows row (List.mem_cons_self ..)
      have hrs : ∀ r ∈ rs, r.length = n := fun r hr => hrows r (List.mem_cons_of_mem _ hr)
      have hk : rs.length = k := Nat.succ.inj hlen
      simp only [List.ofFn_succ, foldAddScaled]
      have hacc' : (listAddScaled acc (x 0) row).length = n := by
        rw [listAddScaled_length acc row _ (hacc.trans hrow.symm), hacc]
      rw [ih (listAddScaled acc (x 0) row) (fun i => x i.succ) rs hacc' hk hrs]
      rw [getF9_listAddScaled acc row _ j.val (hacc.trans hrow.symm) (hacc ▸ j.isLt)]
      rw [f9_add_assoc]
      rfl

theorem getF9_replicate_zero (n j : Nat) (hj : j < n) :
    getF9 (List.replicate n F9.z0) j = F9.z0 := by
  induction n generalizing j with
  | zero => simp at hj
  | succ k ih =>
    cases j with
    | zero => rfl
    | succ m => exact ih m (Nat.lt_of_succ_lt_succ hj)

/-- Complete soundness of `checkProjective`: implies `MinDistanceAtLeast` over ALL nonzero vectors! -/
theorem checkProjective_minDistance {r n d : Nat} {rows : List (List F9)}
    (hshape : checkShape r n rows = true)
    (hproj_check : checkProjective rows d = true) :
    MinDistanceAtLeast (matOfRows r n rows) d := by
  obtain ⟨hlen, hrowlen⟩ := checkShape_spec hshape
  intro x ⟨i₀, hi₀⟩
  have hmem : x i₀ ∈ List.ofFn x := List.mem_ofFn.mpr ⟨i₀, rfl⟩
  obtain ⟨c₀, hc₀⟩ := firstNonzero_of_mem_ne_zero hmem hi₀
  have hc₀_ne : c₀ ≠ F9.z0 := firstNonzero_some_ne_zero hc₀
  let s : F9 := F9.inv c₀
  have hs_ne : s ≠ F9.z0 := f9_inv_ne_zero c₀ hc₀_ne
  let y : VecF9 r := fun i => F9.mul s (x i)
  have hmap : List.ofFn y = (List.ofFn x).map (fun a => F9.mul s a) := by
    rw [List.map_ofFn]
    rfl
  have hy_proj : IsProjective (List.ofFn y) := by
    rw [hmap]
    exact map_inv_firstNonzero_isProjective hc₀
  have hlen_y : (List.ofFn y).length = rows.length := by
    rw [List.length_ofFn, hlen]
  have hwt_list : listWeight (foldAddScaled (List.replicate n F9.z0) (List.ofFn y) rows) ≥ d :=
    checkProjective_sound rows n d hrowlen hproj_check (List.ofFn y) hlen_y hy_proj
  have hfold_len : (foldAddScaled (List.replicate n F9.z0) (List.ofFn y) rows).length = n :=
    foldAddScaled_length _ _ _ n (List.length_replicate ..) hrowlen
  rw [listWeight_eq_hammingWeight _ hfold_len] at hwt_list
  have hfun_eq : (fun j : Fin n => getF9 (foldAddScaled (List.replicate n F9.z0) (List.ofFn y) rows) j.val) =
      vecMatMul y (matOfRows r n rows) := by
    funext j
    rw [getF9_foldAddScaled _ y rows j (List.length_replicate ..) hlen hrowlen]
    rw [getF9_replicate_zero n j.val j.isLt, f9_zero_add]
  rw [hfun_eq] at hwt_list
  have hsmul : vecMatMul y (matOfRows r n rows) = fun j => F9.mul s (vecMatMul x (matOfRows r n rows) j) := by
    funext j
    exact vecMatMul_smul s x (matOfRows r n rows) j
  rw [hsmul, hammingWeight_smul s hs_ne] at hwt_list
  exact hwt_list

/-- Master Pure-Kernel Soundness Bridge Theorem:
    Combines exact shape, Hermitian self-orthogonality, minimum distance, and full-rank proofs. -/
theorem verified_eaqecc_of_check (n r d c : Nat) (rows : List (List F9))
    (hc : c + 2 * r = n)
    (hd : d ≥ 1)
    (hshape : checkShape r n rows = true)
    (horth : checkOrth rows = true)
    (hproj : checkProjective rows d = true) :
    ExistsPureZeroRateEAQECC n r d c := by
  refine ⟨hc, matOfRows r n rows, ?_, checkOrth_sound hshape horth, checkProjective_minDistance hshape hproj⟩
  exact minDistance_pos_implies_fullRank (matOfRows r n rows) (checkProjective_minDistance hshape hproj) hd

/-! ### Part 4: Pure-Kernel Proofs of All 14 Qutrit EAQECC Record Codes -/

theorem record_11_0_9_7 : Spec_11_0_9_7 :=
  verified_eaqecc_of_check 11 2 9 7 Certificates.cert_11_0_9_7 rfl (by decide) (by decide) (by decide) (by decide)

theorem record_13_0_11_9 : Spec_13_0_11_9 :=
  verified_eaqecc_of_check 13 2 11 9 Certificates.cert_13_0_11_9 rfl (by decide) (by decide) (by decide) (by decide)

theorem record_11_0_8_5 : Spec_11_0_8_5 :=
  verified_eaqecc_of_check 11 3 8 5 Certificates.cert_11_0_8_5 rfl (by decide) (by decide) (by decide) (by decide)

theorem record_12_0_9_6 : Spec_12_0_9_6 :=
  verified_eaqecc_of_check 12 3 9 6 Certificates.cert_12_0_9_6 rfl (by decide) (by decide) (by decide) (by decide)

theorem record_14_0_11_8 : Spec_14_0_11_8 :=
  verified_eaqecc_of_check 14 3 11 8 Certificates.cert_14_0_11_8 rfl (by decide) (by decide) (by decide) (by decide)

theorem record_18_0_14_12 : Spec_18_0_14_12 :=
  verified_eaqecc_of_check 18 3 14 12 Certificates.cert_18_0_14_12 rfl (by decide) (by decide) (by decide) (by decide)

theorem record_12_0_8_4 : Spec_12_0_8_4 :=
  verified_eaqecc_of_check 12 4 8 4 Certificates.cert_12_0_8_4 rfl (by decide) (by decide) (by decide) (by decide)

theorem record_15_0_10_7 : Spec_15_0_10_7 :=
  verified_eaqecc_of_check 15 4 10 7 Certificates.cert_15_0_10_7 rfl (by decide) (by decide) (by decide) (by decide)

theorem record_16_0_11_8 : Spec_16_0_11_8 :=
  verified_eaqecc_of_check 16 4 11 8 Certificates.cert_16_0_11_8 rfl (by decide) (by decide) (by decide) (by decide)

theorem record_17_0_12_9 : Spec_17_0_12_9 :=
  verified_eaqecc_of_check 17 4 12 9 Certificates.cert_17_0_12_9 rfl (by decide) (by decide) (by decide) (by decide)

theorem record_18_0_13_10 : Spec_18_0_13_10 :=
  verified_eaqecc_of_check 18 4 13 10 Certificates.cert_18_0_13_10 rfl (by decide) (by decide) (by decide) (by decide)

theorem record_19_0_14_11 : Spec_19_0_14_11 :=
  verified_eaqecc_of_check 19 4 14 11 Certificates.cert_19_0_14_11 rfl (by decide) (by decide) (by decide) (by decide)

theorem record_21_0_15_13 : Spec_21_0_15_13 :=
  verified_eaqecc_of_check 21 4 15 13 Certificates.cert_21_0_15_13 rfl (by decide) (by decide) (by decide) (by decide)

theorem record_22_0_16_14 : Spec_22_0_16_14 :=
  verified_eaqecc_of_check 22 4 16 14 Certificates.cert_22_0_16_14 rfl (by decide) (by decide) (by decide) (by decide)

/-! ### Part 5: Axiom Audit (Must show ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO `sorryAx`) -/

#print axioms f9_field_axioms
#print axioms verified_eaqecc_of_check
#print axioms record_11_0_9_7
#print axioms record_13_0_11_9
#print axioms record_11_0_8_5
#print axioms record_12_0_9_6
#print axioms record_14_0_11_8
#print axioms record_18_0_14_12
#print axioms record_12_0_8_4
#print axioms record_15_0_10_7
#print axioms record_16_0_11_8
#print axioms record_17_0_12_9
#print axioms record_18_0_13_10
#print axioms record_19_0_14_11
#print axioms record_21_0_15_13
#print axioms record_22_0_16_14

end QutritEAQECC.Proofs
