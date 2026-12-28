import Weight5OrthCirculants.Spec
import Weight5OrthCirculants.Parity
import Weight5OrthCirculants.Witnesses
import Weight5OrthCirculants.K5CertData

/-!
# Necessity of the Weight-5 Classification via $K_5$ Edge-Pairing Certificates

Proves unconditionally in pure Lean 4 `Init` (zero `sorry`, zero `native_decide`):
- **Theorem 2 (Odd-$n$ Necessity & Classification)**: For odd `n ≥ 1`,
  `(∃ x, Orth5 n x) ↔ (3 ∣ n ∧ 9 ≤ n) ∨ 11 ∣ n`.
- **Theorem 3 (Even-$n$ & Unified Classification)**: For all `n ≥ 1`,
  `(∃ x, Orth5 n x) ↔ (2 ∣ n ∧ 6 ≤ n) ∨ (3 ∣ n ∧ 9 ≤ n) ∨ 11 ∣ n`.
-/

namespace Weight5OrthCirculants

/-! ## 1. Combinatorial Matching Generator & Decidable Orbit/Certificate Verification -/

def genMatchings : Nat → List Nat → List Matching
  | 0, _ => []
  | _ + 1, [] => [[]]
  | fuel + 1, first :: rest =>
    rest.flatMap fun second =>
      (genMatchings fuel (rest.erase second)).map fun sub => (first, second) :: sub

def allEdges10 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

def applyPermEdge (p : Array Nat) (ei : Nat) : Nat :=
  let (a, b) := edgeVerts ei
  edgeIdx (p.getD a 0) (p.getD b 0)

def sortPairs : Matching → Matching
  | [] => []
  | x :: xs =>
    let rec ins (a : Nat × Nat) : Matching → Matching
      | [] => [a]
      | b :: bs =>
        if a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2) then a :: b :: bs
        else b :: ins a bs
    ins x (sortPairs xs)

def applyPermMatching (p : Array Nat) (m : Matching) : Matching :=
  sortPairs (m.map fun (e1, e2) =>
    let pe1 := applyPermEdge p e1
    let pe2 := applyPermEdge p e2
    if pe1 ≤ pe2 then (pe1, pe2) else (pe2, pe1))

def isPerm5 (p : Array Nat) : Bool :=
  p.size == 5 &&
  ([0, 1, 2, 3, 4].all fun i => p.getD i 0 < 5) &&
  ([0, 1, 2, 3, 4].all fun i => [0, 1, 2, 3, 4].all fun j =>
    !(p.getD i 0 == p.getD j 0) || i == j)

def validSignsPair (e1 e2 : Nat) : List Int :=
  let (a, b) := edgeVerts e1
  let (c, d) := edgeVerts e2
  if a == c || a == d || b == c || b == d then
    if a == c || b == d then [-1] else [1]
  else
    [1, -1]

def rowCoeff (e1 e2 : Nat) (sg : Int) (j : Nat) : Int :=
  let (a, b) := edgeVerts e1
  let (c, d) := edgeVerts e2
  (if j == a then (1 : Int) else 0) +
  (if j == b then (-1 : Int) else 0) +
  (if j == c then -sg else 0) +
  (if j == d then sg else 0)

def checkCertEntry (orb : Matching) (ce : CertEntry) : Bool :=
  match orb with
  | [(e0a, e0b), (e1a, e1b), (e2a, e2b), (e3a, e3b), (e4a, e4b)] =>
    (ce.k == 1 || ce.k == 2 || ce.k == 3 || ce.k == 11) &&
    ce.u < 5 && ce.w < 5 && ce.u != ce.w &&
    ([0, 1, 2, 3, 4].all fun j =>
      let lhs : Int :=
        ce.c0 * rowCoeff e0a e0b ce.s0 j +
        ce.c1 * rowCoeff e1a e1b ce.s1 j +
        ce.c2 * rowCoeff e2a e2b ce.s2 j +
        ce.c3 * rowCoeff e3a e3b ce.s3 j +
        ce.c4 * rowCoeff e4a e4b ce.s4 j
      let rhs : Int :=
        (if j == ce.u then (ce.k : Int) else 0) +
        (if j == ce.w then -(ce.k : Int) else 0)
      lhs == rhs)
  | _ => false

def findCertFor (oid : Nat) (s0 s1 s2 s3 s4 : Int) : Option CertEntry :=
  certTable.find? fun ce =>
    ce.oid == oid && ce.s0 == s0 && ce.s1 == s1 && ce.s2 == s2 && ce.s3 == s3 && ce.s4 == s4

def checkAllPerms : Bool :=
  perms5.size == 120 && perms5.toList.all isPerm5

def checkAllOrbitsDistinct : Bool :=
  orbitReps.size == 15 &&
  orbitReps.toList.all fun orb =>
    orb.length == 5 && orb.all fun (e1, e2) => e1 < 10 && e2 < 10 && e1 != e2

def checkAllOrbitWitnesses : Bool :=
  let ms := genMatchings 6 allEdges10
  ms.length == 945 && orbitWitnesses.length == 945 &&
  (ms.zip orbitWitnesses).all fun (m, (oid, pid)) =>
    oid < 15 && pid < 120 &&
    applyPermMatching (perms5.getD pid #[]) (orbitReps.getD oid []) == m

def checkOrbitCerts (oid : Nat) : Bool :=
  match orbitReps.getD oid [] with
  | [(e0a, e0b), (e1a, e1b), (e2a, e2b), (e3a, e3b), (e4a, e4b)] =>
    (validSignsPair e0a e0b).all fun s0 =>
    (validSignsPair e1a e1b).all fun s1 =>
    (validSignsPair e2a e2b).all fun s2 =>
    (validSignsPair e3a e3b).all fun s3 =>
    (validSignsPair e4a e4b).all fun s4 =>
      match findCertFor oid s0 s1 s2 s3 s4 with
      | some ce => checkCertEntry (orbitReps.getD oid []) ce
      | none => false
  | _ => false

def checkAllCerts : Bool :=
  (List.range 15).all checkOrbitCerts

theorem allPerms_valid : checkAllPerms = true := by decide
theorem allOrbitsDistinct_valid : checkAllOrbitsDistinct = true := by decide
set_option maxRecDepth 4096 in
theorem allOrbitWitnesses_valid : checkAllOrbitWitnesses = true := by decide
theorem allCerts_valid : checkAllCerts = true := by decide

/-! ## 2. Even-Fiber Matching Existence Lemma -/

theorem filter_erase_len (L : List Nat) (p : Nat → Bool) (x : Nat) (hx : x ∈ L) :
    ((L.erase x).filter p).length + (if p x then 1 else 0) = (L.filter p).length := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.erase_cons]
    by_cases hax : a == x
    · have haeq : a = x := beq_iff_eq.mp hax
      subst haeq
      rw [hax]
      simp only [↓reduceIte, List.filter_cons]
      cases p a <;> simp <;> omega
    · have hax' : (a == x) = false := by cases hc : (a == x) <;> simp_all
      have hne : a ≠ x := fun heq => hax (beq_iff_eq.mpr heq)
      have hxt : x ∈ t := by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | ht
        · exact absurd rfl hne
        · exact ht
      rw [hax']
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      have iht := ih hxt
      cases p a <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

/-- If every fiber of `f` on `L` has even cardinality and `L.length ≤ 2 * fuel`,
    then `genMatchings (fuel + 1) L` contains a matching pairing only elements with equal `f`-value. -/
theorem exists_matching_of_even_fibers (f : Nat → Nat) :
    ∀ fuel (L : List Nat), L.length ≤ 2 * fuel →
    (∀ u, (L.filter (fun e => f e == u)).length % 2 = 0) →
    ∃ M ∈ genMatchings (fuel + 1) L, ∀ p ∈ M, f p.1 = f p.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro L hlen _
    cases L with
    | nil => exact ⟨[], by simp [genMatchings], by simp⟩
    | cons _ _ => simp at hlen
  | succ fuel ih =>
    intro L hlen heven
    cases L with
    | nil => exact ⟨[], by simp [genMatchings], by simp⟩
    | cons first rest =>
      have hfirst := heven (f first)
      rw [List.filter_cons, beq_self_eq_true] at hfirst
      simp only [↓reduceIte, List.length_cons] at hfirst
      have hpos : 0 < (rest.filter (fun e => f e == f first)).length := by omega
      have hne_nil : rest.filter (fun e => f e == f first) ≠ [] := by
        intro hnil; rw [hnil] at hpos; simp at hpos
      obtain ⟨second, hsec_mem⟩ := List.exists_mem_of_ne_nil _ hne_nil
      have hsec_rest : second ∈ rest := (List.mem_filter.mp hsec_mem).1
      have hsec_eq : f second = f first := beq_iff_eq.mp (List.mem_filter.mp hsec_mem).2
      have heven' : ∀ u, ((rest.erase second).filter (fun e => f e == u)).length % 2 = 0 := by
        intro u
        have hu := heven u
        rw [List.filter_cons] at hu
        have her := filter_erase_len rest (fun e => f e == u) second hsec_rest
        by_cases huf : f first = u
        · have h1 : (f first == u) = true := beq_iff_eq.mpr huf
          have h2 : (f second == u) = true := beq_iff_eq.mpr (by rw [hsec_eq, huf])
          rw [h1] at hu; rw [h2] at her
          simp only [↓reduceIte, List.length_cons] at hu her
          omega
        · have h1 : (f first == u) = false := beq_false_of_ne huf
          have h2 : (f second == u) = false := beq_false_of_ne (by rw [hsec_eq]; exact huf)
          rw [h1] at hu; rw [h2] at her
          simp only [Bool.false_eq_true, ↓reduceIte] at hu her
          omega
      have hlen' : (rest.erase second).length ≤ 2 * fuel := by
        have hft : ∀ L : List Nat, (L.filter (fun _ => true)).length = L.length := by
          intro L; induction L with | nil => rfl | cons _ _ ihl => simp [ihl]
        have her_all := filter_erase_len rest (fun _ => true) second hsec_rest
        rw [hft, hft] at her_all
        simp only [↓reduceIte] at her_all
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨sub, hsub_mem, hsub_eq⟩ := ih (rest.erase second) hlen' heven'
      refine ⟨(first, second) :: sub, ?_, ?_⟩
      · unfold genMatchings
        rw [List.mem_flatMap]
        exact ⟨second, hsec_rest, List.mem_map.mpr ⟨sub, hsub_mem, rfl⟩⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hsec_eq.symm
        · exact hsub_eq p hp'

/-! ## 3. Undirected Edge Differences & Orth5 Fiber Parity -/

/-- Undirected cyclic difference of edge `e` under `x : Nat → Nat`. -/
def udiff (n : Nat) (x : Nat → Nat) (e : Nat) : Nat :=
  let (a, b) := edgeVerts e
  min (cdiff n (x a) (x b)) (cdiff n (x b) (x a))

theorem udiff_symm_pair (n : Nat) (x : Nat → Nat) (a b : Nat) :
    min (cdiff n (x a) (x b)) (cdiff n (x b) (x a)) =
    min (cdiff n (x b) (x a)) (cdiff n (x a) (x b)) := by
  exact Nat.min_comm _ _

theorem udiff_applyPermEdge (n : Nat) (x : Nat → Nat) (p : Array Nat)
    (hp : isPerm5 p = true) (e : Nat) (he : e < 10) :
    udiff n x (applyPermEdge p e) = udiff n (fun i => x (p.getD i 0)) e := by
  have h1 : ∀ a b, a < 5 → b < 5 → a ≠ b →
      edgeVerts (edgeIdx a b) = if a ≤ b then (a, b) else (b, a) := by
    intro a b ha hb hne
    have : (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) ∧ (b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) := by omega
    rcases this with ⟨rfl | rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl | rfl⟩ <;> simp_all [edgeVerts, edgeIdx]
  have hev : (edgeVerts e).1 < 5 ∧ (edgeVerts e).2 < 5 ∧ (edgeVerts e).1 ≠ (edgeVerts e).2 := by
    have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold isPerm5 at hp
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
             beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hp
  have hpa : p.getD (edgeVerts e).1 0 < 5 := hp.1.2 (edgeVerts e).1 (by omega)
  have hpb : p.getD (edgeVerts e).2 0 < 5 := hp.1.2 (edgeVerts e).2 (by omega)
  have hpne : p.getD (edgeVerts e).1 0 ≠ p.getD (edgeVerts e).2 0 := by
    intro heq
    have hchk := hp.2 (edgeVerts e).1 (by omega) (edgeVerts e).2 (by omega)
    rcases hchk with hfalse | hsame
    · exact absurd (beq_iff_eq.mpr heq) (by rw [hfalse]; decide)
    · exact hev.2.2 hsame
  unfold udiff applyPermEdge
  rw [h1 (p.getD (edgeVerts e).1 0) (p.getD (edgeVerts e).2 0) hpa hpb hpne]
  by_cases hle : p.getD (edgeVerts e).1 0 ≤ p.getD (edgeVerts e).2 0
  · simp only [hle, ↓reduceIte]
  · simp only [hle, ↓reduceIte]; exact Nat.min_comm _ _

theorem mem_sortPairs_iff (p : Nat × Nat) (m : Matching) :
    p ∈ sortPairs m ↔ p ∈ m := by
  have hins : ∀ a L, p ∈ sortPairs.ins a L ↔ p = a ∨ p ∈ L := by
    intro a L
    induction L with
    | nil => simp [sortPairs.ins]
    | cons b bs ih =>
      unfold sortPairs.ins
      by_cases h : (a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)) = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | hmem) <;> simp [*]
        · rintro (rfl | rfl | hmem) <;> simp [*]
  induction m with
  | nil => simp [sortPairs]
  | cons x xs ih =>
    simp only [sortPairs, hins, ih, List.mem_cons]

/-- For odd `n` and `Orth5 n x`, every fiber of `udiff n (fun i => ...)` on `allEdges10` has even size. -/
theorem orth5_even_udiff_fibers {n : Nat} {x : Fin 5 → Nat}
    (hodd : n % 2 = 1) (h : Orth5 n x) :
    let xf : Nat → Nat := fun i =>
      match i with | 0 => x 0 | 1 => x 1 | 2 => x 2 | 3 => x 3 | 4 => x 4 | _ => 0
    ∀ u, (allEdges10.filter (fun e => udiff n xf e == u)).length % 2 = 0 := by
  intro xf u
  have hnd := h.nodup
  have hbd := h.bound
  have hxi : ∀ i : Fin 5, x i < n := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact hbd (x 0) (by simp)
    | 1, _ => exact hbd (x 1) (by simp)
    | 2, _ => exact hbd (x 2) (by simp)
    | 3, _ => exact hbd (x 3) (by simp)
    | 4, _ => exact hbd (x 4) (by simp)
  have hneq : ∀ i j : Fin 5, i ≠ j → x i ≠ x j := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true] at hnd
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    match i, hi, j, hj with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ => exact absurd rfl hij
    | 0, _, 1, _ => exact hnd.1.1
    | 0, _, 2, _ => exact hnd.1.2.1
    | 0, _, 3, _ => exact hnd.1.2.2.1
    | 0, _, 4, _ => exact hnd.1.2.2.2
    | 1, _, 0, _ => exact Ne.symm hnd.1.1
    | 1, _, 2, _ => exact hnd.2.1.1
    | 1, _, 3, _ => exact hnd.2.1.2.1
    | 1, _, 4, _ => exact hnd.2.1.2.2
    | 2, _, 0, _ => exact Ne.symm hnd.1.2.1
    | 2, _, 1, _ => exact Ne.symm hnd.2.1.1
    | 2, _, 3, _ => exact hnd.2.2.1.1
    | 2, _, 4, _ => exact hnd.2.2.1.2
    | 3, _, 0, _ => exact Ne.symm hnd.1.2.2.1
    | 3, _, 1, _ => exact Ne.symm hnd.2.1.2.1
    | 3, _, 2, _ => exact Ne.symm hnd.2.2.1.1
    | 3, _, 4, _ => exact hnd.2.2.2
    | 4, _, 0, _ => exact Ne.symm hnd.1.2.2.2
    | 4, _, 1, _ => exact Ne.symm hnd.2.1.2.2
    | 4, _, 2, _ => exact Ne.symm hnd.2.2.1.2
    | 4, _, 3, _ => exact Ne.symm hnd.2.2.2
  have hpair : ∀ a b : Fin 5, a ≠ b →
      (min (cdiff n (x a) (x b)) (cdiff n (x b) (x a)) == u) =
      (if 1 ≤ u ∧ 2 * u < n then (cdiff n (x a) (x b) == u) || (cdiff n (x b) (x a) == u) else false) := by
    intro a b hab
    have ha : x a < n := hxi a
    have hb : x b < n := hxi b
    have hne : x a ≠ x b := hneq a b hab
    have hd1 : 1 ≤ cdiff n (x a) (x b) := by
      unfold cdiff
      by_cases hle : x b ≤ x a
      · have : x a + n - x b = (x a - x b) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hdn : cdiff n (x a) (x b) < n := Nat.mod_lt _ (by omega)
    have hsym : cdiff n (x b) (x a) = n - cdiff n (x a) (x b) :=
      (cdiff_neg ha hb hd1 hdn).mp rfl
    rw [hsym]
    let d := cdiff n (x a) (x b)
    by_cases hu : 1 ≤ u ∧ 2 * u < n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]
      by_cases hmin : min d (n - d) = u
      · rw [beq_iff_eq.mpr hmin]
        by_cases hdm : d ≤ n - d
        · rw [Nat.min_eq_left hdm] at hmin
          have h1 : (cdiff n (x a) (x b) == u) = true := beq_iff_eq.mpr hmin
          rw [h1, Bool.true_or]
        · rw [Nat.min_eq_right (by omega)] at hmin
          have h2 : (n - cdiff n (x a) (x b) == u) = true := beq_iff_eq.mpr hmin
          rw [h2, Bool.or_true]
      · rw [beq_false_of_ne hmin]
        have h1 : cdiff n (x a) (x b) ≠ u := by
          intro hdu
          have hdm : d ≤ n - d := by show cdiff n (x a) (x b) ≤ n - cdiff n (x a) (x b); omega
          have : min d (n - d) = d := Nat.min_eq_left hdm
          exact hmin (this.trans hdu)
        have h2 : n - cdiff n (x a) (x b) ≠ u := by
          intro hndu
          have hdm : n - d ≤ d := by show n - cdiff n (x a) (x b) ≤ cdiff n (x a) (x b); omega
          have : min d (n - d) = n - d := Nat.min_eq_right hdm
          exact hmin (this.trans hndu)
        rw [beq_false_of_ne h1, beq_false_of_ne h2]; rfl
    · simp only [hu, ↓reduceIte]
      have hne_min : min d (n - d) ≠ u := by
        intro heq
        have hle1 : min d (n - d) ≤ d := Nat.min_le_left _ _
        have hle2 : min d (n - d) ≤ n - d := Nat.min_le_right _ _
        have hpos : 1 ≤ min d (n - d) := by
          by_cases hdm : d ≤ n - d
          · rw [Nat.min_eq_left hdm]; omega
          · rw [Nat.min_eq_right (by omega)]; omega
        have h2lt : 2 * min d (n - d) < n := by omega
        exact hu ⟨by omega, by omega⟩
      exact beq_false_of_ne hne_min
  -- When `¬(1 ≤ u ∧ 2 * u < n)`, every edge fails the predicate so count is 0.
  by_cases hu : 1 ≤ u ∧ 2 * u < n
  · -- When `1 ≤ u ∧ 2 * u < n`, for each unordered edge `(a, b)`, at most one of `cdiff(a,b)=u` and `cdiff(b,a)=u` holds,
    -- so the count of edges with `udiff = u` equals `diffCount n [x 0, x 1, x 2, x 3, x 4] u`!
    have hdisj : ∀ a b : Fin 5, a ≠ b →
        (if (cdiff n (x a) (x b) == u) || (cdiff n (x b) (x a) == u) then 1 else 0) =
        (if cdiff n (x a) (x b) == u then 1 else 0) + (if cdiff n (x b) (x a) == u then 1 else 0) := by
      intro a b hab
      have ha : x a < n := hxi a
      have hb : x b < n := hxi b
      by_cases h1 : cdiff n (x a) (x b) = u
      · have h2 : cdiff n (x b) (x a) = n - u := (cdiff_neg ha hb hu.1 (by omega)).mp h1
        have h2ne : cdiff n (x b) (x a) ≠ u := by omega
        rw [beq_iff_eq.mpr h1, beq_false_of_ne h2ne]; rfl
      · rw [beq_false_of_ne h1]; cases (cdiff n (x b) (x a) == u) <;> rfl
    have hev := h.even_diff u hu.1 (by omega)
    rw [diffCount_five (hxi 0) (hxi 1) (hxi 2) (hxi 3) (hxi 4) hu.1] at hev
    unfold cnt at hev
    simp only [filter_len_cons, List.filter_nil, List.length_nil] at hev
    unfold allEdges10
    simp only [filter_len_cons, List.filter_nil, List.length_nil, udiff, edgeVerts, xf]
    rw [hpair 0 1 (by decide), hpair 0 2 (by decide), hpair 0 3 (by decide), hpair 0 4 (by decide),
        hpair 1 2 (by decide), hpair 1 3 (by decide), hpair 1 4 (by decide),
        hpair 2 3 (by decide), hpair 2 4 (by decide), hpair 3 4 (by decide)]
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hu)]
    rw [hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide), hdisj 0 4 (by decide),
        hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 1 4 (by decide),
        hdisj 2 3 (by decide), hdisj 2 4 (by decide), hdisj 3 4 (by decide)]
    have hrearr : ∀ (a01 a02 a03 a04 a10 a12 a13 a14 a20 a21 a23 a24 a30 a31 a32 a34 a40 a41 a42 a43 : Nat),
        ((a01 + a10) + ((a02 + a20) + ((a03 + a30) + ((a04 + a40) + ((a12 + a21) + ((a13 + a31) +
        ((a14 + a41) + ((a23 + a32) + ((a24 + a42) + ((a34 + a43) + 0)))))))))) =
        (a01 + (a02 + (a03 + (a04 + (a10 + (a12 + (a13 + (a14 + (a20 + (a21 + (a23 + (a24 +
        (a30 + (a31 + (a32 + (a34 + (a40 + (a41 + (a42 + (a43 + 0)))))))))))))))))))) := by
      intros; omega
    rw [hrearr]
    exact hev
  · unfold allEdges10
    simp only [filter_len_cons, List.filter_nil, List.length_nil, udiff, edgeVerts, xf]
    rw [hpair 0 1 (by decide), hpair 0 2 (by decide), hpair 0 3 (by decide), hpair 0 4 (by decide),
        hpair 1 2 (by decide), hpair 1 3 (by decide), hpair 1 4 (by decide),
        hpair 2 3 (by decide), hpair 2 4 (by decide), hpair 3 4 (by decide)]
    simp only [ite_eq_right_of_eq_false _ _ (eq_false hu), Bool.false_eq_true, ↓reduceIte]

/-! ## 4. From Equal Undirected Differences to Valid Signed Congruences -/

theorem dvd_int_of_cdiff_eq {n a b c d : Nat}
    (_ha : a < n) (hb : b < n) (_hc : c < n) (hd : d < n)
    (heq : cdiff n a b = cdiff n c d) :
    (n : Int) ∣ ((a : Int) - (b : Int) - ((c : Int) - (d : Int))) := by
  unfold cdiff at heq
  have h1 : ((a + n - b : Nat) : Int) % (n : Int) = ((c + n - d : Nat) : Int) % (n : Int) := by
    exact_mod_cast heq
  have h2 : ((a + n - b : Nat) : Int) = (a : Int) + (n : Int) - (b : Int) := by omega
  have h3 : ((c + n - d : Nat) : Int) = (c : Int) + (n : Int) - (d : Int) := by omega
  rw [h2, h3] at h1
  have hmod : (((a : Int) + (n : Int) - (b : Int)) - ((c : Int) + (n : Int) - (d : Int))) % (n : Int) = 0 := by
    rw [Int.sub_emod, h1, Int.sub_self, Int.zero_emod]
  have hsimp : ((a : Int) + (n : Int) - (b : Int)) - ((c : Int) + (n : Int) - (d : Int)) =
      (a : Int) - (b : Int) - ((c : Int) - (d : Int)) := by omega
  rw [hsimp] at hmod
  exact Int.dvd_of_emod_eq_zero hmod

theorem eq_of_dvd_sub_lt {n a b : Nat} (ha : a < n) (hb : b < n)
    (hdvd : (n : Int) ∣ ((a : Int) - (b : Int))) : a = b := by
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by
    by_cases hpos : 1 ≤ q
    · have : (n : Int) * q ≥ (n : Int) := by
        have := Int.mul_le_mul_of_nonneg_left hpos (show (0 : Int) ≤ (n : Int) by omega)
        omega
      omega
    · by_cases hneg : q ≤ -1
      · have : (n : Int) * q ≤ -(n : Int) := by
          have := Int.mul_le_mul_of_nonneg_left hneg (show (0 : Int) ≤ (n : Int) by omega)
          omega
        omega
      · omega
  subst hq0
  omega

theorem udiff_eq_implies_valid_sign {n : Nat} {y : Nat → Nat}
    (hbd : ∀ i, i < 5 → y i < n)
    (hinj : ∀ i j, i < 5 → j < 5 → y i = y j → i = j)
    {e1 e2 : Nat} (he1 : e1 < 10) (he2 : e2 < 10) (hne : e1 ≠ e2)
    (heq : udiff n y e1 = udiff n y e2) :
    ∃ sg ∈ validSignsPair e1 e2,
      (n : Int) ∣ (((y (edgeVerts e1).1 : Int) - (y (edgeVerts e1).2 : Int)) -
        sg * ((y (edgeVerts e2).1 : Int) - (y (edgeVerts e2).2 : Int))) := by
  have hev1 : (edgeVerts e1).1 < 5 ∧ (edgeVerts e1).2 < 5 ∧ (edgeVerts e1).1 < (edgeVerts e1).2 := by
    have : e1 = 0 ∨ e1 = 1 ∨ e1 = 2 ∨ e1 = 3 ∨ e1 = 4 ∨ e1 = 5 ∨ e1 = 6 ∨ e1 = 7 ∨ e1 = 8 ∨ e1 = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hev2 : (edgeVerts e2).1 < 5 ∧ (edgeVerts e2).2 < 5 ∧ (edgeVerts e2).1 < (edgeVerts e2).2 := by
    have : e2 = 0 ∨ e2 = 1 ∨ e2 = 2 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 5 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 8 ∨ e2 = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hpair_ne : edgeVerts e1 ≠ edgeVerts e2 := by
    have h1 : e1 = 0 ∨ e1 = 1 ∨ e1 = 2 ∨ e1 = 3 ∨ e1 = 4 ∨ e1 = 5 ∨ e1 = 6 ∨ e1 = 7 ∨ e1 = 8 ∨ e1 = 9 := by omega
    have h2 : e2 = 0 ∨ e2 = 1 ∨ e2 = 2 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 5 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 8 ∨ e2 = 9 := by omega
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [edgeVerts]
  let a := (edgeVerts e1).1
  let b := (edgeVerts e1).2
  let c := (edgeVerts e2).1
  let d := (edgeVerts e2).2
  have ha : y a < n := hbd a hev1.1
  have hb : y b < n := hbd b hev1.2.1
  have hc : y c < n := hbd c hev2.1
  have hd : y d < n := hbd d hev2.2.1
  -- Either `cdiff a b = cdiff c d` or `cdiff a b = cdiff d c`
  have hcases : (n : Int) ∣ (((y a : Int) - (y b : Int)) - (1 : Int) * ((y c : Int) - (y d : Int))) ∨
                (n : Int) ∣ (((y a : Int) - (y b : Int)) - (-1 : Int) * ((y c : Int) - (y d : Int))) := by
    unfold udiff at heq; dsimp only at heq
    have hm1 : min (cdiff n (y a) (y b)) (cdiff n (y b) (y a)) = cdiff n (y a) (y b) ∨
               min (cdiff n (y a) (y b)) (cdiff n (y b) (y a)) = cdiff n (y b) (y a) := by
      by_cases hle : cdiff n (y a) (y b) ≤ cdiff n (y b) (y a)
      · left; exact Nat.min_eq_left hle
      · right; exact Nat.min_eq_right (by omega)
    have hm2 : min (cdiff n (y c) (y d)) (cdiff n (y d) (y c)) = cdiff n (y c) (y d) ∨
               min (cdiff n (y c) (y d)) (cdiff n (y d) (y c)) = cdiff n (y d) (y c) := by
      by_cases hle : cdiff n (y c) (y d) ≤ cdiff n (y d) (y c)
      · left; exact Nat.min_eq_left hle
      · right; exact Nat.min_eq_right (by omega)
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · left
      have hcd := dvd_int_of_cdiff_eq ha hb hc hd (by rw [← h1, heq, h2])
      simpa using hcd
    · right
      have hcd := dvd_int_of_cdiff_eq ha hb hd hc (by rw [← h1, heq, h2])
      have : ((y a : Int) - (y b : Int)) - (-1 : Int) * ((y c : Int) - (y d : Int)) =
          (y a : Int) - (y b : Int) - ((y d : Int) - (y c : Int)) := by omega
      rw [this]; exact hcd
    · right
      have hcd := dvd_int_of_cdiff_eq hb ha hc hd (by rw [← h1, heq, h2])
      rcases hcd with ⟨q, hq⟩
      refine ⟨-q, ?_⟩
      rw [Int.mul_neg]; omega
    · left
      have hcd := dvd_int_of_cdiff_eq hb ha hd hc (by rw [← h1, heq, h2])
      rcases hcd with ⟨q, hq⟩
      refine ⟨-q, ?_⟩
      rw [Int.mul_neg]; omega
  unfold validSignsPair; dsimp only
  by_cases hadj : (a == c || a == d || b == c || b == d) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hadj)]
    by_cases hsame : (a == c || b == d) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsame)]; simp only [List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨-1, rfl, ?_⟩
      rcases hcases with hplus | hminus
      · exfalso
        simp only [Bool.or_eq_true, beq_iff_eq] at hsame
        rcases hsame with hac | hbd_eq
        · have hsub : (n : Int) ∣ ((y d : Int) - (y b : Int)) := by
            rw [hac] at hplus
            have : (y d : Int) - (y b : Int) = ((y c : Int) - (y b : Int)) - 1 * ((y c : Int) - (y d : Int)) := by omega
            rw [this]; exact hplus
          have hdb : d = b := hinj d b hev2.2.1 hev1.2.1 (eq_of_dvd_sub_lt hd hb hsub)
          exact hpair_ne (Prod.ext hac hdb.symm)
        · have hsub : (n : Int) ∣ ((y a : Int) - (y c : Int)) := by
            rw [hbd_eq] at hplus
            have : (y a : Int) - (y c : Int) = ((y a : Int) - (y d : Int)) - 1 * ((y c : Int) - (y d : Int)) := by omega
            rw [this]; exact hplus
          have hac : a = c := hinj a c hev1.1 hev2.1 (eq_of_dvd_sub_lt ha hc hsub)
          exact hpair_ne (Prod.ext hac hbd_eq)
      · exact hminus
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsame)]; simp only [List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨1, rfl, ?_⟩
      rcases hcases with hplus | hminus
      · exact hplus
      · exfalso
        simp only [Bool.or_eq_true, beq_iff_eq] at hadj hsame
        have hcross : a = d ∨ b = c := by omega
        rcases hcross with had | hbc
        · have hsub : (n : Int) ∣ ((y c : Int) - (y b : Int)) := by
            rw [had] at hminus
            have : (y c : Int) - (y b : Int) = ((y d : Int) - (y b : Int)) - (-1) * ((y c : Int) - (y d : Int)) := by omega
            rw [this]; exact hminus
          have hcb : c = b := hinj c b hev2.1 hev1.2.1 (eq_of_dvd_sub_lt hc hb hsub)
          omega
        · have hsub : (n : Int) ∣ ((y a : Int) - (y d : Int)) := by
            rw [hbc] at hminus
            have : (y a : Int) - (y d : Int) = ((y a : Int) - (y c : Int)) - (-1) * ((y c : Int) - (y d : Int)) := by omega
            rw [this]; exact hminus
          have had : a = d := hinj a d hev1.1 hev2.2.1 (eq_of_dvd_sub_lt ha hd hsub)
          omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hadj)]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hcases with hplus | hminus
    · exact ⟨1, Or.inl rfl, hplus⟩
    · exact ⟨-1, Or.inr rfl, hminus⟩

/-! ## 5. Linear Certificate Soundness & Coprime Cancellation -/

theorem row_eval_eq (y : Nat → Nat) (e1 e2 : Nat) (sg : Int) :
    ((y (edgeVerts e1).1 : Int) - (y (edgeVerts e1).2 : Int)) -
      sg * ((y (edgeVerts e2).1 : Int) - (y (edgeVerts e2).2 : Int)) =
    rowCoeff e1 e2 sg 0 * (y 0 : Int) +
    rowCoeff e1 e2 sg 1 * (y 1 : Int) +
    rowCoeff e1 e2 sg 2 * (y 2 : Int) +
    rowCoeff e1 e2 sg 3 * (y 3 : Int) +
    rowCoeff e1 e2 sg 4 * (y 4 : Int) := by
  -- Both sides are linear in `y 0 .. y 4`, verified by finite case split on endpoints `< 5`?
  -- Even simpler: prove for arbitrary `a, b, c, d < 5` by `omega` after case split on each!
  have hsingle : ∀ idx : Nat, idx < 5 → ∀ coef : Int,
      coef * (y idx : Int) =
      (if (0 : Nat) == idx then coef else 0) * (y 0 : Int) +
      (if (1 : Nat) == idx then coef else 0) * (y 1 : Int) +
      (if (2 : Nat) == idx then coef else 0) * (y 2 : Int) +
      (if (3 : Nat) == idx then coef else 0) * (y 3 : Int) +
      (if (4 : Nat) == idx then coef else 0) * (y 4 : Int) := by
    intro idx hidx coef
    have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  have he1 : (edgeVerts e1).1 < 5 ∧ (edgeVerts e1).2 < 5 := by
    unfold edgeVerts
    split <;> decide
  have he2 : (edgeVerts e2).1 < 5 ∧ (edgeVerts e2).2 < 5 := by
    unfold edgeVerts
    split <;> decide
  unfold rowCoeff
  have ha := hsingle (edgeVerts e1).1 he1.1 1
  have hb := hsingle (edgeVerts e1).2 he1.2 (-1)
  have hc := hsingle (edgeVerts e2).1 he2.1 (-sg)
  have hd := hsingle (edgeVerts e2).2 he2.2 sg
  have hlin : ∀ p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 t0 t1 t2 t3 t4 : Int,
      (p0 + q0 + r0 + t0) * (y 0 : Int) + (p1 + q1 + r1 + t1) * (y 1 : Int) +
      (p2 + q2 + r2 + t2) * (y 2 : Int) + (p3 + q3 + r3 + t3) * (y 3 : Int) +
      (p4 + q4 + r4 + t4) * (y 4 : Int) =
      (p0 * (y 0 : Int) + p1 * (y 1 : Int) + p2 * (y 2 : Int) + p3 * (y 3 : Int) + p4 * (y 4 : Int)) +
      (q0 * (y 0 : Int) + q1 * (y 1 : Int) + q2 * (y 2 : Int) + q3 * (y 3 : Int) + q4 * (y 4 : Int)) +
      (r0 * (y 0 : Int) + r1 * (y 1 : Int) + r2 * (y 2 : Int) + r3 * (y 3 : Int) + r4 * (y 4 : Int)) +
      (t0 * (y 0 : Int) + t1 * (y 1 : Int) + t2 * (y 2 : Int) + t3 * (y 3 : Int) + t4 * (y 4 : Int)) := by
    intro p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 t0 t1 t2 t3 t4
    simp only [Int.add_mul]
    omega
  rw [hlin, ← ha, ← hb, ← hc, ← hd]
  have h1 : (-sg) * (y (edgeVerts e2).1 : Int) + sg * (y (edgeVerts e2).2 : Int) =
      -(sg * ((y (edgeVerts e2).1 : Int) - (y (edgeVerts e2).2 : Int))) := by
    rw [Int.mul_sub, Int.neg_mul]; omega
  omega

theorem cert_sound {n : Nat} {y : Nat → Nat} {e0a e0b e1a e1b e2a e2b e3a e3b e4a e4b : Nat} {ce : CertEntry}
    (hchk : checkCertEntry [(e0a, e0b), (e1a, e1b), (e2a, e2b), (e3a, e3b), (e4a, e4b)] ce = true)
    (hrows :
        ((n : Int) ∣ (((y (edgeVerts e0a).1 : Int) - (y (edgeVerts e0a).2 : Int)) -
          ce.s0 * ((y (edgeVerts e0b).1 : Int) - (y (edgeVerts e0b).2 : Int)))) ∧
        ((n : Int) ∣ (((y (edgeVerts e1a).1 : Int) - (y (edgeVerts e1a).2 : Int)) -
          ce.s1 * ((y (edgeVerts e1b).1 : Int) - (y (edgeVerts e1b).2 : Int)))) ∧
        ((n : Int) ∣ (((y (edgeVerts e2a).1 : Int) - (y (edgeVerts e2a).2 : Int)) -
          ce.s2 * ((y (edgeVerts e2b).1 : Int) - (y (edgeVerts e2b).2 : Int)))) ∧
        ((n : Int) ∣ (((y (edgeVerts e3a).1 : Int) - (y (edgeVerts e3a).2 : Int)) -
          ce.s3 * ((y (edgeVerts e3b).1 : Int) - (y (edgeVerts e3b).2 : Int)))) ∧
        ((n : Int) ∣ (((y (edgeVerts e4a).1 : Int) - (y (edgeVerts e4a).2 : Int)) -
          ce.s4 * ((y (edgeVerts e4b).1 : Int) - (y (edgeVerts e4b).2 : Int))))) :
    (ce.k = 1 ∨ ce.k = 2 ∨ ce.k = 3 ∨ ce.k = 11) ∧
    ce.u < 5 ∧ ce.w < 5 ∧ ce.u ≠ ce.w ∧
    (n : Int) ∣ ((ce.k : Int) * ((y ce.u : Int) - (y ce.w : Int))) := by
    unfold checkCertEntry at hchk
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
               bne_iff_ne, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hchk
    rcases hchk with ⟨⟨⟨⟨hk, hu⟩, hw⟩, huw⟩, hcol⟩
    refine ⟨by omega, hu, hw, huw, ?_⟩
    rcases hrows with ⟨hr0, hr1, hr2, hr3, hr4⟩
    have hcomb : (n : Int) ∣
        (ce.c0 * (((y (edgeVerts e0a).1 : Int) - (y (edgeVerts e0a).2 : Int)) -
          ce.s0 * ((y (edgeVerts e0b).1 : Int) - (y (edgeVerts e0b).2 : Int))) +
         ce.c1 * (((y (edgeVerts e1a).1 : Int) - (y (edgeVerts e1a).2 : Int)) -
          ce.s1 * ((y (edgeVerts e1b).1 : Int) - (y (edgeVerts e1b).2 : Int))) +
         ce.c2 * (((y (edgeVerts e2a).1 : Int) - (y (edgeVerts e2a).2 : Int)) -
          ce.s2 * ((y (edgeVerts e2b).1 : Int) - (y (edgeVerts e2b).2 : Int))) +
         ce.c3 * (((y (edgeVerts e3a).1 : Int) - (y (edgeVerts e3a).2 : Int)) -
          ce.s3 * ((y (edgeVerts e3b).1 : Int) - (y (edgeVerts e3b).2 : Int))) +
         ce.c4 * (((y (edgeVerts e4a).1 : Int) - (y (edgeVerts e4a).2 : Int)) -
          ce.s4 * ((y (edgeVerts e4b).1 : Int) - (y (edgeVerts e4b).2 : Int)))) := by
      exact Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add
        (Int.dvd_mul_of_dvd_right hr0)
        (Int.dvd_mul_of_dvd_right hr1))
        (Int.dvd_mul_of_dvd_right hr2))
        (Int.dvd_mul_of_dvd_right hr3))
        (Int.dvd_mul_of_dvd_right hr4)
    rw [row_eval_eq y e0a e0b ce.s0, row_eval_eq y e1a e1b ce.s1,
        row_eval_eq y e2a e2b ce.s2, row_eval_eq y e3a e3b ce.s3,
        row_eval_eq y e4a e4b ce.s4] at hcomb
    have hc0 := hcol 0 (by omega)
    have hc1 := hcol 1 (by omega)
    have hc2 := hcol 2 (by omega)
    have hc3 := hcol 3 (by omega)
    have hc4 := hcol 4 (by omega)
    have hrearr :
        ce.c0 * (rowCoeff e0a e0b ce.s0 0 * (y 0 : Int) + rowCoeff e0a e0b ce.s0 1 * (y 1 : Int) +
          rowCoeff e0a e0b ce.s0 2 * (y 2 : Int) + rowCoeff e0a e0b ce.s0 3 * (y 3 : Int) +
          rowCoeff e0a e0b ce.s0 4 * (y 4 : Int)) +
        ce.c1 * (rowCoeff e1a e1b ce.s1 0 * (y 0 : Int) + rowCoeff e1a e1b ce.s1 1 * (y 1 : Int) +
          rowCoeff e1a e1b ce.s1 2 * (y 2 : Int) + rowCoeff e1a e1b ce.s1 3 * (y 3 : Int) +
          rowCoeff e1a e1b ce.s1 4 * (y 4 : Int)) +
        ce.c2 * (rowCoeff e2a e2b ce.s2 0 * (y 0 : Int) + rowCoeff e2a e2b ce.s2 1 * (y 1 : Int) +
          rowCoeff e2a e2b ce.s2 2 * (y 2 : Int) + rowCoeff e2a e2b ce.s2 3 * (y 3 : Int) +
          rowCoeff e2a e2b ce.s2 4 * (y 4 : Int)) +
        ce.c3 * (rowCoeff e3a e3b ce.s3 0 * (y 0 : Int) + rowCoeff e3a e3b ce.s3 1 * (y 1 : Int) +
          rowCoeff e3a e3b ce.s3 2 * (y 2 : Int) + rowCoeff e3a e3b ce.s3 3 * (y 3 : Int) +
          rowCoeff e3a e3b ce.s3 4 * (y 4 : Int)) +
        ce.c4 * (rowCoeff e4a e4b ce.s4 0 * (y 0 : Int) + rowCoeff e4a e4b ce.s4 1 * (y 1 : Int) +
          rowCoeff e4a e4b ce.s4 2 * (y 2 : Int) + rowCoeff e4a e4b ce.s4 3 * (y 3 : Int) +
          rowCoeff e4a e4b ce.s4 4 * (y 4 : Int)) =
        (ce.c0 * rowCoeff e0a e0b ce.s0 0 + ce.c1 * rowCoeff e1a e1b ce.s1 0 +
         ce.c2 * rowCoeff e2a e2b ce.s2 0 + ce.c3 * rowCoeff e3a e3b ce.s3 0 +
         ce.c4 * rowCoeff e4a e4b ce.s4 0) * (y 0 : Int) +
        (ce.c0 * rowCoeff e0a e0b ce.s0 1 + ce.c1 * rowCoeff e1a e1b ce.s1 1 +
         ce.c2 * rowCoeff e2a e2b ce.s2 1 + ce.c3 * rowCoeff e3a e3b ce.s3 1 +
         ce.c4 * rowCoeff e4a e4b ce.s4 1) * (y 1 : Int) +
        (ce.c0 * rowCoeff e0a e0b ce.s0 2 + ce.c1 * rowCoeff e1a e1b ce.s1 2 +
         ce.c2 * rowCoeff e2a e2b ce.s2 2 + ce.c3 * rowCoeff e3a e3b ce.s3 2 +
         ce.c4 * rowCoeff e4a e4b ce.s4 2) * (y 2 : Int) +
        (ce.c0 * rowCoeff e0a e0b ce.s0 3 + ce.c1 * rowCoeff e1a e1b ce.s1 3 +
         ce.c2 * rowCoeff e2a e2b ce.s2 3 + ce.c3 * rowCoeff e3a e3b ce.s3 3 +
         ce.c4 * rowCoeff e4a e4b ce.s4 3) * (y 3 : Int) +
        (ce.c0 * rowCoeff e0a e0b ce.s0 4 + ce.c1 * rowCoeff e1a e1b ce.s1 4 +
         ce.c2 * rowCoeff e2a e2b ce.s2 4 + ce.c3 * rowCoeff e3a e3b ce.s3 4 +
         ce.c4 * rowCoeff e4a e4b ce.s4 4) * (y 4 : Int) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
      omega
    rw [hrearr, hc0, hc1, hc2, hc3, hc4] at hcomb
    have htarget :
        ((if (0 : Nat) = ce.u then (ce.k : Int) else 0) + (if (0 : Nat) = ce.w then -(ce.k : Int) else 0)) * (y 0 : Int) +
        ((if (1 : Nat) = ce.u then (ce.k : Int) else 0) + (if (1 : Nat) = ce.w then -(ce.k : Int) else 0)) * (y 1 : Int) +
        ((if (2 : Nat) = ce.u then (ce.k : Int) else 0) + (if (2 : Nat) = ce.w then -(ce.k : Int) else 0)) * (y 2 : Int) +
        ((if (3 : Nat) = ce.u then (ce.k : Int) else 0) + (if (3 : Nat) = ce.w then -(ce.k : Int) else 0)) * (y 3 : Int) +
        ((if (4 : Nat) = ce.u then (ce.k : Int) else 0) + (if (4 : Nat) = ce.w then -(ce.k : Int) else 0)) * (y 4 : Int) =
        (ce.k : Int) * ((y ce.u : Int) - (y ce.w : Int)) := by
      have hu5 : ce.u = 0 ∨ ce.u = 1 ∨ ce.u = 2 ∨ ce.u = 3 ∨ ce.u = 4 := by omega
      have hw5 : ce.w = 0 ∨ ce.w = 1 ∨ ce.w = 2 ∨ ce.w = 3 ∨ ce.w = 4 := by omega
      rcases hu5 with h | h | h | h | h <;> rcases hw5 with h' | h' | h' | h' | h' <;>
        rw [h, h'] <;> simp [Int.mul_sub, Int.neg_mul] <;> omega
    rw [htarget] at hcomb
    exact hcomb


/-- Coprime cancellation over `Int`: if `Nat.gcd n k = 1` and `(n : Int) ∣ (k : Int) * d`,
    then `(n : Int) ∣ d`. -/
theorem dvd_of_coprime_mul {n k : Nat} {d : Int}
    (hcop : Nat.gcd n k = 1) (hdvd : (n : Int) ∣ (k : Int) * d) :
    (n : Int) ∣ d := by
  have h2 : n ∣ k * d.natAbs := by
    have habs := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_mul] using habs
  have h3 : n ∣ d.natAbs := Nat.Coprime.dvd_of_dvd_mul_left hcop h2
  exact Int.ofNat_dvd_left.mpr h3

theorem gcd_one_of_not_dvd_prime {n p : Nat} (hp : p = 2 ∨ p = 3 ∨ p = 11) (hnd : ¬(p ∣ n)) :
    Nat.gcd n p = 1 := by
  have hdvd : Nat.gcd n p ∣ p := Nat.gcd_dvd_right n p
  have hdvd_n : Nat.gcd n p ∣ n := Nat.gcd_dvd_left n p
  rcases hp with rfl | rfl | rfl
  · have hle : Nat.gcd n 2 ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hpos : 0 < Nat.gcd n 2 := Nat.gcd_pos_of_pos_right n (by omega)
    have : Nat.gcd n 2 = 1 ∨ Nat.gcd n 2 = 2 := by omega
    rcases this with h1 | h2
    · exact h1
    · rw [h2] at hdvd_n; exact absurd hdvd_n hnd
  · have hle : Nat.gcd n 3 ≤ 3 := Nat.le_of_dvd (by omega) hdvd
    have hpos : 0 < Nat.gcd n 3 := Nat.gcd_pos_of_pos_right n (by omega)
    have : Nat.gcd n 3 = 1 ∨ Nat.gcd n 3 = 2 ∨ Nat.gcd n 3 = 3 := by omega
    rcases this with h1 | h2 | h3
    · exact h1
    · rw [h2] at hdvd; exact absurd hdvd (by decide)
    · rw [h3] at hdvd_n; exact absurd hdvd_n hnd
  · have hle : Nat.gcd n 11 ≤ 11 := Nat.le_of_dvd (by omega) hdvd
    have hpos : 0 < Nat.gcd n 11 := Nat.gcd_pos_of_pos_right n (by omega)
    have : Nat.gcd n 11 = 1 ∨ Nat.gcd n 11 = 2 ∨ Nat.gcd n 11 = 3 ∨ Nat.gcd n 11 = 4 ∨
           Nat.gcd n 11 = 5 ∨ Nat.gcd n 11 = 6 ∨ Nat.gcd n 11 = 7 ∨ Nat.gcd n 11 = 8 ∨
           Nat.gcd n 11 = 9 ∨ Nat.gcd n 11 = 10 ∨ Nat.gcd n 11 = 11 := by omega
    rcases this with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
    · exact h1
    · rw [h2] at hdvd; exact absurd hdvd (by decide)
    · rw [h3] at hdvd; exact absurd hdvd (by decide)
    · rw [h4] at hdvd; exact absurd hdvd (by decide)
    · rw [h5] at hdvd; exact absurd hdvd (by decide)
    · rw [h6] at hdvd; exact absurd hdvd (by decide)
    · rw [h7] at hdvd; exact absurd hdvd (by decide)
    · rw [h8] at hdvd; exact absurd hdvd (by decide)
    · rw [h9] at hdvd; exact absurd hdvd (by decide)
    · rw [h10] at hdvd; exact absurd hdvd (by decide)
    · rw [h11] at hdvd_n; exact absurd hdvd_n hnd

/-! ## 6. Main Classification Theorems (Theorems 2 & 3) -/

/-- Auxiliary: zip membership extraction for equal-length lists. -/
theorem exists_zip_partner {α β : Type} {A : List α} {B : List β}
    (hlen : A.length = B.length) {a : α} (ha : a ∈ A) :
    ∃ b, (a, b) ∈ A.zip B := by
  induction A generalizing B with
  | nil => simp at ha
  | cons x xs ih =>
    cases B with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.mem_cons] at ha
      rcases ha with rfl | hxs
      · exact ⟨y, by simp [List.zip]⟩
      · obtain ⟨b, hb⟩ := ih hlen hxs
        exact ⟨b, List.mem_cons_of_mem _ hb⟩

/-- **Theorem 2 (Necessity for Odd `n`)**:
    Every odd `n ≥ 1` admitting a weight-5 orthogonal binary circulant satisfies
    `(3 ∣ n ∧ 9 ≤ n) ∨ 11 ∣ n`. -/
theorem odd_wt5_necessity {n : Nat} {x : Fin 5 → Nat}
    (hodd : n % 2 = 1) (h : Orth5 n x) :
    (3 ∣ n ∧ 9 ≤ n) ∨ 11 ∣ n := by
  -- First show `5 ≤ n` from 5 distinct residues `< n`.
  have hnd := h.nodup
  have hbd := h.bound
  have hxi : ∀ i : Fin 5, x i < n := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact hbd (x 0) (by simp)
    | 1, _ => exact hbd (x 1) (by simp)
    | 2, _ => exact hbd (x 2) (by simp)
    | 3, _ => exact hbd (x 3) (by simp)
    | 4, _ => exact hbd (x 4) (by simp)
  have hneq : ∀ i j : Fin 5, i ≠ j → x i ≠ x j := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true] at hnd
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    match i, hi, j, hj with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ => exact absurd rfl hij
    | 0, _, 1, _ => exact hnd.1.1
    | 0, _, 2, _ => exact hnd.1.2.1
    | 0, _, 3, _ => exact hnd.1.2.2.1
    | 0, _, 4, _ => exact hnd.1.2.2.2
    | 1, _, 0, _ => exact Ne.symm hnd.1.1
    | 1, _, 2, _ => exact hnd.2.1.1
    | 1, _, 3, _ => exact hnd.2.1.2.1
    | 1, _, 4, _ => exact hnd.2.1.2.2
    | 2, _, 0, _ => exact Ne.symm hnd.1.2.1
    | 2, _, 1, _ => exact Ne.symm hnd.2.1.1
    | 2, _, 3, _ => exact hnd.2.2.1.1
    | 2, _, 4, _ => exact hnd.2.2.1.2
    | 3, _, 0, _ => exact Ne.symm hnd.1.2.2.1
    | 3, _, 1, _ => exact Ne.symm hnd.2.1.2.1
    | 3, _, 2, _ => exact Ne.symm hnd.2.2.1.1
    | 3, _, 4, _ => exact hnd.2.2.2
    | 4, _, 0, _ => exact Ne.symm hnd.1.2.2.2
    | 4, _, 1, _ => exact Ne.symm hnd.2.1.2.2
    | 4, _, 2, _ => exact Ne.symm hnd.2.2.1.2
    | 4, _, 3, _ => exact Ne.symm hnd.2.2.2
  have hn5 : 5 ≤ n := by
    have h0 := hxi 0; have h1 := hxi 1; have h2 := hxi 2; have h3 := hxi 3; have h4 := hxi 4
    have h01 := hneq 0 1 (by decide); have h02 := hneq 0 2 (by decide)
    have h03 := hneq 0 3 (by decide); have h04 := hneq 0 4 (by decide)
    have h12 := hneq 1 2 (by decide); have h13 := hneq 1 3 (by decide)
    have h14 := hneq 1 4 (by decide); have h23 := hneq 2 3 (by decide)
    have h24 := hneq 2 4 (by decide); have h34 := hneq 3 4 (by decide)
    omega
  by_cases h3 : 3 ∣ n
  · left
    refine ⟨h3, ?_⟩
    rcases h3 with ⟨q, rfl⟩
    omega
  · by_cases h11 : 11 ∣ n
    · exact Or.inr h11
    · -- Now `n % 2 = 1`, `¬(3 ∣ n)`, `¬(11 ∣ n)`: derive `False` via the 96 certificates!
      exfalso
      let xf : Nat → Nat := fun i =>
        match i with | 0 => x 0 | 1 => x 1 | 2 => x 2 | 3 => x 3 | 4 => x 4 | _ => 0
      have heven := orth5_even_udiff_fibers hodd h
      obtain ⟨M, hM_mem, hM_eq⟩ := exists_matching_of_even_fibers (udiff n xf) 5 allEdges10 (by decide) heven
      -- Extract witness `(oid, pid)` from `allOrbitWitnesses_valid`
      have hOW := allOrbitWitnesses_valid
      unfold checkAllOrbitWitnesses at hOW
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hOW
      obtain ⟨⟨hlen1, hlen2⟩, hallW⟩ := hOW
      obtain ⟨⟨oid, pid⟩, hzip⟩ := exists_zip_partner (by omega : (genMatchings 6 allEdges10).length = orbitWitnesses.length) hM_mem
      have hw := hallW (M, (oid, pid)) hzip
      simp only [decide_eq_true_eq] at hw
      rcases hw with ⟨⟨hoid, hpid⟩, hperm_eq⟩
      -- Permuted vertex assignment `y i = xf (p[i])`
      let p := perms5.getD pid #[]
      have hp_valid : isPerm5 p = true := by
        have hP := allPerms_valid
        unfold checkAllPerms at hP
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hP
        have hmem_p : p ∈ perms5.toList := by
          have : pid < perms5.size := by omega
          simp only [p, Array.getD, this, ↓reduceDIte]
          exact Array.getElem_mem_toList this
        exact hP.2 p hmem_p
      let y : Nat → Nat := fun i => xf (p.getD i 0)
      have hy_bd : ∀ i, i < 5 → y i < n := by
        intro i hi
        have hpi : p.getD i 0 < 5 := by
          unfold isPerm5 at hp_valid
          simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hp_valid
          exact hp_valid.1.2 i (by omega)
        have : p.getD i 0 = 0 ∨ p.getD i 0 = 1 ∨ p.getD i 0 = 2 ∨ p.getD i 0 = 3 ∨ p.getD i 0 = 4 := by omega
        rcases this with hpv | hpv | hpv | hpv | hpv <;> (dsimp only [y]; rw [hpv]; exact hxi _)
      have hy_inj : ∀ i j, i < 5 → j < 5 → y i = y j → i = j := by
        intro i j hi hj hyij
        unfold isPerm5 at hp_valid
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
                   beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hp_valid
        have hpi : p.getD i 0 < 5 := hp_valid.1.2 i (by omega)
        have hpj : p.getD j 0 < 5 := hp_valid.1.2 j (by omega)
        have hpeq : p.getD i 0 = p.getD j 0 := by
          have h1 : p.getD i 0 = 0 ∨ p.getD i 0 = 1 ∨ p.getD i 0 = 2 ∨ p.getD i 0 = 3 ∨ p.getD i 0 = 4 := by omega
          have h2 : p.getD j 0 = 0 ∨ p.getD j 0 = 1 ∨ p.getD j 0 = 2 ∨ p.getD j 0 = 3 ∨ p.getD j 0 = 4 := by omega
          rcases h1 with hpi_eq | hpi_eq | hpi_eq | hpi_eq | hpi_eq <;>
          rcases h2 with hpj_eq | hpj_eq | hpj_eq | hpj_eq | hpj_eq
          all_goals
            dsimp only [y] at hyij
            rw [hpi_eq, hpj_eq] at hyij ⊢
            try rfl
            try exact absurd hyij (hneq _ _ (by decide))
        have hchk := hp_valid.2 i (by omega) j (by omega)
        rcases hchk with hfalse | hsame
        · exact absurd (beq_iff_eq.mpr hpeq) (by rw [hfalse]; decide)
        · exact hsame
      -- Orbit representative `orb = orbitReps.getD oid []` has 5 distinct valid edge pairs
      let orb := orbitReps.getD oid []
      have horb_info : orb.length = 5 ∧ ∀ pr ∈ orb, pr.1 < 10 ∧ pr.2 < 10 ∧ pr.1 ≠ pr.2 := by
        have hOD := allOrbitsDistinct_valid
        unfold checkAllOrbitsDistinct at hOD
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hOD
        have hmem_o : orb ∈ orbitReps.toList := by
          have : oid < orbitReps.size := by omega
          simp only [orb, Array.getD, this, ↓reduceDIte]
          exact Array.getElem_mem_toList this
        have ho := hOD.2 orb hmem_o
        simp only [decide_eq_true_eq, bne_iff_ne] at ho
        exact ⟨ho.1, fun pr hpr => by have := ho.2 pr hpr; exact ⟨this.1.1, this.1.2, this.2⟩⟩
      -- Every pair `(e1, e2) ∈ orb` has `udiff n y e1 = udiff n y e2`
      have horb_udiff : ∀ pr ∈ orb, udiff n y pr.1 = udiff n y pr.2 := by
        intro pr hpr
        have hpr_bd := horb_info.2 pr hpr
        rw [← udiff_applyPermEdge n xf p hp_valid pr.1 hpr_bd.1,
            ← udiff_applyPermEdge n xf p hp_valid pr.2 hpr_bd.2.1]
        have hmem_pm : (if applyPermEdge p pr.1 ≤ applyPermEdge p pr.2
            then (applyPermEdge p pr.1, applyPermEdge p pr.2)
            else (applyPermEdge p pr.2, applyPermEdge p pr.1)) ∈ M := by
          rw [← hperm_eq]
          unfold applyPermMatching
          rw [mem_sortPairs_iff]
          exact List.mem_map.mpr ⟨pr, hpr, rfl⟩
        have heq_m := hM_eq _ hmem_pm
        by_cases hle : applyPermEdge p pr.1 ≤ applyPermEdge p pr.2
        · simp only [hle, ↓reduceIte] at heq_m; exact heq_m
        · simp only [hle, ↓reduceIte] at heq_m; exact heq_m.symm
      -- Destructure `orb` into its 5 pairs using `horb_info.1 : orb.length = 5`
      rcases horb_eq : orb with _ | ⟨⟨e0a, e0b⟩, _ | ⟨⟨e1a, e1b⟩, _ | ⟨⟨e2a, e2b⟩, _ | ⟨⟨e3a, e3b⟩, _ | ⟨⟨e4a, e4b⟩, _ | _⟩⟩⟩⟩⟩
      · have := horb_info.1; simp [horb_eq] at this
      · have := horb_info.1; simp [horb_eq] at this
      · have := horb_info.1; simp [horb_eq] at this
      · have := horb_info.1; simp [horb_eq] at this
      · have := horb_info.1; simp [horb_eq] at this
      · have hb0 := horb_info.2 (e0a, e0b) (by simp [horb_eq])
        have hb1 := horb_info.2 (e1a, e1b) (by simp [horb_eq])
        have hb2 := horb_info.2 (e2a, e2b) (by simp [horb_eq])
        have hb3 := horb_info.2 (e3a, e3b) (by simp [horb_eq])
        have hb4 := horb_info.2 (e4a, e4b) (by simp [horb_eq])
        obtain ⟨s0, hs0_mem, hr0⟩ := udiff_eq_implies_valid_sign hy_bd hy_inj hb0.1 hb0.2.1 hb0.2.2
          (horb_udiff (e0a, e0b) (by simp [horb_eq]))
        obtain ⟨s1, hs1_mem, hr1⟩ := udiff_eq_implies_valid_sign hy_bd hy_inj hb1.1 hb1.2.1 hb1.2.2
          (horb_udiff (e1a, e1b) (by simp [horb_eq]))
        obtain ⟨s2, hs2_mem, hr2⟩ := udiff_eq_implies_valid_sign hy_bd hy_inj hb2.1 hb2.2.1 hb2.2.2
          (horb_udiff (e2a, e2b) (by simp [horb_eq]))
        obtain ⟨s3, hs3_mem, hr3⟩ := udiff_eq_implies_valid_sign hy_bd hy_inj hb3.1 hb3.2.1 hb3.2.2
          (horb_udiff (e3a, e3b) (by simp [horb_eq]))
        obtain ⟨s4, hs4_mem, hr4⟩ := udiff_eq_implies_valid_sign hy_bd hy_inj hb4.1 hb4.2.1 hb4.2.2
          (horb_udiff (e4a, e4b) (by simp [horb_eq]))
        -- Look up the verified certificate for `(oid, s0, s1, s2, s3, s4)`
        have hAC := allCerts_valid
        unfold checkAllCerts at hAC
        rw [List.all_eq_true] at hAC
        have hOC := hAC oid (List.mem_range.mpr hoid)
        unfold checkOrbitCerts at hOC
        have hget : orbitReps.getD oid [] = [(e0a, e0b), (e1a, e1b), (e2a, e2b), (e3a, e3b), (e4a, e4b)] := horb_eq
        rw [hget] at hOC
        simp only [List.all_eq_true] at hOC
        have hspec := hOC s0 hs0_mem s1 hs1_mem s2 hs2_mem s3 hs3_mem s4 hs4_mem
        cases hfind : findCertFor oid s0 s1 s2 s3 s4 with
        | none => rw [hfind] at hspec; simp at hspec
        | some ce =>
          rw [hfind] at hspec; dsimp only at hspec
          have hce_match : ce.s0 = s0 ∧ ce.s1 = s1 ∧ ce.s2 = s2 ∧ ce.s3 = s3 ∧ ce.s4 = s4 := by
            unfold findCertFor at hfind
            have hpred := List.find?_some hfind
            simp only [Bool.and_eq_true, beq_iff_eq] at hpred
            exact ⟨hpred.1.1.1.1.2, hpred.1.1.1.2, hpred.1.1.2, hpred.1.2, hpred.2⟩
          rcases hce_match with ⟨hs0e, hs1e, hs2e, hs3e, hs4e⟩
          rw [← hs0e] at hr0; rw [← hs1e] at hr1; rw [← hs2e] at hr2
          rw [← hs3e] at hr3; rw [← hs4e] at hr4
          dsimp only at hr0 hr1 hr2 hr3 hr4
          obtain ⟨hk, hu5, hw5, huw, hdvd_k⟩ := @cert_sound n y e0a e0b e1a e1b e2a e2b e3a e3b e4a e4b ce hspec ⟨hr0, hr1, hr2, hr3, hr4⟩
          have hcop : Nat.gcd n ce.k = 1 := by
            rcases hk with hk1 | hk2 | hk3 | hk11
            · rw [hk1]; exact Nat.gcd_one_right n
            · rw [hk2]; exact gcd_one_of_not_dvd_prime (Or.inl rfl) (by intro ⟨q, hq⟩; omega)
            · rw [hk3]; exact gcd_one_of_not_dvd_prime (Or.inr (Or.inl rfl)) h3
            · rw [hk11]; exact gcd_one_of_not_dvd_prime (Or.inr (Or.inr rfl)) h11
          have hdvd_diff : (n : Int) ∣ ((y ce.u : Int) - (y ce.w : Int)) :=
            dvd_of_coprime_mul hcop hdvd_k
          have hy_eq : y ce.u = y ce.w :=
            eq_of_dvd_sub_lt (hy_bd ce.u hu5) (hy_bd ce.w hw5) hdvd_diff
          exact huw (hy_inj ce.u ce.w hu5 hw5 hy_eq)
      · have := horb_info.1; simp [horb_eq] at this

/-- **Theorem 2 (Complete Exact Classification for All Odd `n ≥ 1`)**. -/
theorem odd_wt5_iff {n : Nat} (hodd : n % 2 = 1) :
    (∃ x : Fin 5 → Nat, Orth5 n x) ↔ (3 ∣ n ∧ 9 ≤ n) ∨ 11 ∣ n := by
  constructor
  · rintro ⟨x, hx⟩
    exact odd_wt5_necessity hodd hx
  · intro h
    exact wt5_orth_sufficient (Or.inr h) (by omega)

/-- **Theorem 3 (Complete Classification for All Even `n ≥ 2`)**. -/
theorem even_wt5_iff {n : Nat} (heven : 2 ∣ n) (hn : 1 ≤ n) :
    (∃ x : Fin 5 → Nat, Orth5 n x) ↔ 6 ≤ n := by
  constructor
  · rintro ⟨x, hx⟩
    have hnd := hx.nodup
    have hbd := hx.bound
    have hxi : ∀ i : Fin 5, x i < n := by
      rintro ⟨i, hi⟩
      match i, hi with
      | 0, _ => exact hbd (x 0) (by simp)
      | 1, _ => exact hbd (x 1) (by simp)
      | 2, _ => exact hbd (x 2) (by simp)
      | 3, _ => exact hbd (x 3) (by simp)
      | 4, _ => exact hbd (x 4) (by simp)
    have hneq : ∀ i j : Fin 5, i ≠ j → x i ≠ x j := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true] at hnd
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      match i, hi, j, hj with
      | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ => exact absurd rfl hij
      | 0, _, 1, _ => exact hnd.1.1
      | 0, _, 2, _ => exact hnd.1.2.1
      | 0, _, 3, _ => exact hnd.1.2.2.1
      | 0, _, 4, _ => exact hnd.1.2.2.2
      | 1, _, 0, _ => exact Ne.symm hnd.1.1
      | 1, _, 2, _ => exact hnd.2.1.1
      | 1, _, 3, _ => exact hnd.2.1.2.1
      | 1, _, 4, _ => exact hnd.2.1.2.2
      | 2, _, 0, _ => exact Ne.symm hnd.1.2.1
      | 2, _, 1, _ => exact Ne.symm hnd.2.1.1
      | 2, _, 3, _ => exact hnd.2.2.1.1
      | 2, _, 4, _ => exact hnd.2.2.1.2
      | 3, _, 0, _ => exact Ne.symm hnd.1.2.2.1
      | 3, _, 1, _ => exact Ne.symm hnd.2.1.2.1
      | 3, _, 2, _ => exact Ne.symm hnd.2.2.1.1
      | 3, _, 4, _ => exact hnd.2.2.2
      | 4, _, 0, _ => exact Ne.symm hnd.1.2.2.2
      | 4, _, 1, _ => exact Ne.symm hnd.2.1.2.2
      | 4, _, 2, _ => exact Ne.symm hnd.2.2.1.2
      | 4, _, 3, _ => exact Ne.symm hnd.2.2.2
    have hn5 : 5 ≤ n := by
      have h0 := hxi 0; have h1 := hxi 1; have h2 := hxi 2; have h3 := hxi 3; have h4 := hxi 4
      have h01 := hneq 0 1 (by decide); have h02 := hneq 0 2 (by decide)
      have h03 := hneq 0 3 (by decide); have h04 := hneq 0 4 (by decide)
      have h12 := hneq 1 2 (by decide); have h13 := hneq 1 3 (by decide)
      have h14 := hneq 1 4 (by decide); have h23 := hneq 2 3 (by decide)
      have h24 := hneq 2 4 (by decide); have h34 := hneq 3 4 (by decide)
      omega
    rcases heven with ⟨m, rfl⟩
    omega
  · intro h6
    exact wt5_orth_sufficient (Or.inl ⟨heven, h6⟩) hn

/-- **Unified Exact Classification for All `n ≥ 1`**:
    A weight-5 orthogonal binary circulant of order `n ≥ 1` exists iff
    `(2 ∣ n ∧ 6 ≤ n) ∨ (3 ∣ n ∧ 9 ≤ n) ∨ 11 ∣ n`. -/
theorem wt5_orth_iff {n : Nat} (hn : 1 ≤ n) :
    (∃ x : Fin 5 → Nat, Orth5 n x) ↔ (2 ∣ n ∧ 6 ≤ n) ∨ (3 ∣ n ∧ 9 ≤ n) ∨ 11 ∣ n := by
  by_cases hpar : n % 2 = 0
  · have heven : 2 ∣ n := ⟨n / 2, by omega⟩
    rw [even_wt5_iff heven hn]
    constructor
    · intro h6; exact Or.inl ⟨heven, h6⟩
    · rintro (⟨_, h6⟩ | ⟨_, h9⟩ | ⟨m, rfl⟩)
      · exact h6
      · omega
      · omega
  · have hodd : n % 2 = 1 := by omega
    rw [odd_wt5_iff hodd]
    constructor
    · intro h; exact Or.inr h
    · rintro (⟨⟨m, rfl⟩, _⟩ | h)
      · omega
      · exact h

end Weight5OrthCirculants
