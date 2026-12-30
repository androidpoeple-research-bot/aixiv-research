import UniversalKDeck.MagnusAlgebra
import UniversalKDeck.CommutatorLift

/-!
# Node 3: Free Lie Algebra Rank & Left-Normed Basis of Cardinality L_q(j)

Pure `Init` formalization of:
1. Strict lexicographic order `lexLt` on `Word q` and Lyndon words `isLyndon`,
   together with `lyndonWords q j : List (Word q)` (cardinality `L_q(j)`).
2. Standard Lyndon factorization (`minSuffixSplit`) and triangularity of the standard
   Lyndon bracketing `lyndonTree`: `[w] b(w) = 1` and `[z] b(w) = 0` for all
   `|z| = |w|` with `z <_{lex} w`, proving `ZLinIndep` of `{b(w) : w ∈ lyndonWords q j}`.
3. Jacobi identity and left-normed spanning: every Lie tree of size `j ≥ 2` lies in
   the `Z`-span (hence `Q`-span) of left-normed brackets `leftNormed a₁ a₂ bs` (`|bs| + 2 = j`).
4. Integer-cleared rational span (`InQSpan`) and Steinitz Exchange Lemma, extracting
   exactly `(lyndonWords q j).length` `Z`-linearly independent left-normed brackets
   of degree `j` for every `q : Nat` and `j ≥ 2`.
-/

namespace UniversalKDeck

theorem length_pos_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

theorem list_split_at {α : Type} (l : List α) (k : Nat) (hk : k < l.length) :
    l = l.take k ++ l[k]'hk :: l.drop (k + 1) := by
  rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]

/-! ### 1. Strict Lexicographic Order on `Word q` -/

def lexLt {q : Nat} : Word q → Word q → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: u, b :: v =>
    if a.val < b.val then true
    else if a = b then lexLt u v
    else false

theorem lexLt_irrefl {q : Nat} : ∀ (w : Word q), lexLt w w = false
  | [] => rfl
  | a :: u => by
    simp only [lexLt, Nat.lt_irrefl, ite_false, ite_true]
    exact lexLt_irrefl u

theorem lexLt_trans {q : Nat} :
    ∀ {u v w : Word q}, lexLt u v = true → lexLt v w = true → lexLt u w = true
  | [], [], _, h1, _ => by simp [lexLt] at h1
  | [], _ :: _, [], _, h2 => by simp [lexLt] at h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [lexLt] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [lexLt] at h2
  | a :: u, b :: v, c :: w, h1, h2 => by
    simp only [lexLt] at h1 h2 ⊢
    by_cases hab : a.val < b.val
    · by_cases hbc : b.val < c.val
      · have hac : a.val < c.val := Nat.lt_trans hab hbc
        simp [hac]
      · simp only [hbc, ite_false] at h2
        by_cases hbc_eq : b = c
        · subst hbc_eq; simp [hab]
        · simp [hbc_eq] at h2
    · simp only [hab, ite_false] at h1
      by_cases hab_eq : a = b
      · subst hab_eq
        simp only [ite_true] at h1
        by_cases hbc : a.val < c.val
        · simp [hbc]
        · simp only [hbc, ite_false] at h2 ⊢
          by_cases hac_eq : a = c
          · subst hac_eq; simp only [ite_true] at h2 ⊢; exact lexLt_trans h1 h2
          · simp [hac_eq] at h2
      · simp [hab_eq] at h1

theorem lexLt_trichotomy {q : Nat} :
    ∀ (u v : Word q), lexLt u v = true ∨ u = v ∨ lexLt v u = true
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl rfl
  | _ :: _, [] => Or.inr (Or.inr rfl)
  | a :: u, b :: v => by
    by_cases hab : a.val < b.val
    · exact Or.inl (by simp [lexLt, hab])
    · by_cases hba : b.val < a.val
      · exact Or.inr (Or.inr (by simp [lexLt, hba]))
      · have heq : a = b := Fin.ext (by omega)
        subst heq
        rcases lexLt_trichotomy u v with h | rfl | h
        · exact Or.inl (by simp [lexLt, h])
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by simp [lexLt, h]))

theorem lexLt_asymm {q : Nat} {u v : Word q} (h1 : lexLt u v = true) :
    lexLt v u = false := by
  cases h : lexLt v u with
  | false => rfl
  | true =>
    have hc := lexLt_trans h1 h
    rw [lexLt_irrefl] at hc
    exact absurd hc (by decide)

theorem lexLt_append_left {q : Nat} :
    ∀ (p u v : Word q), lexLt (p ++ u) (p ++ v) = lexLt u v
  | [], _, _ => rfl
  | a :: p, u, v => by
    simp only [List.cons_append, lexLt, Nat.lt_irrefl, ite_false, ite_true]
    exact lexLt_append_left p u v

theorem lexLt_append_right_of_same_len {q : Nat} :
    ∀ {u₁ u₂ : Word q} (v₁ v₂ : Word q),
      u₁.length = u₂.length →
      lexLt (u₁ ++ v₁) (u₂ ++ v₂) = true →
      lexLt u₁ u₂ = true ∨ (u₁ = u₂ ∧ lexLt v₁ v₂ = true)
  | [], [], _, _, _, h => Or.inr ⟨rfl, h⟩
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | a :: u₁, b :: u₂, v₁, v₂, hlen, h => by
    simp only [List.cons_append, lexLt] at h ⊢
    by_cases hab : a.val < b.val
    · exact Or.inl (by simp [hab])
    · simp only [hab, ite_false] at h
      by_cases hab_eq : a = b
      · subst hab_eq
        simp only [ite_true] at h
        have hlen' : u₁.length = u₂.length := by simpa using hlen
        rcases lexLt_append_right_of_same_len v₁ v₂ hlen' h with hlt | ⟨rfl, hv⟩
        · exact Or.inl (by simp [hlt])
        · exact Or.inr ⟨rfl, hv⟩
      · simp [hab_eq] at h

theorem lexLt_append_of_lt_not_prefix {q : Nat} :
    ∀ {w v : Word q} (u : Word q),
      v.length < w.length → lexLt w v = true → lexLt w (v ++ u) = true
  | [], _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlt => by simp [lexLt] at hlt
  | a :: w, b :: v, u, hlen, hlt => by
    simp only [List.cons_append, lexLt] at hlt ⊢
    by_cases hab : a.val < b.val
    · simp [hab]
    · simp only [hab, ite_false] at hlt ⊢
      by_cases hab_eq : a = b
      · subst hab_eq
        simp only [ite_true] at hlt ⊢
        exact lexLt_append_of_lt_not_prefix u (by simpa using hlen) hlt
      · simp [hab_eq] at hlt

theorem lexLt_prefix_of_lt_append {q : Nat} :
    ∀ {u v : Word q} (w : Word q),
      u.length < v.length → lexLt u v = true →
      lexLt (u ++ w) v = true ∨ ∃ t, t ≠ [] ∧ u ++ t = v
  | [], [], _, hlen, _ => by omega
  | [], b :: v, _, _, _ => Or.inr ⟨b :: v, List.cons_ne_nil _ _, rfl⟩
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | a :: u, b :: v, w, hlen, hlt => by
    simp only [List.cons_append, lexLt] at hlt ⊢
    by_cases hab : a.val < b.val
    · exact Or.inl (by simp [hab])
    · simp only [hab, ite_false] at hlt ⊢
      by_cases hab_eq : a = b
      · subst hab_eq
        simp only [ite_true] at hlt ⊢
        rcases lexLt_prefix_of_lt_append w (by simpa using hlen) hlt with h1 | ⟨t, ht, heq⟩
        · exact Or.inl h1
        · exact Or.inr ⟨t, ht, by simp [heq]⟩
      · simp [hab_eq] at hlt

/-! ### 2. Lyndon Words & Standard Factorization -/

def properSuffixes {q : Nat} : Word q → List (Word q)
  | [] => []
  | _ :: [] => []
  | _ :: (b :: w) => (b :: w) :: properSuffixes (b :: w)

theorem mem_properSuffixes_iff {q : Nat} :
    ∀ (w v : Word q), v ∈ properSuffixes w ↔ ∃ u, u ≠ [] ∧ v ≠ [] ∧ u ++ v = w
  | [], v => by
    simp only [properSuffixes, List.not_mem_nil, false_iff]
    rintro ⟨u, hu, _, heq⟩
    cases u <;> simp at hu heq
  | [a], v => by
    simp only [properSuffixes, List.not_mem_nil, false_iff]
    rintro ⟨u, hu, hv, heq⟩
    cases u with
    | nil => exact hu rfl
    | cons _ u' =>
      cases u' with
      | nil => cases v <;> simp at hv heq
      | cons _ _ => simp at heq
  | a :: b :: w, v => by
    simp only [properSuffixes, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact ⟨[a], List.cons_ne_nil _ _, List.cons_ne_nil _ _, rfl⟩
      · rcases (mem_properSuffixes_iff (b :: w) v).mp h with ⟨u, hu, hv, heq⟩
        exact ⟨a :: u, List.cons_ne_nil _ _, hv, by simp [heq]⟩
    · rintro ⟨u, hu, hv, heq⟩
      cases u with
      | nil => exact absurd rfl hu
      | cons x u' =>
        cases u' with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
          exact Or.inl heq.2
        | cons y u'' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          right
          exact (mem_properSuffixes_iff (b :: w) v).mpr
            ⟨y :: u'', List.cons_ne_nil _ _, hv, by simp [heq.2]⟩

def isLyndon {q : Nat} (w : Word q) : Bool :=
  !w.isEmpty && (properSuffixes w).all (fun v => lexLt w v)

theorem isLyndon_iff {q : Nat} (w : Word q) :
    isLyndon w = true ↔ w ≠ [] ∧ ∀ u v, u ≠ [] → v ≠ [] → u ++ v = w → lexLt w v = true := by
  simp only [isLyndon, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true]
  constructor
  · rintro ⟨hne, hall⟩
    refine ⟨hne, fun u v hu hv heq => hall v ((mem_properSuffixes_iff w v).mpr ⟨u, hu, hv, heq⟩)⟩
  · rintro ⟨hne, hall⟩
    refine ⟨hne, fun v hv => ?_⟩
    rcases (mem_properSuffixes_iff w v).mp hv with ⟨u, hu, hvne, heq⟩
    exact hall u v hu hvne heq

theorem nodup_allWords (q : Nat) : ∀ k : Nat, (allWords q k).Nodup
  | 0 => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | k + 1 => by
    simp only [allWords]
    have hnd_fin := nodup_finList q
    have hnd_k := nodup_allWords q k
    generalize hfl : finList q = fl at hnd_fin ⊢
    clear hfl
    induction fl with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rw [List.nodup_cons] at hnd_fin
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨hnd_k.map (fun u => a :: u) (fun x y hne heq => hne (by injection heq)),
              ih hnd_fin.2, ?_⟩
      intro x hx y hy
      simp only [List.mem_map] at hx
      simp only [List.mem_flatMap, List.mem_map] at hy
      rcases hx with ⟨u, _, rfl⟩
      rcases hy with ⟨b, hb, v, _, rfl⟩
      intro heq
      have hab : a = b := by injection heq
      exact hnd_fin.1 (hab ▸ hb)

/-- All `q`-ary Lyndon words of length `j`. -/
def lyndonWords (q j : Nat) : List (Word q) :=
  (allWords q j).filter isLyndon

theorem nodup_lyndonWords (q j : Nat) : (lyndonWords q j).Nodup :=
  (nodup_allWords q j).filter _

theorem mem_lyndonWords {q j : Nat} {w : Word q} (hw : w ∈ lyndonWords q j) :
    w.length = j ∧ isLyndon w = true := by
  simp only [lyndonWords, List.mem_filter] at hw
  exact ⟨length_of_mem_allWords hw.1, hw.2⟩

def minSuffixSplit {q : Nat} : Word q → Word q × Word q
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: w =>
    match w with
    | [] => ([a], [b])
    | _ :: _ =>
      let (u', v') := minSuffixSplit (b :: w)
      if lexLt (b :: w) v' then ([a], b :: w) else (a :: u', v')

theorem minSuffixSplit_spec {q : Nat} :
    ∀ (w : Word q), 2 ≤ w.length →
      let (u, v) := minSuffixSplit w
      u ≠ [] ∧ v ≠ [] ∧ u ++ v = w ∧
      ∀ s ∈ properSuffixes w, s = v ∨ lexLt v s = true
  | [], h => by simp at h
  | [_], h => by simp at h
  | [a, b], _ => by simp [minSuffixSplit, properSuffixes]
  | a :: b :: c :: w, _ => by
    have ih := minSuffixSplit_spec (b :: c :: w) (by simp)
    have hdef : minSuffixSplit (a :: b :: c :: w) =
        let (u', v') := minSuffixSplit (b :: c :: w)
        if lexLt (b :: c :: w) v' then ([a], b :: c :: w) else (a :: u', v') := rfl
    rw [hdef]
    rcases hsp : minSuffixSplit (b :: c :: w) with ⟨u', v'⟩
    rw [hsp] at ih
    dsimp only at ih ⊢
    rcases ih with ⟨hu', hv', heq', hmin'⟩
    by_cases hlt : lexLt (b :: c :: w) v' = true
    · simp only [hlt, ite_true]
      refine ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, rfl, fun s hs => ?_⟩
      have hps : properSuffixes (a :: b :: c :: w) = (b :: c :: w) :: properSuffixes (b :: c :: w) := rfl
      rw [hps, List.mem_cons] at hs
      rcases hs with rfl | hs'
      · exact Or.inl rfl
      · rcases hmin' s hs' with rfl | hvs
        · exact Or.inr hlt
        · exact Or.inr (lexLt_trans hlt hvs)
    · have hltf : lexLt (b :: c :: w) v' = false := Bool.eq_false_iff.mpr hlt
      simp only [hltf, Bool.false_eq_true, ite_false]
      refine ⟨List.cons_ne_nil _ _, hv', by simp [heq'], fun s hs => ?_⟩
      have hps : properSuffixes (a :: b :: c :: w) = (b :: c :: w) :: properSuffixes (b :: c :: w) := rfl
      rw [hps, List.mem_cons] at hs
      rcases hs with rfl | hs'
      · rcases lexLt_trichotomy (b :: c :: w) v' with h1 | h2 | h3
        · exact absurd h1 hlt
        · exact Or.inl h2
        · exact Or.inr h3
      · exact hmin' s hs'

theorem lyndon_standard_factorization {q : Nat} (w : Word q)
    (hlen : 2 ≤ w.length) (hlyn : isLyndon w = true) :
    let (u, v) := minSuffixSplit w
    isLyndon u = true ∧ isLyndon v = true ∧ u ++ v = w ∧
    u.length < w.length ∧ v.length < w.length ∧ lexLt w (v ++ u) = true := by
  have hsp := minSuffixSplit_spec w hlen
  cases heq_sp : minSuffixSplit w with
  | mk u v =>
  simp only [heq_sp] at hsp ⊢
  rcases hsp with ⟨hu, hv, huv, hmin⟩
  have hlen_w : u.length + v.length = w.length := by rw [← huv, List.length_append]
  have hu_pos : 0 < u.length := length_pos_of_ne_nil hu
  have hv_pos : 0 < v.length := length_pos_of_ne_nil hv
  have hu_lt : u.length < w.length := by omega
  have hv_lt : v.length < w.length := by omega
  have hlyn_spec := (isLyndon_iff w).mp hlyn
  have hv_lyn : isLyndon v = true := by
    rw [isLyndon_iff]
    refine ⟨hv, fun p s hp hs hps => ?_⟩
    have hs_mem : s ∈ properSuffixes w :=
      (mem_properSuffixes_iff w s).mpr
        ⟨u ++ p, by intro h; cases u <;> simp at hu h, hs, by rw [List.append_assoc, hps, huv]⟩
    have hne : s ≠ v := by
      intro h; subst h
      have : p.length + s.length = s.length := by rw [← List.length_append, hps]
      have : 0 < p.length := length_pos_of_ne_nil hp
      omega
    rcases hmin s hs_mem with h | h
    · exact absurd h hne
    · exact h
  have hu_lyn : isLyndon u = true := by
    rw [isLyndon_iff]
    refine ⟨hu, fun p s hp hs hps => ?_⟩
    have hw_lt_sv : lexLt w (s ++ v) = true := hlyn_spec.2 p (s ++ v) hp
      (by intro h; cases s <;> simp at hs h) (by rw [← List.append_assoc, hps, huv])
    have hs_lt_u_len : s.length < u.length := by
      have : p.length + s.length = u.length := by rw [← List.length_append, hps]
      have : 0 < p.length := length_pos_of_ne_nil hp
      omega
    rcases lexLt_trichotomy u s with h1 | h2 | h3
    · exact h1
    · subst h2; omega
    · rcases lexLt_prefix_of_lt_append v hs_lt_u_len h3 with hsv_lt_u | ⟨t, ht, hst⟩
      · have hu_lt_w : lexLt u w = true := by
          rw [← huv]
          have haux : ∀ (x y : Word q), y ≠ [] → lexLt x (x ++ y) = true := by
            intro x y hy
            induction x with
            | nil => cases y with | nil => exact absurd rfl hy | cons _ _ => rfl
            | cons _ _ ih => simp [lexLt, ih]
          exact haux u v hv
        have hbad := lexLt_trans hsv_lt_u hu_lt_w
        have hfalse := lexLt_asymm hw_lt_sv
        rw [hbad] at hfalse
        exact absurd hfalse (by decide)
      · have htv_lt_v : lexLt (t ++ v) v = true := by
          rw [← huv, ← hst, List.append_assoc, lexLt_append_left] at hw_lt_sv
          exact hw_lt_sv
        have htv_mem : t ++ v ∈ properSuffixes w :=
          (mem_properSuffixes_iff w (t ++ v)).mpr
            ⟨s, hs, by intro h; cases t <;> simp at ht h, by rw [← List.append_assoc, hst, huv]⟩
        rcases hmin (t ++ v) htv_mem with heq | hlt
        · have : t.length + v.length = v.length := by rw [← List.length_append, heq]
          have : 0 < t.length := length_pos_of_ne_nil ht
          omega
        · have hfalse := lexLt_asymm hlt
          rw [htv_lt_v] at hfalse
          exact absurd hfalse (by decide)
  have hw_lt_v : lexLt w v = true := hlyn_spec.2 u v hu hv huv
  have hw_lt_vu : lexLt w (v ++ u) = true := lexLt_append_of_lt_not_prefix u hv_lt hw_lt_v
  exact ⟨hu_lyn, hv_lyn, huv, hu_lt, hv_lt, hw_lt_vu⟩

/-! ### 3. Lie Trees, Lyndon Bracketing & Triangularity -/

inductive LieTree (q : Nat) where
  | leaf : Fin q → LieTree q
  | node : LieTree q → LieTree q → LieTree q

def LieTree.size {q : Nat} : LieTree q → Nat
  | .leaf _ => 1
  | .node l r => l.size + r.size

theorem LieTree.size_pos {q : Nat} : ∀ (t : LieTree q), 1 ≤ t.size
  | .leaf _ => Nat.le_refl 1
  | .node l r => by
    have h1 := LieTree.size_pos l
    have h2 := LieTree.size_pos r
    simp only [LieTree.size]; omega

def LieTree.eval {q : Nat} : LieTree q → Series q
  | .leaf a => Series.letter a
  | .node l r => Series.comm l.eval r.eval

theorem LieTree.eval_homog {q : Nat} :
    ∀ (t : LieTree q) (z : Word q), z.length ≠ t.size → t.eval z = 0
  | .leaf a, z, hne => by
    simp only [LieTree.eval, LieTree.size, Series.letter] at hne ⊢
    cases z with
    | nil => rfl
    | cons c z' =>
      cases z' with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
  | .node l r, z, hne => by
    simp only [LieTree.eval, LieTree.size, Series.comm, Series.sub, Series.mul] at hne ⊢
    have h1 : ((splits z).map (fun p => l.eval p.1 * r.eval p.2)).sum = 0 :=
      Series.list_sum_map_eq_zero_int _ _ (fun p hp => by
        have hlen := splits_length_add z p hp
        by_cases h1 : p.1.length = l.size
        · have h2 : p.2.length ≠ r.size := by omega
          rw [LieTree.eval_homog r p.2 h2, Int.mul_zero]
        · rw [LieTree.eval_homog l p.1 h1, Int.zero_mul])
    have h2 : ((splits z).map (fun p => r.eval p.1 * l.eval p.2)).sum = 0 :=
      Series.list_sum_map_eq_zero_int _ _ (fun p hp => by
        have hlen := splits_length_add z p hp
        by_cases h1 : p.1.length = r.size
        · have h2 : p.2.length ≠ l.size := by omega
          rw [LieTree.eval_homog l p.2 h2, Int.mul_zero]
        · rw [LieTree.eval_homog r p.1 h1, Int.zero_mul])
    rw [h1, h2]; rfl

theorem splits_unique_of_length {α : Type} :
    ∀ (z : List α) (d : Nat) (f : List α × List α → Int),
      (∀ p ∈ splits z, p.1.length ≠ d → f p = 0) →
      d ≤ z.length →
      ((splits z).map f).sum = f (z.take d, z.drop d)
  | [], 0, f, _, _ => by simp [splits]
  | [], _ + 1, _, _, hle => by simp at hle
  | a :: z, 0, f, hzero, _ => by
    simp only [splits, List.map_cons, List.sum_cons, List.take_zero, List.drop_zero,
      List.map_map, Function.comp_def]
    have hrest : ((splits z).map (fun p => f (a :: p.1, p.2))).sum = 0 :=
      Series.list_sum_map_eq_zero_int _ _ (fun p hp =>
        hzero (a :: p.1, p.2)
          (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun r => (a :: r.1, r.2)) hp))
          (by simp))
    rw [hrest, Int.add_zero]
  | a :: z, d + 1, f, hzero, hle => by
    simp only [splits, List.map_cons, List.sum_cons, List.take_succ_cons, List.drop_succ_cons,
      List.map_map, Function.comp_def]
    have h0 : f ([], a :: z) = 0 := hzero ([], a :: z) (List.mem_cons_self ..) (by simp)
    rw [h0, Int.zero_add]
    exact splits_unique_of_length z d (fun p => f (a :: p.1, p.2))
      (fun p hp hne =>
        hzero (a :: p.1, p.2)
          (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun r => (a :: r.1, r.2)) hp))
          (by simp; omega))
      (by simpa using hle)

def lyndonTree {q : Nat} (w : Word q) (h : isLyndon w = true) : LieTree q :=
  match hw : w with
  | [] => absurd rfl ((isLyndon_iff []).mp h).1
  | [a] => .leaf a
  | a :: b :: rest =>
    let sp := minSuffixSplit (a :: b :: rest)
    have hfac := lyndon_standard_factorization (a :: b :: rest) (by simp) (hw ▸ h)
    .node (lyndonTree sp.1 hfac.1) (lyndonTree sp.2 hfac.2.1)
termination_by w.length
decreasing_by
  · exact hfac.2.2.2.1
  · exact hfac.2.2.2.2.1

theorem lyndonTree_size {q : Nat} (w : Word q) (h : isLyndon w = true) :
    (lyndonTree w h).size = w.length := by
  match hw : w with
  | [] => exact absurd rfl ((isLyndon_iff []).mp h).1
  | [a] =>
    subst hw
    simp [lyndonTree, LieTree.size]
  | a :: b :: rest =>
    subst hw
    rw [lyndonTree]
    dsimp only
    have hfac := lyndon_standard_factorization (a :: b :: rest) (by simp) h
    dsimp only at hfac
    have ih1 := lyndonTree_size (minSuffixSplit (a :: b :: rest)).1 hfac.1
    have ih2 := lyndonTree_size (minSuffixSplit (a :: b :: rest)).2 hfac.2.1
    simp only [LieTree.size, ih1, ih2]
    rw [← List.length_append, hfac.2.2.1]
termination_by w.length
decreasing_by
  · exact hfac.2.2.2.1
  · exact hfac.2.2.2.2.1

/-- Triangularity of the standard Lyndon bracketing:
    `(lyndonTree w h).eval w = 1`, and `(lyndonTree w h).eval z = 0` for every
    `|z| = |w|` with `z <_{lex} w`. -/
theorem lyndonTree_triangular {q : Nat} (w : Word q) (h : isLyndon w = true) :
    (lyndonTree w h).eval w = 1 ∧
    ∀ z : Word q, z.length = w.length → lexLt z w = true → (lyndonTree w h).eval z = 0 := by
  match hw : w with
  | [] => exact absurd rfl ((isLyndon_iff []).mp h).1
  | [a] =>
    subst hw
    rw [lyndonTree]
    constructor
    · simp [LieTree.eval, Series.letter]
    · intro z hlen hlt
      cases z with
      | nil => simp at hlen
      | cons c z' =>
        cases z' with
        | nil =>
          have hne : c ≠ a := by
            intro heq; subst heq; simp [lexLt_irrefl] at hlt
          simp [LieTree.eval, Series.letter, hne]
        | cons _ _ => simp at hlen
  | a :: b :: rest =>
    subst hw
    rw [lyndonTree]
    dsimp only
    have hfac := lyndon_standard_factorization (a :: b :: rest) (by simp) h
    dsimp only at hfac
    let u := (minSuffixSplit (a :: b :: rest)).1
    let v := (minSuffixSplit (a :: b :: rest)).2
    have ihu := lyndonTree_triangular u hfac.1
    have ihv := lyndonTree_triangular v hfac.2.1
    have hsu : (lyndonTree u hfac.1).size = u.length := lyndonTree_size u hfac.1
    have hsv : (lyndonTree v hfac.2.1).size = v.length := lyndonTree_size v hfac.2.1
    have huv : u ++ v = a :: b :: rest := hfac.2.2.1
    have hw_lt_vu : lexLt (a :: b :: rest) (v ++ u) = true := hfac.2.2.2.2.2
    have heval_uv : ∀ z : Word q, z.length = (a :: b :: rest).length →
        Series.mul (lyndonTree u hfac.1).eval (lyndonTree v hfac.2.1).eval z =
        (lyndonTree u hfac.1).eval (z.take u.length) *
        (lyndonTree v hfac.2.1).eval (z.drop u.length) := by
      intro z hz
      simp only [Series.mul]
      exact splits_unique_of_length z u.length _
        (fun p _ hne => by rw [LieTree.eval_homog _ p.1 (by omega), Int.zero_mul])
        (by have hlt : u.length < z.length := by rw [hz]; exact hfac.2.2.2.1
            omega)
    have heval_vu : ∀ z : Word q, z.length = (a :: b :: rest).length →
        Series.mul (lyndonTree v hfac.2.1).eval (lyndonTree u hfac.1).eval z =
        (lyndonTree v hfac.2.1).eval (z.take v.length) *
        (lyndonTree u hfac.1).eval (z.drop v.length) := by
      intro z hz
      simp only [Series.mul]
      exact splits_unique_of_length z v.length _
        (fun p _ hne => by rw [LieTree.eval_homog _ p.1 (by omega), Int.zero_mul])
        (by have hlt : v.length < z.length := by rw [hz]; exact hfac.2.2.2.2.1
            omega)
    have hvu_zero : ∀ z : Word q, z.length = (a :: b :: rest).length →
        lexLt z (v ++ u) = true →
        Series.mul (lyndonTree v hfac.2.1).eval (lyndonTree u hfac.1).eval z = 0 := by
      intro z hz hlt
      rw [heval_vu z hz]
      have hlen_z : u.length + v.length = z.length := by rw [hz, ← huv, List.length_append]
      have htake_len : (z.take v.length).length = v.length := by simp; omega
      have hdrop_len : (z.drop v.length).length = u.length := by simp; omega
      have hcat : z.take v.length ++ z.drop v.length = z := List.take_append_drop v.length z
      rw [← hcat] at hlt
      rcases lexLt_append_right_of_same_len (z.drop v.length) u htake_len hlt with h1 | ⟨_, h2⟩
      · rw [ihv.2 (z.take v.length) htake_len h1, Int.zero_mul]
      · rw [ihu.2 (z.drop v.length) hdrop_len h2, Int.mul_zero]
    constructor
    · simp only [LieTree.eval, Series.comm, Series.sub]
      rw [heval_uv (a :: b :: rest) rfl, hvu_zero (a :: b :: rest) rfl hw_lt_vu]
      have htk : (a :: b :: rest).take u.length = u := by rw [← huv]; simp
      have hdr : (a :: b :: rest).drop u.length = v := by rw [← huv]; simp
      rw [htk, hdr, ihu.1, ihv.1]
      rfl
    · intro z hz hlt
      simp only [LieTree.eval, Series.comm, Series.sub]
      rw [heval_uv z hz, hvu_zero z hz (lexLt_trans hlt hw_lt_vu)]
      have hlen_z : u.length + v.length = z.length := by rw [hz, ← huv, List.length_append]
      have htake_len : (z.take u.length).length = u.length := by simp; omega
      have hdrop_len : (z.drop u.length).length = v.length := by simp; omega
      have hcat : z.take u.length ++ z.drop u.length = z := List.take_append_drop u.length z
      rw [← hcat, ← huv] at hlt
      rcases lexLt_append_right_of_same_len (z.drop u.length) v htake_len hlt with h1 | ⟨_, h2⟩
      · rw [ihu.2 (z.take u.length) htake_len h1, Int.zero_mul]; rfl
      · rw [ihv.2 (z.drop u.length) hdrop_len h2, Int.mul_zero]; rfl
termination_by w.length
decreasing_by
  · exact hfac.2.2.2.1
  · exact hfac.2.2.2.2.1

/-! ### 4. Linear Combinations, `ZLinIndep`, and Integer-Cleared `InQSpan` -/

def linComb {q : Nat} : List Int → List (Series q) → Series q
  | [], _ => Series.zero
  | _, [] => Series.zero
  | c :: cs, f :: fs => Series.add (Series.smul c f) (linComb cs fs)

theorem linComb_append {q : Nat} :
    ∀ (cs₁ cs₂ : List Int) (fs₁ fs₂ : List (Series q)),
      cs₁.length = fs₁.length →
      linComb (cs₁ ++ cs₂) (fs₁ ++ fs₂) = Series.add (linComb cs₁ fs₁) (linComb cs₂ fs₂)
  | [], cs₂, [], fs₂, _ => by simp [linComb, Series.zero_add]
  | _ :: _, _, [], _, h => by simp at h
  | [], _, _ :: _, _, h => by simp at h
  | c :: cs₁, cs₂, f :: fs₁, fs₂, h => by
    simp only [List.cons_append, linComb]
    rw [linComb_append cs₁ cs₂ fs₁ fs₂ (by simpa using h), Series.add_assoc]

theorem linComb_smul {q : Nat} (k : Int) :
    ∀ (cs : List Int) (fs : List (Series q)),
      Series.smul k (linComb cs fs) = linComb (cs.map (fun c => k * c)) fs
  | [], _ => by funext u; simp [linComb, Series.smul, Series.zero]
  | _ :: _, [] => by funext u; simp [linComb, Series.smul, Series.zero]
  | c :: cs, f :: fs => by
    simp only [List.map_cons, linComb]
    rw [← linComb_smul k cs fs]
    funext u; simp only [Series.smul, Series.add, Int.mul_add, Int.mul_assoc]

theorem linComb_add {q : Nat} :
    ∀ (cs₁ cs₂ : List Int) (fs : List (Series q)),
      cs₁.length = fs.length → cs₂.length = fs.length →
      Series.add (linComb cs₁ fs) (linComb cs₂ fs) =
        linComb (List.zipWith (· + ·) cs₁ cs₂) fs
  | [], [], [], _, _ => by funext u; simp [linComb, Series.add, Series.zero]
  | c₁ :: cs₁, c₂ :: cs₂, f :: fs, h1, h2 => by
    simp only [List.zipWith_cons_cons, linComb]
    rw [← linComb_add cs₁ cs₂ fs (by simpa using h1) (by simpa using h2)]
    funext u; simp only [Series.add, Series.smul, Int.add_mul]; omega
  | [], _ :: _, _, h1, h2 => by simp at h1 h2; omega
  | _ :: _, [], _, h1, h2 => by simp at h1 h2; omega
  | _ :: _, _ :: _, [], h1, _ => by simp at h1

theorem linComb_zeros {q : Nat} :
    ∀ (fs : List (Series q)), linComb (List.replicate fs.length 0) fs = Series.zero
  | [] => rfl
  | f :: fs => by
    simp only [List.length_cons, List.replicate_succ, linComb, linComb_zeros fs]
    funext u; simp [Series.add, Series.smul, Series.zero]

/-- `Z`-linear independence of a list of series. -/
def ZLinIndep {q : Nat} (S : List (Series q)) : Prop :=
  ∀ cs : List Int, cs.length = S.length →
    (∀ u : Word q, linComb cs S u = 0) → ∀ c ∈ cs, c = 0

/-- Integer-cleared `Q`-span: `d * f = ∑ c_i s_i` for some `d ≠ 0` and integer coefficients `cs`. -/
def InQSpan {q : Nat} (f : Series q) (S : List (Series q)) : Prop :=
  ∃ (d : Int) (cs : List Int), d ≠ 0 ∧ cs.length = S.length ∧
    ∀ u : Word q, d * f u = linComb cs S u

theorem inQSpan_zero {q : Nat} (S : List (Series q)) : InQSpan Series.zero S :=
  ⟨1, List.replicate S.length 0, by decide, List.length_replicate ..,
    fun u => by rw [linComb_zeros]; simp [Series.zero]⟩

theorem inQSpan_of_mem {q : Nat} {f : Series q} :
    ∀ {S : List (Series q)}, f ∈ S → InQSpan f S
  | [], h => nomatch h
  | g :: gs, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · refine ⟨1, 1 :: List.replicate gs.length 0, by decide, by simp, fun u => ?_⟩
      simp only [linComb, Series.add, Series.smul, linComb_zeros, Series.zero, Int.one_mul, Int.add_zero]
    · rcases inQSpan_of_mem hmem with ⟨d, cs, hd, hlen, heq⟩
      refine ⟨d, 0 :: cs, hd, by simp [hlen], fun u => ?_⟩
      simp only [linComb, Series.add, Series.smul, Int.zero_mul, Int.zero_add]
      exact heq u

theorem inQSpan_add {q : Nat} {f g : Series q} {S : List (Series q)}
    (hf : InQSpan f S) (hg : InQSpan g S) : InQSpan (Series.add f g) S := by
  rcases hf with ⟨d₁, cs₁, hd₁, hlen₁, heq₁⟩
  rcases hg with ⟨d₂, cs₂, hd₂, hlen₂, heq₂⟩
  refine ⟨d₁ * d₂, List.zipWith (· + ·) (cs₁.map (d₂ * ·)) (cs₂.map (d₁ * ·)),
    Int.mul_ne_zero hd₁ hd₂, by simp [hlen₁, hlen₂], fun u => ?_⟩
  rw [← linComb_add (cs₁.map (d₂ * ·)) (cs₂.map (d₁ * ·)) S (by simp [hlen₁]) (by simp [hlen₂])]
  rw [← linComb_smul d₂ cs₁ S, ← linComb_smul d₁ cs₂ S]
  simp only [Series.add, Series.smul]
  rw [← heq₁ u, ← heq₂ u, Int.mul_add]
  have h1 : d₁ * d₂ * f u = d₂ * (d₁ * f u) := by
    rw [Int.mul_comm d₁ d₂, Int.mul_assoc]
  have h2 : d₁ * d₂ * g u = d₁ * (d₂ * g u) := by
    rw [Int.mul_assoc]
  omega

theorem inQSpan_sub {q : Nat} {f g : Series q} {S : List (Series q)}
    (hf : InQSpan f S) (hg : InQSpan g S) : InQSpan (Series.sub f g) S := by
  rcases hf with ⟨d₁, cs₁, hd₁, hlen₁, heq₁⟩
  rcases hg with ⟨d₂, cs₂, hd₂, hlen₂, heq₂⟩
  refine ⟨d₁ * d₂, List.zipWith (· + ·) (cs₁.map (d₂ * ·)) (cs₂.map ((-d₁) * ·)),
    Int.mul_ne_zero hd₁ hd₂, by simp [hlen₁, hlen₂], fun u => ?_⟩
  rw [← linComb_add (cs₁.map (d₂ * ·)) (cs₂.map ((-d₁) * ·)) S (by simp [hlen₁]) (by simp [hlen₂])]
  rw [← linComb_smul d₂ cs₁ S, ← linComb_smul (-d₁) cs₂ S]
  simp only [Series.add, Series.sub, Series.smul]
  rw [← heq₁ u, ← heq₂ u, Int.mul_sub]
  have h1 : d₁ * d₂ * f u = d₂ * (d₁ * f u) := by
    rw [Int.mul_comm d₁ d₂, Int.mul_assoc]
  have h2 : -(d₁ * d₂ * g u) = (-d₁) * (d₂ * g u) := by
    rw [Int.neg_mul, Int.mul_assoc]
  omega

theorem inQSpan_mono {q : Nat} {f : Series q} {S T : List (Series q)}
    (hf : InQSpan f S) (hST : ∀ x ∈ S, InQSpan x T) : InQSpan f T := by
  rcases hf with ⟨d, cs, hd, hlen, heq⟩
  have hcomb : ∀ (cs' : List Int) (S' : List (Series q)),
      cs'.length = S'.length → (∀ x ∈ S', InQSpan x T) →
      InQSpan (linComb cs' S') T := by
    intro cs' S'
    induction cs' generalizing S' with
    | nil =>
      intro _ _
      exact inQSpan_zero T
    | cons c cs'' ih =>
      intro hl hmem
      cases S' with
      | nil => simp at hl
      | cons x xs =>
        simp only [linComb]
        have hx := hmem x (List.mem_cons_self ..)
        have hxs := ih xs (by simpa using hl) (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
        have hcx : InQSpan (Series.smul c x) T := by
          rcases hx with ⟨d', ds, hd', hld, heqd⟩
          refine ⟨d', ds.map (c * ·), hd', by simp [hld], fun u => ?_⟩
          rw [← linComb_smul c ds T]
          simp only [Series.smul]
          rw [← heqd u, ← Int.mul_assoc, Int.mul_comm d' c, Int.mul_assoc]
        exact inQSpan_add hcx hxs
  rcases hcomb cs S hlen hST with ⟨d', ds, hd', hld, heqd⟩
  refine ⟨d' * d, ds, Int.mul_ne_zero hd' hd, hld, fun u => ?_⟩
  rw [Int.mul_assoc, heq u, heqd u]

theorem inQSpan_cons_of_mem {q : Nat} {f g : Series q} {S : List (Series q)}
    (hf : InQSpan f S) : InQSpan f (g :: S) :=
  inQSpan_mono hf (fun _ hx => inQSpan_of_mem (List.mem_cons_of_mem g hx))

/-! ### 5. Triangularity Implies `ZLinIndep` for Lyndon Brackets -/

/-- Any list of distinct Lyndon words of equal length has `Z`-linearly independent
    standard Lyndon brackets. -/
theorem zLinIndep_lyndon_aux {q : Nat} (j : Nat) :
    ∀ (ws : List (Word q)),
      ws.Nodup →
      (∀ w ∈ ws, w.length = j ∧ isLyndon w = true) →
      ∀ (cs : List Int), cs.length = ws.length →
        (∀ u : Word q,
          (List.zipWith (fun c w =>
            if h : isLyndon w = true then c * (lyndonTree w h).eval u else 0) cs ws).sum = 0) →
        ∀ c ∈ cs, c = 0 := by
  intro ws
  induction hlen_ws : ws.length generalizing ws with
  | zero =>
    intro _ _ cs hcs _ c hc
    cases cs with
    | nil => cases hc
    | cons _ _ => simp at hcs
  | succ n ih =>
    intro hnd hvalid cs hcs hzero
    -- Find the lex-smallest word in `ws` (since ws is nonempty!).
    have hne : ws ≠ [] := by intro h; subst h; simp at hlen_ws
    have hex_min : ∃ idx : Nat, ∃ hidx : idx < ws.length,
        ∀ k (hk : k < ws.length), k ≠ idx → lexLt (ws[idx]'hidx) (ws[k]'hk) = true := by
      clear ih hvalid cs hcs hzero hlen_ws
      induction ws with
      | nil => exact absurd rfl hne
      | cons a as iha =>
        rw [List.nodup_cons] at hnd
        cases as with
        | nil =>
          refine ⟨0, by simp, fun k hk hne0 => by simp at hk; omega⟩
        | cons b bs =>
          rcases iha hnd.2 (List.cons_ne_nil _ _) with ⟨idx, hidx, hmin⟩
          by_cases hab : lexLt a ((b :: bs)[idx]'hidx) = true
          · refine ⟨0, by simp, fun k hk hne0 => ?_⟩
            cases k with
            | zero => exact absurd rfl hne0
            | succ k' =>
              have hk' : k' < (b :: bs).length := by simpa using hk
              by_cases hkeq : k' = idx
              · subst hkeq; exact hab
              · exact lexLt_trans hab (hmin k' hk' hkeq)
          · refine ⟨idx + 1, by simpa using Nat.succ_lt_succ hidx, fun k hk hne' => ?_⟩
            cases k with
            | zero =>
              have hne_a : a ≠ (b :: bs)[idx]'hidx := by
                intro heq; exact hnd.1 (heq ▸ List.getElem_mem hidx)
              rcases lexLt_trichotomy a ((b :: bs)[idx]'hidx) with h1 | h2 | h3
              · exact absurd h1 hab
              · exact absurd h2 hne_a
              · exact h3
            | succ k' =>
              exact hmin k' (by simpa using hk) (by omega)
    rcases hex_min with ⟨idx, hidx, hmin⟩
    let wmin := ws[idx]'hidx
    have hwmin_valid := hvalid wmin (List.getElem_mem hidx)
    -- Helper: sum of zipWith equals sum over Fin indices, or evaluate directly at wmin!
    have hzip_eval : ∀ (l₁ : List Int) (l₂ : List (Word q)) (u : Word q),
        l₁.length = l₂.length →
        (∀ w ∈ l₂, w.length = j ∧ isLyndon w = true) →
        (∀ w ∈ l₂, lexLt u w = true) → u.length = j →
        (List.zipWith (fun c w =>
          if h : isLyndon w = true then c * (lyndonTree w h).eval u else 0) l₁ l₂).sum = 0 := by
      intro l₁ l₂ u hl hv hlt hu
      induction l₁ generalizing l₂ with
      | nil => cases l₂ <;> rfl
      | cons c cs' ihl =>
        cases l₂ with
        | nil => simp at hl
        | cons w ws' =>
          simp only [List.zipWith_cons_cons, List.sum_cons]
          have hwv := hv w (List.mem_cons_self ..)
          have htri := lyndonTree_triangular w hwv.2
          have h0 : (lyndonTree w hwv.2).eval u = 0 :=
            htri.2 u (by omega) (hlt w (List.mem_cons_self ..))
          simp only [hwv.2, dite_true, h0, Int.mul_zero, Int.zero_add]
          exact ihl ws' (by simpa using hl)
            (fun y hy => hv y (List.mem_cons_of_mem _ hy))
            (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
    -- Split `ws` and `cs` at `idx`: `ws = ws.take idx ++ wmin :: ws.drop (idx + 1)`
    have hws_split : ws = ws.take idx ++ wmin :: ws.drop (idx + 1) :=
      list_split_at ws idx hidx
    have hidx_cs : idx < cs.length := by omega
    have hcs_split : cs = cs.take idx ++ cs[idx]'hidx_cs :: cs.drop (idx + 1) :=
      list_split_at cs idx hidx_cs
    have htake_len : (cs.take idx).length = (ws.take idx).length := by simp; omega
    have hdrop_len : (cs.drop (idx + 1)).length = (ws.drop (idx + 1)).length := by simp; omega
    have hzip_append : ∀ (a₁ a₂ : List Int) (b₁ b₂ : List (Word q)) (f : Int → Word q → Int),
        a₁.length = b₁.length →
        (List.zipWith f (a₁ ++ a₂) (b₁ ++ b₂)).sum =
          (List.zipWith f a₁ b₁).sum + (List.zipWith f a₂ b₂).sum := by
      intro a₁ a₂ b₁ b₂ f hl
      induction a₁ generalizing b₁ with
      | nil => cases b₁ with | nil => simp | cons _ _ => simp at hl
      | cons x xs ihz =>
        cases b₁ with
        | nil => simp at hl
        | cons y ys =>
          simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons]
          rw [ihz ys (by simpa using hl), Int.add_assoc]
    -- Every element in `ws.take idx` and `ws.drop (idx + 1)` is strictly greater than `wmin`.
    have hlt_take : ∀ w ∈ ws.take idx, lexLt wmin w = true := by
      intro w hw
      rcases List.getElem_of_mem hw with ⟨k, hk, rfl⟩
      have hk_ws : k < ws.length := by simp at hk; omega
      have hget : (ws.take idx)[k]'hk = ws[k]'hk_ws := List.getElem_take
      rw [hget]
      exact hmin k hk_ws (by simp at hk; omega)
    have hlt_drop : ∀ w ∈ ws.drop (idx + 1), lexLt wmin w = true := by
      intro w hw
      rcases List.getElem_of_mem hw with ⟨k, hk, rfl⟩
      have hk_ws : idx + 1 + k < ws.length := by simp at hk; omega
      have hget : (ws.drop (idx + 1))[k]'hk = ws[idx + 1 + k]'hk_ws := List.getElem_drop
      rw [hget]
      exact hmin (idx + 1 + k) hk_ws (by omega)
    -- Evaluate hzero at wmin: gives cs[idx] = 0!
    have hcmin_zero : cs[idx]'hidx_cs = 0 := by
      have hz := hzero wmin
      rw [hcs_split, hws_split, hzip_append _ _ _ _ _ htake_len] at hz
      simp only [List.zipWith_cons_cons, List.sum_cons] at hz
      have h1 := hzip_eval (cs.take idx) (ws.take idx) wmin htake_len
        (fun w hw => hvalid w (List.mem_of_mem_take hw)) hlt_take hwmin_valid.1
      have h2 := hzip_eval (cs.drop (idx + 1)) (ws.drop (idx + 1)) wmin hdrop_len
        (fun w hw => hvalid w (List.mem_of_mem_drop hw)) hlt_drop hwmin_valid.1
      have htri := lyndonTree_triangular wmin hwmin_valid.2
      rw [h1, h2] at hz
      simp only [hwmin_valid.2, dite_true, htri.1, Int.mul_one, Int.zero_add, Int.add_zero] at hz
      exact hz
    -- Now drop idx from ws and cs and apply IH!
    let ws' := ws.take idx ++ ws.drop (idx + 1)
    let cs' := cs.take idx ++ cs.drop (idx + 1)
    have hws'_len : ws'.length = n := by
      simp only [ws', List.length_append, List.length_take, List.length_drop]
      omega
    have hcs'_len : cs'.length = ws'.length := by
      simp only [cs', ws', List.length_append, List.length_take, List.length_drop]
      omega
    have hnd' : ws'.Nodup := by
      rw [hws_split] at hnd
      have h1 := List.nodup_append.mp hnd
      rw [List.nodup_cons] at h1
      rw [List.nodup_append]
      exact ⟨h1.1, h1.2.1.2, fun x hx y hy => h1.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩
    have hvalid' : ∀ w ∈ ws', w.length = j ∧ isLyndon w = true := by
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact hvalid w (List.mem_of_mem_take h)
      · exact hvalid w (List.mem_of_mem_drop h)
    have hzero' : ∀ u : Word q,
        (List.zipWith (fun c w =>
          if h : isLyndon w = true then c * (lyndonTree w h).eval u else 0) cs' ws').sum = 0 := by
      intro u
      have hz := hzero u
      rw [hcs_split, hws_split, hzip_append _ _ _ _ _ htake_len] at hz
      simp only [List.zipWith_cons_cons, List.sum_cons, hcmin_zero, Int.zero_mul,
        dite_eq_ite, ite_self, Int.zero_add] at hz
      rw [hzip_append _ _ _ _ _ htake_len]
      exact hz
    have ih_res := ih ws' hws'_len hnd' hvalid' cs' (by omega) hzero'
    intro c hc
    rw [hcs_split] at hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact ih_res c (List.mem_append_left _ h1)
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact hcmin_zero
      · exact ih_res c (List.mem_append_right _ h3)

/-- The list of standard Lyndon bracket series for degree `j`. -/
def lyndonSeriesList (q j : Nat) : List (Series q) :=
  (lyndonWords q j).map (fun w =>
    if h : isLyndon w = true then (lyndonTree w h).eval else Series.zero)

theorem lyndonSeriesList_length (q j : Nat) :
    (lyndonSeriesList q j).length = (lyndonWords q j).length :=
  List.length_map ..

theorem linComb_eq_zipWith_sum {q : Nat} (cs : List Int) (fs : List (Series q)) (u : Word q) :
    linComb cs fs u = (List.zipWith (fun c f => c * f u) cs fs).sum := by
  induction cs generalizing fs with
  | nil => cases fs <;> rfl
  | cons c cs' ih =>
    cases fs with
    | nil => rfl
    | cons f fs' =>
      simp only [linComb, Series.add, Series.smul, List.zipWith_cons_cons, List.sum_cons, ih fs']

theorem zLinIndep_lyndonSeriesList (q j : Nat) : ZLinIndep (lyndonSeriesList q j) := by
  intro cs hlen hzero
  rw [lyndonSeriesList_length] at hlen
  apply zLinIndep_lyndon_aux j (lyndonWords q j) (nodup_lyndonWords q j)
    (fun w hw => mem_lyndonWords hw) cs hlen
  intro u
  have hz := hzero u
  rw [linComb_eq_zipWith_sum] at hz
  have hzip_gen : ∀ (cs' : List Int) (ws' : List (Word q)),
      List.zipWith (fun c f => c * f u) cs'
        (ws'.map (fun w => if h : isLyndon w = true then (lyndonTree w h).eval else Series.zero)) =
      List.zipWith (fun c w =>
        if h : isLyndon w = true then c * (lyndonTree w h).eval u else 0) cs' ws' := by
    intro cs' ws'
    induction cs' generalizing ws' with
    | nil => rfl
    | cons c cs'' ih =>
      cases ws' with
      | nil => rfl
      | cons w ws'' =>
        simp only [List.map_cons, List.zipWith_cons_cons]
        congr 1
        · split <;> simp [Series.zero]
        · exact ih ws''
  have hzip := hzip_gen cs (lyndonWords q j)
  rw [← hzip]
  exact hz

/-! ### 6. Jacobi Identity & Left-Normed Spanning of Free Lie Polynomials -/

theorem Series.comm_jacobi {q : Nat} (x y z : Series q) :
    Series.comm x (Series.comm y z) =
      Series.sub (Series.comm (Series.comm x y) z) (Series.comm (Series.comm x z) y) := by
  simp only [Series.comm, Series.mul_sub, Series.sub_mul, Series.mul_assoc]
  funext u
  simp only [Series.sub]
  omega

/-- All left-normed bracket tuples `(a₁, a₂, bs)` of degree `j` (for `j ≥ 2`, `|bs| = j - 2`). -/
def allLeftNormedTuples (q j : Nat) : List (Fin q × Fin q × List (Fin q)) :=
  (finList q).flatMap (fun a₁ =>
    (finList q).flatMap (fun a₂ =>
      (allWords q (j - 2)).map (fun bs => (a₁, a₂, bs))))

def allLeftNormedSeries (q j : Nat) : List (Series q) :=
  (allLeftNormedTuples q j).map (fun t => leftNormed t.1 t.2.1 t.2.2)

theorem mem_allWords_of_length {q : Nat} :
    ∀ {k : Nat} (u : Word q), u.length = k → u ∈ allWords q k
  | 0, [], _ => by simp [allWords]
  | 0, _ :: _, h => by simp at h
  | k + 1, [], h => by simp at h
  | k + 1, a :: u, h => by
    simp only [allWords, List.mem_flatMap, List.mem_map]
    exact ⟨a, mem_finList a, u, mem_allWords_of_length u (by simpa using h), rfl⟩

theorem mem_allLeftNormedSeries {q j : Nat} (hj : 2 ≤ j)
    (a₁ a₂ : Fin q) (bs : List (Fin q)) (hbs : bs.length + 2 = j) :
    leftNormed a₁ a₂ bs ∈ allLeftNormedSeries q j := by
  simp only [allLeftNormedSeries, allLeftNormedTuples, List.mem_map, List.mem_flatMap]
  refine ⟨(a₁, a₂, bs), ⟨a₁, mem_finList a₁, a₂, mem_finList a₂, bs,
    mem_allWords_of_length bs (by omega), rfl⟩, rfl⟩

theorem leftNormed_comm_letter {q : Nat} (a₁ a₂ b : Fin q) (bs : List (Fin q)) :
    Series.comm (leftNormed a₁ a₂ bs) (Series.letter b) =
      leftNormed a₁ a₂ (bs ++ [b]) := by
  have haux : ∀ (acc : Series q) (l : List (Fin q)),
      Series.comm (leftNormedAux acc l) (Series.letter b) =
        leftNormedAux acc (l ++ [b]) := by
    intro acc l
    induction l generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.cons_append, leftNormedAux]
      exact ih (Series.comm acc (Series.letter x))
  exact haux (Series.comm (Series.letter a₁) (Series.letter a₂)) bs

theorem comm_inQSpan_leftNormed_right {q : Nat} (t₂ : LieTree q) :
    ∀ (d₁ : Nat) (x : Series q),
      (d₁ = 1 ∧ ∃ a : Fin q, x = Series.letter a) ∨
      (2 ≤ d₁ ∧ InQSpan x (allLeftNormedSeries q d₁)) →
      InQSpan (Series.comm x t₂.eval) (allLeftNormedSeries q (d₁ + t₂.size)) := by
  induction t₂ with
  | leaf b =>
    intro d₁ x hx
    simp only [LieTree.eval, LieTree.size]
    rcases hx with ⟨rfl, a, rfl⟩ | ⟨hd₁, hspan⟩
    · exact inQSpan_of_mem (mem_allLeftNormedSeries (by omega) a b [] rfl)
    · rcases hspan with ⟨d, cs, hd, hlen, heq⟩
      -- Show `d * [x, b] = linComb cs (S.map ([·, b]))` and every `[λ, b]` is in `allLeftNormedSeries q (d₁ + 1)`!
      have hcomm_comb : ∀ (cs' : List Int) (fs' : List (Series q)),
          cs'.length = fs'.length →
          (∀ f ∈ fs', ∃ a₁ a₂ bs, bs.length + 2 = d₁ ∧ f = leftNormed a₁ a₂ bs) →
          InQSpan (Series.comm (linComb cs' fs') (Series.letter b))
            (allLeftNormedSeries q (d₁ + 1)) := by
        intro cs' fs'
        induction cs' generalizing fs' with
        | nil =>
          intro _ _
          have h0 : Series.comm (linComb [] fs') (Series.letter b) = Series.zero := by
            simp only [linComb, Series.comm, Series.zero_mul, Series.mul_zero]
            funext u; simp [Series.sub, Series.zero]
          rw [h0]
          exact inQSpan_zero _
        | cons c cs'' ihc =>
          intro hl hmem
          cases fs' with
          | nil => simp at hl
          | cons f fs'' =>
            simp only [linComb]
            have hlin : Series.comm (Series.add (Series.smul c f) (linComb cs'' fs'')) (Series.letter b) =
                Series.add (Series.smul c (Series.comm f (Series.letter b)))
                           (Series.comm (linComb cs'' fs'') (Series.letter b)) := by
              simp only [Series.comm, Series.add_mul, Series.mul_add, Series.smul_mul, Series.mul_smul]
              funext u; simp only [Series.sub, Series.add, Series.smul, Int.mul_sub]; omega
            rw [hlin]
            apply inQSpan_add
            · rcases hmem f (List.mem_cons_self ..) with ⟨a₁, a₂, bs, hbs, rfl⟩
              rw [leftNormed_comm_letter]
              have hmem_ln : leftNormed a₁ a₂ (bs ++ [b]) ∈ allLeftNormedSeries q (d₁ + 1) :=
                mem_allLeftNormedSeries (by omega) a₁ a₂ (bs ++ [b]) (by simp; omega)
              rcases inQSpan_of_mem hmem_ln with ⟨d', ds', hd', hld', heqd'⟩
              refine ⟨d', ds'.map (c * ·), hd', by simp [hld'], fun u => ?_⟩
              rw [← linComb_smul c ds' _]
              simp only [Series.smul]
              rw [← heqd' u, ← Int.mul_assoc, Int.mul_comm d' c, Int.mul_assoc]
            · exact ihc fs'' (by simpa using hl) (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
      have hmem_all : ∀ f ∈ allLeftNormedSeries q d₁,
          ∃ a₁ a₂ bs, bs.length + 2 = d₁ ∧ f = leftNormed a₁ a₂ bs := by
        intro f hf
        simp only [allLeftNormedSeries, allLeftNormedTuples, List.mem_map, List.mem_flatMap] at hf
        rcases hf with ⟨t, ⟨a₁, _, a₂, _, bs, hbs, rfl⟩, rfl⟩
        exact ⟨a₁, a₂, bs, by have := length_of_mem_allWords hbs; omega, rfl⟩
      have hstep := hcomm_comb cs (allLeftNormedSeries q d₁) hlen hmem_all
      have hdx : Series.smul d x = linComb cs (allLeftNormedSeries q d₁) := by
        funext u; exact heq u
      rw [← hdx, Series.comm_smul_left] at hstep
      rcases hstep with ⟨d', ds', hd', hld', heqd'⟩
      refine ⟨d' * d, ds', Int.mul_ne_zero hd' hd, hld', fun u => ?_⟩
      have h := heqd' u
      simp only [Series.smul] at h
      rw [Int.mul_assoc, h]
  | node r₁ r₂ ih₁ ih₂ =>
    intro d₁ x hx
    simp only [LieTree.eval, LieTree.size]
    rw [Series.comm_jacobi]
    have h1 := ih₁ d₁ x hx
    have h1_ge : 2 ≤ d₁ + r₁.size := by
      have : 1 ≤ r₁.size := LieTree.size_pos r₁
      rcases hx with ⟨rfl, _⟩ | ⟨hd₁, _⟩ <;> omega
    have hA := ih₂ (d₁ + r₁.size) (Series.comm x r₁.eval) (Or.inr ⟨h1_ge, h1⟩)
    have h2 := ih₂ d₁ x hx
    have h2_ge : 2 ≤ d₁ + r₂.size := by
      have : 1 ≤ r₂.size := LieTree.size_pos r₂
      rcases hx with ⟨rfl, _⟩ | ⟨hd₁, _⟩ <;> omega
    have hB := ih₁ (d₁ + r₂.size) (Series.comm x r₂.eval) (Or.inr ⟨h2_ge, h2⟩)
    have hszA : d₁ + r₁.size + r₂.size = d₁ + (r₁.size + r₂.size) := by omega
    have hszB : d₁ + r₂.size + r₁.size = d₁ + (r₁.size + r₂.size) := by omega
    rw [hszA] at hA
    rw [hszB] at hB
    exact inQSpan_sub hA hB

theorem lieTree_inQSpan_leftNormed {q : Nat} :
    ∀ (t : LieTree q), 2 ≤ t.size → InQSpan t.eval (allLeftNormedSeries q t.size)
  | .leaf _, h => by simp [LieTree.size] at h
  | .node l r, _ => by
    simp only [LieTree.eval, LieTree.size]
    cases l with
    | leaf a =>
      exact comm_inQSpan_leftNormed_right r 1 (Series.letter a) (Or.inl ⟨rfl, a, rfl⟩)
    | node l₁ l₂ =>
      have hl_ge : 2 ≤ (LieTree.node l₁ l₂).size := by
        have h1 : 1 ≤ l₁.size := LieTree.size_pos l₁
        have h2 : 1 ≤ l₂.size := LieTree.size_pos l₂
        simp [LieTree.size]; omega
      exact comm_inQSpan_leftNormed_right r (LieTree.node l₁ l₂).size (LieTree.node l₁ l₂).eval
        (Or.inr ⟨hl_ge, lieTree_inQSpan_leftNormed (LieTree.node l₁ l₂) hl_ge⟩)

/-! ### 7. Greedy Basis Extraction & Steinitz Exchange Lemma -/

theorem zLinIndep_cons {q : Nat} {x : Series q} {S : List (Series q)}
    (hS : ZLinIndep S) (hnot : ¬ InQSpan x S) : ZLinIndep (x :: S) := by
  intro cs hlen hzero
  cases cs with
  | nil => simp at hlen
  | cons c cs' =>
    by_cases hc : c = 0
    · subst hc
      have hzero' : ∀ u, linComb cs' S u = 0 := by
        intro u
        have h := hzero u
        simp only [linComb, Series.add, Series.smul, Int.zero_mul, Int.zero_add] at h
        exact h
      have hcs' := hS cs' (by simpa using hlen) hzero'
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact hcs' y hy'
    · exfalso
      apply hnot
      refine ⟨-c, cs', by omega, by simpa using hlen, fun u => ?_⟩
      have h := hzero u
      simp only [linComb, Series.add, Series.smul] at h
      have : (-c) * x u = -(c * x u) := Int.neg_mul c (x u)
      omega

/-- Classical greedy extraction of a `Z`-linearly independent subset `B ⊆ R`
    whose `Q`-span contains every element of `R`. -/
theorem exists_max_zLinIndep_sublist {α : Type} {q : Nat} (eval : α → Series q) :
    ∀ (R : List α),
      ∃ B : List α,
        (∀ x ∈ B, x ∈ R) ∧
        ZLinIndep (B.map eval) ∧
        (∀ x ∈ R, InQSpan (eval x) (B.map eval))
  | [] => by
    refine ⟨[], ?_, ?_, ?_⟩
    · intro _ h; cases h
    · intro cs hlen _ c hc
      cases cs with
      | nil => cases hc
      | cons _ _ => simp at hlen
    · intro _ h; cases h
  | r :: rs => by
    rcases exists_max_zLinIndep_sublist eval rs with ⟨B, hsub, hind, hspan⟩
    by_cases h : InQSpan (eval r) (B.map eval)
    · refine ⟨B, fun x hx => List.mem_cons_of_mem _ (hsub x hx), hind, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h
      · exact hspan x hx'
    · refine ⟨r :: B, fun x hx => ?_, zLinIndep_cons hind h, fun x hx => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hsub x hx')
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact inQSpan_of_mem (List.mem_cons_self ..)
        · exact inQSpan_cons_of_mem (hspan x hx')

/-- Steinitz Exchange Lemma (integer-cleared `Q`-span version):
    If `A ++ I` is `Z`-linearly independent and every `x ∈ I` lies in `InQSpan (A ++ B)`,
    then `I.length ≤ B.length`. -/
theorem steinitz_exchange_aux {q : Nat} :
    ∀ (I A B : List (Series q)),
      ZLinIndep (A ++ I) →
      (∀ x ∈ I, InQSpan x (A ++ B)) →
      I.length ≤ B.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: I', A, B, hind, hspan => by
    rcases hspan x (List.mem_cons_self ..) with ⟨d, cs, hd, hlen, heq⟩
    rw [List.length_append] at hlen
    let csA := cs.take A.length
    let csB := cs.drop A.length
    have hcsA_len : csA.length = A.length := by simp [csA]; omega
    have hcsB_len : csB.length = B.length := by simp [csB]; omega
    have hcs_cat : cs = csA ++ csB := (List.take_append_drop A.length cs).symm
    -- Some entry of csB must be nonzero, otherwise `d*x - linComb csA A = 0` violates `ZLinIndep (A ++ x :: I')`!
    have hex_nz : ∃ k : Nat, ∃ hk : k < csB.length, csB[k]'hk ≠ 0 := by
      apply Classical.byContradiction
      intro hall
      have hBzero : ∀ c ∈ csB, c = 0 := by
        intro c hc
        rcases List.getElem_of_mem hc with ⟨k, hk, rfl⟩
        apply Classical.byContradiction
        intro hne
        exact hall ⟨k, hk, hne⟩
      have hlin_zero : ∀ (l : List Int) (fs : List (Series q)) (u : Word q),
          (∀ c ∈ l, c = 0) → linComb l fs u = 0 := by
        intro l fs u hz
        induction l generalizing fs with
        | nil => cases fs <;> rfl
        | cons c cs' ih =>
          cases fs with
          | nil => rfl
          | cons f fs' =>
            simp only [linComb, Series.add, Series.smul, hz c (List.mem_cons_self ..),
              Int.zero_mul, Int.zero_add]
            exact ih fs' (fun y hy => hz y (List.mem_cons_of_mem _ hy))
      have hlinB_zero : ∀ u, linComb csB B u = 0 := fun u => hlin_zero csB B u hBzero
      -- Build witness vector `csA.map (- ·) ++ d :: replicate I'.length 0` for `A ++ x :: I'`!
      let wcs := csA.map (- ·) ++ (d :: List.replicate I'.length 0)
      have hwcs_len : wcs.length = (A ++ x :: I').length := by
        simp [wcs, hcsA_len]
      have hwcs_zero : ∀ u, linComb wcs (A ++ x :: I') u = 0 := by
        intro u
        rw [linComb_append (csA.map (- ·)) (d :: List.replicate I'.length 0) A (x :: I') (by simp [hcsA_len])]
        simp only [linComb, Series.add, Series.smul, linComb_zeros, Series.zero, Int.add_zero]
        have hneg : linComb (csA.map (- ·)) A u = - linComb csA A u := by
          have := linComb_smul (-1 : Int) csA A
          have hmap : csA.map (fun c => (-1 : Int) * c) = csA.map (- ·) := by
            congr 1; funext c; simp
          rw [hmap] at this
          have hu := congrFun this u
          simp only [Series.smul] at hu
          omega
        rw [hneg]
        have hequ := heq u
        rw [hcs_cat, linComb_append csA csB A B hcsA_len] at hequ
        simp only [Series.add, hlinB_zero u, Int.add_zero] at hequ
        omega
      have hd_zero := hind wcs hwcs_len hwcs_zero d
        (List.mem_append_right _ (List.mem_cons_self ..))
      exact hd hd_zero
    rcases hex_nz with ⟨k, hk_csB, hck_ne⟩
    have hk_B : k < B.length := by omega
    let bk := B[k]'hk_B
    let B' := B.take k ++ B.drop (k + 1)
    have hB_split : B = B.take k ++ bk :: B.drop (k + 1) := list_split_at B k hk_B
    have hcsB_split : csB = csB.take k ++ csB[k]'hk_csB :: csB.drop (k + 1) :=
      list_split_at csB k hk_csB
    -- Show `bk ∈ InQSpan ((A ++ [x]) ++ B')`!
    have hbk_span : InQSpan bk ((A ++ [x]) ++ B') := by
      let coeffA := csA.map (- ·)
      let coeffB1 := (csB.take k).map (- ·)
      let coeffB2 := (csB.drop (k + 1)).map (- ·)
      refine ⟨csB[k]'hk_csB, (coeffA ++ [d]) ++ (coeffB1 ++ coeffB2), hck_ne, ?_, fun u => ?_⟩
      · simp [coeffA, coeffB1, coeffB2, B', hcsA_len, hcsB_len]
      · have hlen1 : (coeffA ++ [d]).length = (A ++ [x]).length := by simp [coeffA, hcsA_len]
        have hlenB1 : coeffB1.length = (B.take k).length := by simp [coeffB1, hcsB_len]
        rw [linComb_append _ _ (A ++ [x]) B' hlen1]
        rw [linComb_append coeffA [d] A [x] (by simp [coeffA, hcsA_len])]
        rw [linComb_append coeffB1 coeffB2 (B.take k) (B.drop (k + 1)) hlenB1]
        have hneg_map : ∀ (l : List Int) (fs : List (Series q)) (u : Word q),
            linComb (l.map (- ·)) fs u = - linComb l fs u := by
          intro l fs u
          have := linComb_smul (-1 : Int) l fs
          have hmap : l.map (fun c => (-1 : Int) * c) = l.map (- ·) := by
            congr 1; funext c; simp
          rw [hmap] at this
          have hu := congrFun this u
          simp only [Series.smul] at hu
          omega
        simp only [Series.add, linComb, Series.smul, Series.zero, Int.add_zero]
        rw [hneg_map csA A u, hneg_map (csB.take k) (B.take k) u,
            hneg_map (csB.drop (k + 1)) (B.drop (k + 1)) u]
        have hequ := heq u
        rw [hcs_cat, linComb_append csA csB A B hcsA_len] at hequ
        rw [hcsB_split, hB_split, linComb_append (csB.take k) _ (B.take k) _ (by simp; omega)] at hequ
        simp only [linComb, Series.add, Series.smul] at hequ
        omega
    -- Every element of `A ++ B` is in `InQSpan ((A ++ [x]) ++ B')`!
    have hAB_span : ∀ y ∈ A ++ B, InQSpan y ((A ++ [x]) ++ B') := by
      intro y hy
      rcases List.mem_append.mp hy with hyA | hyB
      · exact inQSpan_of_mem (List.mem_append_left _ (List.mem_append_left _ hyA))
      · rw [hB_split] at hyB
        rcases List.mem_append.mp hyB with hy1 | hy2
        · exact inQSpan_of_mem (List.mem_append_right _ (List.mem_append_left _ hy1))
        · rcases List.mem_cons.mp hy2 with rfl | hy3
          · exact hbk_span
          · exact inQSpan_of_mem (List.mem_append_right _ (List.mem_append_right _ hy3))
    -- Apply IH to `(I', A ++ [x], B')`!
    have hind' : ZLinIndep ((A ++ [x]) ++ I') := by
      rw [List.append_assoc]; exact hind
    have hspan' : ∀ y ∈ I', InQSpan y ((A ++ [x]) ++ B') :=
      fun y hy => inQSpan_mono (hspan y (List.mem_cons_of_mem _ hy)) hAB_span
    have hrec := steinitz_exchange_aux I' (A ++ [x]) B' hind' hspan'
    have hB'_len : B'.length + 1 = B.length := by
      simp only [B', List.length_append, List.length_take, List.length_drop]
      omega
    simp only [List.length_cons]
    omega

theorem steinitz_exchange {q : Nat} (I S : List (Series q))
    (hind : ZLinIndep I) (hspan : ∀ x ∈ I, InQSpan x S) : I.length ≤ S.length :=
  steinitz_exchange_aux I [] S hind hspan

theorem zLinIndep_take {q : Nat} (n : Nat) (S : List (Series q))
    (hS : ZLinIndep S) : ZLinIndep (S.take n) := by
  intro cs hlen hzero
  let pad := List.replicate (S.length - (S.take n).length) (0 : Int)
  have hcat : S.take n ++ S.drop n = S := List.take_append_drop n S
  have hlen_pad : (cs ++ pad).length = S.length := by
    simp [pad, hlen, List.length_take]; omega
  have hzero_pad : ∀ u, linComb (cs ++ pad) S u = 0 := by
    intro u
    rw [← hcat, linComb_append cs pad (S.take n) (S.drop n) hlen]
    have hpad_len : S.length - (S.take n).length = (S.drop n).length := by
      simp [List.length_take, List.length_drop]; omega
    simp only [pad, hpad_len, linComb_zeros, Series.add, Series.zero, Int.add_zero]
    exact hzero u
  have hall := hS (cs ++ pad) hlen_pad hzero_pad
  exact fun c hc => hall c (List.mem_append_left _ hc)

/-! ### 8. Main Theorem of Node 3: Exact `L_q(j)` Left-Normed Basis -/

/-- **Free Lie Rank & Left-Normed Basis Theorem (Node 3)**:
    For every alphabet size `q : Nat` and every degree `j ≥ 2`, there exists a list `B`
    of left-normed bracket tuples `(a₁, a₂, bs)` such that:
    1. `B.length = (lyndonWords q j).length` (exact Witt/Lyndon count `L_q(j)`),
    2. every `(a₁, a₂, bs) ∈ B` has degree `bs.length + 2 = j`, and
    3. the left-normed Lie brackets `B.map (fun t => leftNormed t.1 t.2.1 t.2.2)` are
       `Z`-linearly independent. -/
theorem exists_leftNormed_basis (q j : Nat) (hj : 2 ≤ j) :
    ∃ B : List (Fin q × Fin q × List (Fin q)),
      B.length = (lyndonWords q j).length ∧
      (∀ t ∈ B, t.2.2.length + 2 = j) ∧
      ZLinIndep (B.map (fun t => leftNormed t.1 t.2.1 t.2.2)) := by
  let eval : Fin q × Fin q × List (Fin q) → Series q := fun t => leftNormed t.1 t.2.1 t.2.2
  rcases exists_max_zLinIndep_sublist eval (allLeftNormedTuples q j) with
    ⟨M, hMsub, hMind, hMspan⟩
  -- Every Lyndon bracket of degree j is in the Q-span of `M.map eval`!
  have hlyn_in_M : ∀ f ∈ lyndonSeriesList q j, InQSpan f (M.map eval) := by
    intro f hf
    simp only [lyndonSeriesList, List.mem_map] at hf
    rcases hf with ⟨w, hw, rfl⟩
    have hw_spec := mem_lyndonWords hw
    simp only [hw_spec.2, dite_true]
    have htree_sz : (lyndonTree w hw_spec.2).size = j := by
      rw [lyndonTree_size, hw_spec.1]
    have hin_all : InQSpan (lyndonTree w hw_spec.2).eval (allLeftNormedSeries q j) := by
      have htmp := lieTree_inQSpan_leftNormed (lyndonTree w hw_spec.2) (by omega)
      rw [htree_sz] at htmp
      exact htmp
    apply inQSpan_mono hin_all
    intro g hg
    simp only [allLeftNormedSeries, List.mem_map] at hg
    rcases hg with ⟨t, ht, rfl⟩
    exact hMspan t ht
  -- By Steinitz Exchange, `(lyndonWords q j).length ≤ M.length`!
  have hle : (lyndonWords q j).length ≤ M.length := by
    have hst := steinitz_exchange (lyndonSeriesList q j) (M.map eval)
      (zLinIndep_lyndonSeriesList q j) hlyn_in_M
    simpa [lyndonSeriesList_length] using hst
  -- Take the first `(lyndonWords q j).length` elements of `M`.
  let B := M.take (lyndonWords q j).length
  refine ⟨B, by simp [B, List.length_take]; omega, fun t ht => ?_, ?_⟩
  · have htM : t ∈ M := List.mem_of_mem_take ht
    have htAll := hMsub t htM
    simp only [allLeftNormedTuples, List.mem_flatMap, List.mem_map] at htAll
    rcases htAll with ⟨a₁, _, a₂, _, bs, hbs, rfl⟩
    have := length_of_mem_allWords hbs
    simp only
    omega
  · have hmap : B.map eval = (M.map eval).take (lyndonWords q j).length :=
      List.map_take
    rw [hmap]
    exact zLinIndep_take (lyndonWords q j).length (M.map eval) hMind

end UniversalKDeck
