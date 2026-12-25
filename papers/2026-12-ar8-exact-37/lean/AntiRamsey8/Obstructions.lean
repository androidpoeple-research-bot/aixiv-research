import AntiRamsey8.Basic

/-!
# Structural Obstructions and Incidence Bounds for `ar*(8)`

Pure-kernel `Init`-only proofs for rainbow-3-partition-free (RPF) colorings on `[8]`:
1. `r3_r4_forbid_law`: Any size-3 min-rep `a` and canonical size-4 min-rep `b`
   must satisfy `(a &&& b) ≠ 0 ∧ (a &&& (255 - b)) ≠ 0`.
2. `r3_intersecting`: Any two distinct-color size-3 min-reps must intersect.
3. `pair_confinement_law`: Any size-2 min-rep `p = u ||| v` forces `f u = f v`.
4. `card_s3`, `card_s4_canon`, `r3_forbids_five_r4`, `r4_forbidden_by_eight_r3`:
   Exact pure-kernel `decide` incidence counts on `[8]`.
5. `r3_r4_small_k_bound`: Algebraic bound `|R_4| ≤ 30` whenever `|R_3| ≥ 1`,
   giving `|R_3| + |R_4| ≤ 31` for `|R_3| = 1` and `≤ 35` for `1 ≤ |R_3| ≤ 5`.
6. `allowed_set_propagation_sound` & `allowed_set_propagation_contradiction`:
   Soundness of the allowed-set propagation rule used by the Rust branch-and-bound solver.
-/

namespace AntiRamsey8

/-- If `a` is a min-rep of size 3 and `b` is a min-rep of size 4, they cannot be disjoint. -/
private theorem r3_r4_not_disj (f : Nat → Nat) (hf : IsRPF f) (a b : Nat)
    (ha : IsMinRep f a) (hpa : popcount8 a = 3)
    (hb : IsMinRep f b) (hpb : popcount8 b = 4) :
    (a &&& b) ≠ 0 := by
  intro hab
  have hsum_or : popcount8 (a ||| b) = 7 := by
    rw [popcount8_or_of_disj a b hab, hpa, hpb]
  have hor_lt : (a ||| b) < 255 := by
    have hlt256 : (a ||| b) < 2 ^ 8 :=
      Nat.or_lt_two_pow (n := 8) (by have := ha.1.2; omega) (by have := hb.1.2; omega)
    apply Nat.lt_of_le_of_ne (by omega)
    intro heq
    have : popcount8 255 = 8 := by decide
    rw [heq] at hsum_or
    omega
  have hor_eq : (a ||| b) = a + b := or_eq_add_of_and_zero a b hab
  let x := 255 - a - b
  have hpart : IsThreePartition a b x :=
    three_partition_of_disj a b ha.1 hb.1 hab (by omega)
  have ⟨_, hpc_sum⟩ := three_partition_sum a b x hpart
  have hpx : popcount8 x = 1 := by omega
  have hx_prop : IsProper8 x := ⟨hpart.2.2.1, by have := ha.1.1; have := hb.1.1; omega⟩
  -- Distinctness of the singleton color `f x` from `f a` (size 3) and `f b` (size 4),
  -- and of `f a` from `f b`, yielding a rainbow 3-partition `(a, b, x)`.
  have hne_ab : f a ≠ f b := by
    intro heq
    have := hb.2 a ha.1 heq
    omega
  have hne_ax : f a ≠ f x := by
    intro heq
    have := ha.2 x hx_prop heq.symm
    omega
  have hne_bx : f b ≠ f x := by
    intro heq
    have := hb.2 x hx_prop heq.symm
    omega
  rcases hf.no_rainbow_3 a b x hpart with h | h | h
  · exact hne_ab h
  · exact hne_ax h
  · exact hne_bx h

/-- **R3–R4 Forbid Law**: For any RPF coloring `f`, every size-3 min-rep `a` and every
    canonical size-4 min-rep `b` (`b < 128`) satisfy `(a &&& b) ≠ 0 ∧ (a &&& (255 - b)) ≠ 0`. -/
theorem r3_r4_forbid_law (f : Nat → Nat) (hf : IsRPF f) (a b : Nat)
    (ha : IsMinRep f a) (hpa : popcount8 a = 3)
    (hb : IsMinRep f b) (hpb : popcount8 b = 4) (_hb_canon : b < 128) :
    (a &&& b) ≠ 0 ∧ (a &&& (255 - b)) ≠ 0 := by
  refine ⟨r3_r4_not_disj f hf a b ha hpa hb hpb, ?_⟩
  have hbc_prop : IsProper8 (255 - b) := by
    have ⟨hb1, hb2⟩ := hb.1
    exact ⟨by omega, by omega⟩
  have hbc_col : f (255 - b) = f b := hf.compl_eq b hb.1
  have hbc_min : IsMinRep f (255 - b) := by
    refine ⟨hbc_prop, ?_⟩
    intro t ht hft
    rw [hbc_col] at hft
    have := hb.2 t ht hft
    rw [popcount8_compl b (by have := hb.1.2; omega), hpb]
    omega
  have hbc_pc : popcount8 (255 - b) = 4 := by
    rw [popcount8_compl b (by have := hb.1.2; omega), hpb]
  exact r3_r4_not_disj f hf a (255 - b) ha hpa hbc_min hbc_pc

/-- **R3 Intersecting Law**: Any two distinct-color size-3 min-reps must intersect. -/
theorem r3_intersecting (f : Nat → Nat) (hf : IsRPF f) (a b : Nat)
    (ha : IsMinRep f a) (hpa : popcount8 a = 3)
    (hb : IsMinRep f b) (hpb : popcount8 b = 3)
    (hneq : f a ≠ f b) :
    (a &&& b) ≠ 0 := by
  intro hab
  have hsum_or : popcount8 (a ||| b) = 6 := by
    rw [popcount8_or_of_disj a b hab, hpa, hpb]
  have hor_lt : (a ||| b) < 255 := by
    have hlt256 : (a ||| b) < 2 ^ 8 :=
      Nat.or_lt_two_pow (n := 8) (by have := ha.1.2; omega) (by have := hb.1.2; omega)
    apply Nat.lt_of_le_of_ne (by omega)
    intro heq
    have : popcount8 255 = 8 := by decide
    rw [heq] at hsum_or
    omega
  have hor_eq : (a ||| b) = a + b := or_eq_add_of_and_zero a b hab
  let x := 255 - a - b
  have hpart : IsThreePartition a b x :=
    three_partition_of_disj a b ha.1 hb.1 hab (by omega)
  have ⟨_, hpc_sum⟩ := three_partition_sum a b x hpart
  have hpx : popcount8 x = 2 := by omega
  have hx_prop : IsProper8 x := ⟨hpart.2.2.1, by have := ha.1.1; have := hb.1.1; omega⟩
  rcases hf.no_rainbow_3 a b x hpart with h | h | h
  · exact hneq h
  · have := ha.2 x hx_prop h.symm; omega
  · have := hb.2 x hx_prop h.symm; omega

/-- **Pair-Confinement Law**: Any size-2 min-rep `p = u ||| v` decomposed into two disjoint
    singletons `u, v` forces `f u = f v`. -/
theorem pair_confinement_law (f : Nat → Nat) (hf : IsRPF f) (u v : Nat)
    (hu : IsProper8 u) (hv : IsProper8 v)
    (hpu : popcount8 u = 1) (hpv : popcount8 v = 1)
    (huv : (u &&& v) = 0)
    (hmin : IsMinRep f (u ||| v)) :
    f u = f v := by
  have hor_eq : (u ||| v) = u + v := or_eq_add_of_and_zero u v huv
  have hlt : u + v < 255 := by
    have := hmin.1.2; omega
  have hpart : IsThreePartition u v (255 - u - v) :=
    three_partition_of_disj u v hu hv huv hlt
  have hcompl_eq : f (255 - u - v) = f (u ||| v) := by
    have hsub : 255 - u - v = 255 - (u ||| v) := by omega
    rw [hsub]
    exact hf.compl_eq (u ||| v) hmin.1
  have hpp : popcount8 (u ||| v) = 2 := by
    rw [popcount8_or_of_disj u v huv, hpu, hpv]
  rcases hf.no_rainbow_3 u v (255 - u - v) hpart with h | h | h
  · exact h
  · rw [hcompl_eq] at h
    have := hmin.2 u hu h
    omega
  · rw [hcompl_eq] at h
    have := hmin.2 v hv h
    omega

/-- All 3-element subsets of `[8]`. -/
def s3List : List Nat :=
  (List.range 256).filter (fun s => popcount8 s == 3)

/-- All canonical 4-element subsets of `[8]` (`s < 128`). -/
def s4CanonList : List Nat :=
  (List.range 128).filter (fun s => popcount8 s == 4)

/-- Exact count `|S_3| = C(8, 3) = 56`. -/
theorem card_s3 : s3List.length = 56 := by decide

/-- Exact count `|S_4^canon| = C(8, 4) / 2 = 35`. -/
theorem card_s4_canon : s4CanonList.length = 35 := by decide

/-- Exact incidence predicate: 3-set `a` forbids canonical 4-set `b`. -/
def forbids34 (a b : Nat) : Bool :=
  (a &&& b) == 0 || (a &&& (255 - b)) == 0

/-- Every `a ∈ S_3` forbids **exactly 5** canonical 4-sets `b ∈ S_4^canon`. -/
theorem r3_forbids_five_r4 :
    s3List.all (fun a => (s4CanonList.filter (forbids34 a)).length == 5) = true := by
  decide

/-- Every canonical `b ∈ S_4^canon` is forbidden by **exactly 8** 3-sets `a ∈ S_3`. -/
theorem r4_forbidden_by_eight_r3 :
    s4CanonList.all (fun b => (s3List.filter (fun a => forbids34 a b)).length == 8) = true := by
  decide

/-- Pure-kernel helper: filtering a list splits its length additively. -/
private theorem length_filter_add_not {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter]
    cases hp : p x <;> simp [List.length] <;> omega

/-- Pure-kernel helper: `Nodup` sublist length bound. -/
private theorem length_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α]
    (xs ys : List α) (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hx_not_in : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_in_ys : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := by
      intro z hz
      have hz_in_ys : z ∈ ys := hsub z (List.mem_cons_of_mem x hz)
      have hz_ne_x : z ≠ x := fun heq => hx_not_in (heq ▸ hz)
      exact List.mem_erase_of_ne hz_ne_x |>.mpr hz_in_ys
    have hlen : xs.length ≤ (ys.erase x).length := ih (ys.erase x) hnd' hsub'
    have herase : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hx_in_ys
    have hpos : 0 < ys.length := List.length_pos_of_mem hx_in_ys
    simp only [List.length_cons]
    omega

/-- **Small-`k` R3–R4 Bound**: Whenever `R3 ⊆ S_3` is non-empty and `R4 ⊆ S_4^canon`
    is a duplicate-free list of canonical 4-sets allowed by every `a ∈ R3`,
    we have `|R4| ≤ 30` (hence `|R3| + |R4| ≤ 31` for `|R3| = 1`, and
    `|R3| + |R4| ≤ 35` for all `1 ≤ |R3| ≤ 5`). -/
theorem r3_r4_small_k_bound (R3 R4 : List Nat)
    (hR3_ne : R3 ≠ [])
    (hR3_sub : ∀ a ∈ R3, a ∈ s3List)
    (hR4_nd : R4.Nodup)
    (hR4_sub : ∀ b ∈ R4, b ∈ s4CanonList)
    (hcompat : ∀ a ∈ R3, ∀ b ∈ R4, forbids34 a b = false) :
    R4.length ≤ 30 ∧ (R3.length = 1 → R3.length + R4.length ≤ 31) ∧
    (R3.length ≤ 5 → R3.length + R4.length ≤ 35) := by
  cases R3 with
  | nil => exact absurd rfl hR3_ne
  | cons a rest =>
    have ha : a ∈ s3List := hR3_sub a (List.mem_cons_self ..)
    have hforb5 : (s4CanonList.filter (forbids34 a)).length = 5 := by
      have hall := List.all_eq_true.mp r3_forbids_five_r4 a ha
      simpa using hall
    have hsplit := length_filter_add_not (forbids34 a) s4CanonList
    have hallow_len : (s4CanonList.filter (fun b => !forbids34 a b)).length = 30 := by
      rw [hforb5, card_s4_canon] at hsplit
      omega
    have hsub_allow : ∀ b ∈ R4, b ∈ s4CanonList.filter (fun b => !forbids34 a b) := by
      intro b hb
      rw [List.mem_filter]
      refine ⟨hR4_sub b hb, ?_⟩
      simp [hcompat a (List.mem_cons_self ..) b hb]
    have hle : R4.length ≤ 30 := by
      calc R4.length ≤ (s4CanonList.filter (fun b => !forbids34 a b)).length :=
            length_le_of_nodup_subset R4 _ hR4_nd hsub_allow
        _ = 30 := hallow_len
    exact ⟨hle, by omega, by omega⟩

/-- **Allowed-Set Propagation Soundness**:
    If `col_a ∈ ma`, `col_b ∈ mb`, `ma ∩ mb = ∅`, and `{col_a, col_b, col_c}` is not rainbow,
    then `col_c ∈ mc ∩ (ma ∪ mb)`. -/
theorem allowed_set_propagation_sound (ma mb mc : Nat → Prop) (ca cb cc : Nat)
    (ha : ma ca) (hb : mb cb) (hc : mc cc)
    (hdisj : ∀ x, ¬ (ma x ∧ mb x))
    (hnot_rainbow : ca = cb ∨ ca = cc ∨ cb = cc) :
    mc cc ∧ (ma cc ∨ mb cc) := by
  refine ⟨hc, ?_⟩
  rcases hnot_rainbow with hab | hac | hbc
  · exact False.elim (hdisj cb ⟨hab ▸ ha, hb⟩)
  · exact Or.inl (hac ▸ ha)
  · exact Or.inr (hbc ▸ hb)

/-- **Allowed-Set Propagation Contradiction Soundness**:
    If no color satisfies `mc x ∧ (ma x ∨ mb x)`, then no valid coloring realizes `(ca, cb, cc)`. -/
theorem allowed_set_propagation_contradiction (ma mb mc : Nat → Prop) (ca cb cc : Nat)
    (ha : ma ca) (hb : mb cb) (hc : mc cc)
    (hdisj : ∀ x, ¬ (ma x ∧ mb x))
    (hnot_rainbow : ca = cb ∨ ca = cc ∨ cb = cc)
    (hempty : ∀ x, ¬ (mc x ∧ (ma x ∨ mb x))) : False :=
  hempty cc (allowed_set_propagation_sound ma mb mc ca cb cc ha hb hc hdisj hnot_rainbow)

end AntiRamsey8
