import AbTerrace.QuotientObstruction

/-!
# Theorem 2: Sharp Cyclic Mod-12 Obstruction
Specializes the universal quadratic-lift identity to the cyclic group `Z_n` (`zmodGroup n hn`),
proving unconditionally for all `n ≥ 2`:
`cyclic_mod12_obstruction : IsBiDistinctTerrace (zmodGroup n hn) a → n % 12 = 2 ∨ n % 12 = 10`.
-/

namespace AbTerrace

/-- The cyclic abelian group `Z_n = (Fin n, + mod n)` for `0 < n`. -/
def zmodGroup (n : Nat) (hn : 0 < n) : AbGroup n where
  zero := ⟨0, hn⟩
  add x y := ⟨(x.val + y.val) % n, Nat.mod_lt _ hn⟩
  neg x := ⟨(n - x.val) % n, Nat.mod_lt _ hn⟩
  add_assoc a b c := by
    apply Fin.ext; simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext; simp only [Nat.add_comm]
  add_zero a := by
    apply Fin.ext; simp only [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  add_left_neg a := by
    apply Fin.ext
    show ((n - a.val) % n + a.val) % n = 0
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]

/-- Helper: value of `cSum (zmodGroup n hn).toCMon k (fun i => ⟨i.val, _⟩)` equals `(∑_{i<k} i) % n`. -/
private theorem zmod_sum_val (n : Nat) (hn : 0 < n) (k : Nat) (hk : k ≤ n) :
    (cSum (zmodGroup n hn).toCMon k (fun i => ⟨i.val, by omega⟩)).val =
    (cSum natCMon k (fun i => i.val)) % n := by
  induction k with
  | zero =>
    unfold cSum
    change 0 = 0 % n
    exact (Nat.zero_mod n).symm
  | succ k ih =>
    unfold cSum
    change ((cSum (zmodGroup n hn).toCMon k (fun i => ⟨i.val, by omega⟩)).val + k) % n =
           (cSum natCMon k (fun i => i.val) + k) % n
    rw [ih (by omega), Nat.mod_add_mod]

private theorem two_mul_sum_id (k : Nat) :
    2 * cSum natCMon k (fun i => i.val) = k * (k - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold cSum
    change 2 * (cSum natCMon k (fun i => i.val) + k) = (k + 1) * k
    rw [Nat.mul_add, ih]
    cases k with
    | zero => rfl
    | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      rw [h1]
      calc (m + 1) * m + 2 * (m + 1)
          = (m + 1) * m + (m + 1) * 2 := by rw [Nat.mul_comm 2 (m + 1)]
        _ = (m + 1) * (m + 2) := (Nat.mul_add (m + 1) m 2).symm
        _ = (m + 1 + 1) * (m + 1) := Nat.mul_comm _ _

/-- In `Z_n`, if `n` is odd then `sumAll (zmodGroup n hn) = 0`. -/
theorem sumAll_zmod_odd {n : Nat} (hn : 0 < n) (hodd : n % 2 = 1) :
    sumAll (zmodGroup n hn) = (zmodGroup n hn).zero := by
  apply Fin.ext
  unfold sumAll
  rw [zmod_sum_val n hn n (Nat.le_refl n)]
  have htri := two_mul_sum_id n
  have hval : cSum natCMon n (fun i => i.val) = n * ((n - 1) / 2) := by
    have h2 : n - 1 = 2 * ((n - 1) / 2) := by omega
    rw [h2, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc] at htri
    exact Nat.eq_of_mul_eq_mul_left (by omega) htri
  rw [hval, Nat.mul_mod_right]; rfl

/-- In `Z_{2k}`, `sumAll (zmodGroup (2*k) hn) = k`. -/
theorem sumAll_zmod_even {k : Nat} (hk : 1 ≤ k) :
    (sumAll (zmodGroup (2 * k) (by omega))).val = k := by
  unfold sumAll
  rw [zmod_sum_val (2 * k) (by omega) (2 * k) (Nat.le_refl _)]
  have htri := two_mul_sum_id (2 * k)
  have hval : cSum natCMon (2 * k) (fun i => i.val) = k * (2 * k - 1) := by
    have h2 : 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ac_rfl
    rw [h2] at htri
    exact Nat.eq_of_mul_eq_mul_left (by omega) htri
  rw [hval]
  have hsplit : k * (2 * k - 1) = 2 * k * (k - 1) + k := by
    have h1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    rw [h1, Nat.mul_add, Nat.mul_one]; ac_rfl
  rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem mod6_residue_check (k : Nat) (hk : 1 ≤ k)
    (h : ((2 * k - 1) * (4 * k - 1) + 3 * k) % 6 = (2 * ((2 * k - 1) * (4 * k - 1))) % 6) :
    k % 6 = 1 ∨ k % 6 = 5 := by
  have hk_eq : k = 6 * (k / 6) + k % 6 := (Nat.div_add_mod k 6).symm
  have hr : k % 6 < 6 := Nat.mod_lt k (by omega)
  have h1 : (2 * k - 1) % 6 = (2 * (k % 6) + 5) % 6 := by omega
  have h2 : (4 * k - 1) % 6 = (4 * (k % 6) + 5) % 6 := by omega
  have hprod : ((2 * k - 1) * (4 * k - 1)) % 6 =
               ((2 * (k % 6) + 5) * (4 * (k % 6) + 5)) % 6 := by
    rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]
  have hlhs : ((2 * k - 1) * (4 * k - 1) + 3 * k) % 6 =
              ((2 * (k % 6) + 5) * (4 * (k % 6) + 5) + 3 * (k % 6)) % 6 := by
    rw [Nat.add_mod, hprod]
    have h3 : (3 * k) % 6 = (3 * (k % 6)) % 6 := by omega
    rw [h3, ← Nat.add_mod]
  have hrhs : (2 * ((2 * k - 1) * (4 * k - 1))) % 6 =
              (2 * ((2 * (k % 6) + 5) * (4 * (k % 6) + 5))) % 6 := by
    rw [Nat.mul_mod, hprod, ← Nat.mul_mod]
  rw [hlhs, hrhs] at h
  generalize hr_val : k % 6 = r at hr h ⊢
  match r with
  | 0 => simp at h
  | 1 => exact Or.inl rfl
  | 2 => simp at h
  | 3 => simp at h
  | 4 => simp at h
  | 5 => exact Or.inr rfl
  | r + 6 => omega

/-- **Theorem 2 (Sharp Cyclic Mod-12 Obstruction)**:
    For every integer `n ≥ 2`, if `Z_n` admits a bi-distinct directed terrace,
    then `n % 12 = 2 ∨ n % 12 = 10`. -/
theorem cyclic_mod12_obstruction (n : Nat) (hn : 2 ≤ n) (a : Fin n → Fin n)
    (ha : IsBiDistinctTerrace (zmodGroup n (by omega)) a) :
    n % 12 = 2 ∨ n % 12 = 10 := by
  -- Step 1: n must be even (odd n has sumAll = 0, contradicting Theorem 1(a))
  have heven : n % 2 = 0 := by
    by_cases hodd : n % 2 = 1
    · exact False.elim (sumAll_ne_zero hn (zmodGroup n (by omega)) a ha (sumAll_zmod_odd (by omega) hodd))
    · omega
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  have hk1 : 1 ≤ k := by omega
  -- Step 2: Apply terrace_quad_hom_identity with φ = Fin.val, m = 2*k, M = 4*k
  have hid := terrace_quad_hom_identity hn (by omega : 0 < 2 * k)
    (zmodGroup (2 * k) (by omega)) a ha
    (fun x => x.val) rfl
    (fun x y => by show ((x.val + y.val) % (2 * k)) % (2 * k) = (x.val + y.val) % (2 * k); exact Nat.mod_mod _ _)
    (sq_mod_lift_even k)
  rw [sumAll_zmod_even hk1] at hid
  change (2 * S2 (2 * k) + 2 * (k * k)) % (4 * k) = (4 * S2 (2 * k)) % (4 * k) at hid
  -- Step 3: Multiply congruence by 3 to apply 6 * S2(2k) = 2k(2k-1)(4k-1)
  have hmul3 : (3 * (2 * S2 (2 * k) + 2 * (k * k))) % (3 * (4 * k)) =
               (3 * (4 * S2 (2 * k))) % (3 * (4 * k)) := by
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hid]
  have hs6 := six_mul_S2 (2 * k)
  have h4k1 : 2 * (2 * k) - 1 = 4 * k - 1 := by omega
  rw [h4k1] at hs6
  have hlhs_eq : 3 * (2 * S2 (2 * k) + 2 * (k * k)) =
                 2 * k * ((2 * k - 1) * (4 * k - 1) + 3 * k) := by
    have h1 : 3 * (2 * S2 (2 * k) + 2 * (k * k)) = 6 * S2 (2 * k) + 6 * (k * k) := by omega
    rw [h1, hs6, Nat.mul_add]
    have h2 : 2 * k * (2 * k - 1) * (4 * k - 1) = 2 * k * ((2 * k - 1) * (4 * k - 1)) := Nat.mul_assoc _ _ _
    have h3 : 6 * (k * k) = 2 * k * (3 * k) := by
      calc 6 * (k * k) = (2 * 3) * (k * k) := rfl
        _ = 2 * (3 * (k * k)) := Nat.mul_assoc _ _ _
        _ = 2 * (k * (3 * k)) := by rw [Nat.mul_left_comm 3 k k]
        _ = 2 * k * (3 * k) := (Nat.mul_assoc _ _ _).symm
    rw [h2, h3]
  have hrhs_eq : 3 * (4 * S2 (2 * k)) = 2 * k * (2 * ((2 * k - 1) * (4 * k - 1))) := by
    have h1 : 3 * (4 * S2 (2 * k)) = 2 * (6 * S2 (2 * k)) := by omega
    rw [h1, hs6]
    calc 2 * (2 * k * (2 * k - 1) * (4 * k - 1))
        = 2 * (2 * k * ((2 * k - 1) * (4 * k - 1))) := by rw [Nat.mul_assoc]
      _ = 2 * k * (2 * ((2 * k - 1) * (4 * k - 1))) := Nat.mul_left_comm _ _ _
  have hmod_eq : 3 * (4 * k) = 2 * k * 6 := by omega
  rw [hlhs_eq, hrhs_eq, hmod_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmul3
  have hmod6 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * k) hmul3
  have hk6 := mod6_residue_check k hk1 hmod6
  omega

end AbTerrace
