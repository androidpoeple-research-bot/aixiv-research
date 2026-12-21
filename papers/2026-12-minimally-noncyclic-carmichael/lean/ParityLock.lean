/-
  ParityLock.lean — Mod-4 + Mod-3 Parity Lock Theorem for all even k ≥ 2
  and zero-search algebraic proof of k = 4 Carmichael emptiness.
  Pure Lean 4 Init-only: zero external dependencies, zero sorry, zero native_decide.
-/

namespace MinimallyNonCyclicParityLock

/-- Standard primality over `Nat`. -/
def NatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Product of `2 * d + 1` over a list `ds`. -/
def oddProd (ds : List Nat) : Nat :=
  (ds.map (fun d => 2 * d + 1)).prod

private theorem oddProd_nil : oddProd [] = 1 := rfl
private theorem oddProd_cons (x : Nat) (xs : List Nat) :
    oddProd (x :: xs) = (2 * x + 1) * oddProd xs := rfl

/-! ### Helper lemmas on `List.prod` and modular arithmetic -/

private theorem mem_dvd_prod {a : Nat} : ∀ {l : List Nat}, a ∈ l → a ∣ l.prod
  | [], h => by cases h
  | y :: ys, h => by
    simp only [List.prod_cons]
    cases h with
    | head => exact Nat.dvd_mul_right _ _
    | tail _ hmem =>
      rcases mem_dvd_prod hmem with ⟨q, hq⟩
      exact ⟨y * q, by rw [hq]; ac_rfl⟩

private theorem oddProd_pos : ∀ (l : List Nat), 1 ≤ oddProd l
  | [] => by simp [oddProd_nil]
  | x :: xs => by
    rw [oddProd_cons]
    exact Nat.mul_pos (by omega) (oddProd_pos xs)

private theorem dvd_of_sub_one {a b : Nat} (hb : 1 ≤ b) (h : a ∣ b - 1) : b % a = 1 % a := by
  rcases h with ⟨q, hq⟩
  have hb_eq : b = a * q + 1 := by omega
  rw [hb_eq, Nat.mul_add_mod]

private theorem dvd_prod_map_of_mem {f : Nat → Nat} {a : Nat} {l : List Nat} (h : a ∈ l) :
    f a ∣ (l.map f).prod :=
  mem_dvd_prod (List.mem_map_of_mem h)

/-- If every element in `l` is odd, `oddProd l % 4 = (3 ^ l.length) % 4`. -/
private theorem oddProd_mod4_all_odd :
    ∀ (l : List Nat), (∀ x ∈ l, x % 2 = 1) → oddProd l % 4 = (3 ^ l.length) % 4
  | [], _ => by simp [oddProd_nil]
  | x :: xs, hall => by
    have hx : x % 2 = 1 := hall x (List.Mem.head xs)
    have hxs : ∀ y ∈ xs, y % 2 = 1 := fun y hy => hall y (List.Mem.tail x hy)
    have ih := oddProd_mod4_all_odd xs hxs
    rw [oddProd_cons, List.length_cons, Nat.pow_succ]
    have hx4 : (2 * x + 1) % 4 = 3 := by omega
    rw [Nat.mul_mod, hx4, ih, Nat.mul_mod (3 ^ xs.length) 3 4, Nat.mul_comm 3 (3 ^ xs.length % 4)]

/-- If `l` has pairwise-coprime elements and `e ∈ l` is even, then every other element is odd,
    so `oddProd l % 4 = (3 ^ (l.length - 1)) % 4`. -/
private theorem oddProd_mod4_one_even :
    ∀ (l : List Nat), l.Pairwise (fun a b => Nat.gcd a b = 1) →
      ∀ e ∈ l, e % 2 = 0 → oddProd l % 4 = (3 ^ (l.length - 1)) % 4
  | [], _, _, hmem, _ => by cases hmem
  | x :: xs, hpw, e, hmem, he => by
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hx_cop, hxs_pw⟩
    cases hmem with
    | head =>
      have hxs_odd : ∀ y ∈ xs, y % 2 = 1 := by
        intro y hy
        have hcop : Nat.gcd x y = 1 := hx_cop y hy
        cases hmod : y % 2 with
        | zero =>
          have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero he
          have h2y : 2 ∣ y := Nat.dvd_of_mod_eq_zero hmod
          have h2g : 2 ∣ Nat.gcd x y := Nat.dvd_gcd h2x h2y
          rw [hcop] at h2g
          omega
        | succ k =>
          have hlt : y % 2 < 2 := Nat.mod_lt y (by omega)
          omega
      have ih := oddProd_mod4_all_odd xs hxs_odd
      rw [oddProd_cons, List.length_cons, Nat.add_sub_cancel]
      have hx4 : (2 * x + 1) % 4 = 1 := by omega
      rw [Nat.mul_mod, hx4, ih, Nat.one_mul, Nat.mod_mod]
    | tail _ hmem_xs =>
      have hx_odd : x % 2 = 1 := by
        have hcop : Nat.gcd x e = 1 := hx_cop e hmem_xs
        cases hmod : x % 2 with
        | zero =>
          have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero hmod
          have h2e : 2 ∣ e := Nat.dvd_of_mod_eq_zero he
          have h2g : 2 ∣ Nat.gcd x e := Nat.dvd_gcd h2x h2e
          rw [hcop] at h2g
          omega
        | succ k =>
          have hlt : x % 2 < 2 := Nat.mod_lt x (by omega)
          omega
      have ih := oddProd_mod4_one_even xs hxs_pw e hmem_xs he
      have hxs_pos : 1 ≤ xs.length := by
        cases xs with
        | nil => cases hmem_xs
        | cons _ _ => simp
      rw [oddProd_cons, List.length_cons]
      have hlen : xs.length + 1 - 1 = (xs.length - 1) + 1 := by omega
      rw [hlen, Nat.pow_succ]
      have hx4 : (2 * x + 1) % 4 = 3 := by omega
      rw [Nat.mul_mod, hx4, ih, Nat.mul_mod (3 ^ (xs.length - 1)) 3 4,
          Nat.mul_comm 3 (3 ^ (xs.length - 1) % 4)]

private theorem pow3_mod4 : ∀ (n : Nat), (3 ^ n) % 4 = if n % 2 = 0 then 1 else 3
  | 0 => rfl
  | n + 1 => by
    have ih := pow3_mod4 n
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1]

/-- **Mod-4 Parity Lock (Primality-Free)**:
    For any even `k`, no element `d ∈ ds` of a pairwise-coprime solution can be even. -/
theorem even_k_all_odd
    (ds : List Nat)
    (heven : ds.length % 2 = 0)
    (hpw : ds.Pairwise (fun a b => Nat.gcd a b = 1))
    (hdvd : (2 * ds.prod) ∣ (oddProd ds - 1)) :
    ∀ d ∈ ds, d % 2 = 1 := by
  intro d hd
  cases hmod : d % 2 with
  | zero =>
    have h4dvd : 4 ∣ oddProd ds - 1 := by
      have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero hmod
      have hd_prod : d ∣ ds.prod := mem_dvd_prod hd
      have h2prod : 2 ∣ ds.prod := Nat.dvd_trans h2d hd_prod
      have h4 : 4 ∣ 2 * ds.prod := by
        rcases h2prod with ⟨q, hq⟩
        exact ⟨q, by omega⟩
      exact Nat.dvd_trans h4 hdvd
    have hmod1 : oddProd ds % 4 = 1 := by
      have h := dvd_of_sub_one (oddProd_pos ds) h4dvd
      simpa using h
    have hmod2 : oddProd ds % 4 = (3 ^ (ds.length - 1)) % 4 :=
      oddProd_mod4_one_even ds hpw d hd hmod
    have hlen_pos : 1 ≤ ds.length := by
      cases ds with
      | nil => cases hd
      | cons _ _ => simp
    have hodd_len : (ds.length - 1) % 2 ≠ 0 := by omega
    rw [pow3_mod4] at hmod2
    have h3 : oddProd ds % 4 = 3 := by
      rw [hmod2]
      simp [hodd_len]
    omega
  | succ k =>
    have hlt : d % 2 < 2 := Nat.mod_lt d (by omega)
    omega

/-- **Quotient Parity (Primality-Free)**:
    For any even `k`, the quotient `m` in `oddProd ds - 1 = 2 * m * ds.prod` is always even. -/
theorem even_k_quotient_even
    (ds : List Nat) (m : Nat)
    (heven : ds.length % 2 = 0)
    (hpw : ds.Pairwise (fun a b => Nat.gcd a b = 1))
    (heq : oddProd ds - 1 = 2 * m * ds.prod) :
    m % 2 = 0 := by
  have hdvd : (2 * ds.prod) ∣ (oddProd ds - 1) :=
    ⟨m, by rw [heq]; ac_rfl⟩
  have hall_odd : ∀ d ∈ ds, d % 2 = 1 := even_k_all_odd ds heven hpw hdvd
  have hprod_odd : ds.prod % 2 = 1 := by
    clear heven hpw hdvd heq
    induction ds with
    | nil => simp
    | cons x xs ih =>
      simp only [List.prod_cons]
      have hx : x % 2 = 1 := hall_odd x (List.Mem.head xs)
      have hxs : xs.prod % 2 = 1 := ih (fun y hy => hall_odd y (List.Mem.tail x hy))
      rw [Nat.mul_mod, hx, hxs]
  have hPmod4 : oddProd ds % 4 = 1 := by
    rw [oddProd_mod4_all_odd ds hall_odd, pow3_mod4]
    simp [heven]
  have hPpos : 1 ≤ oddProd ds := oddProd_pos ds
  have hsub4 : (oddProd ds - 1) % 4 = 0 := by omega
  rw [heq] at hsub4
  -- Write ds.prod = 2 * q + 1 and m = 2 * r + (m % 2)
  have hrem : (2 * m * ds.prod) % 4 = (2 * (m % 2)) % 4 := by
    rw [Nat.mul_mod, Nat.mul_mod 2 m 4]
    have hprod4 : ds.prod % 4 = 1 ∨ ds.prod % 4 = 3 := by omega
    have hm4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hprod4 with hp | hp <;> rcases hm4 with hm | hm | hm | hm <;> simp [hp, hm] <;> omega
  omega

/-! ### Part 2: Mod-3 Lock (Primality-Free) -/

private theorem oddProd_mod3_all_mod2 :
    ∀ (l : List Nat), (∀ x ∈ l, x % 3 = 2) → oddProd l % 3 = (2 ^ l.length) % 3
  | [], _ => by simp [oddProd_nil]
  | x :: xs, hall => by
    have hx : x % 3 = 2 := hall x (List.Mem.head xs)
    have hxs : ∀ y ∈ xs, y % 3 = 2 := fun y hy => hall y (List.Mem.tail x hy)
    have ih := oddProd_mod3_all_mod2 xs hxs
    rw [oddProd_cons, List.length_cons, Nat.pow_succ]
    have hx3 : (2 * x + 1) % 3 = 2 := by omega
    rw [Nat.mul_mod, hx3, ih, Nat.mul_mod (2 ^ xs.length) 2 3, Nat.mul_comm 2 (2 ^ xs.length % 3)]

private theorem oddProd_mod3_one_zero :
    ∀ (l : List Nat),
      l.Pairwise (fun a b => Nat.gcd a b = 1) →
      (∀ x ∈ l, x % 3 ≠ 1) →
      ∀ z ∈ l, z % 3 = 0 → oddProd l % 3 = (2 ^ (l.length - 1)) % 3
  | [], _, _, _, hmem, _ => by cases hmem
  | x :: xs, hpw, hno1, z, hmem, hz => by
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hx_cop, hxs_pw⟩
    have hxs_no1 : ∀ y ∈ xs, y % 3 ≠ 1 := fun y hy => hno1 y (List.Mem.tail x hy)
    cases hmem with
    | head =>
      have hxs_mod2 : ∀ y ∈ xs, y % 3 = 2 := by
        intro y hy
        have hcop : Nat.gcd x y = 1 := hx_cop y hy
        have hy1 : y % 3 ≠ 1 := hxs_no1 y hy
        have hy0 : y % 3 ≠ 0 := by
          intro h0
          have h3x : 3 ∣ x := Nat.dvd_of_mod_eq_zero hz
          have h3y : 3 ∣ y := Nat.dvd_of_mod_eq_zero h0
          have h3g : 3 ∣ Nat.gcd x y := Nat.dvd_gcd h3x h3y
          rw [hcop] at h3g
          omega
        omega
      have ih := oddProd_mod3_all_mod2 xs hxs_mod2
      rw [oddProd_cons, List.length_cons, Nat.add_sub_cancel]
      have hx3 : (2 * x + 1) % 3 = 1 := by omega
      rw [Nat.mul_mod, hx3, ih, Nat.one_mul, Nat.mod_mod]
    | tail _ hmem_xs =>
      have hx_mod2 : x % 3 = 2 := by
        have hcop : Nat.gcd x z = 1 := hx_cop z hmem_xs
        have hx1 : x % 3 ≠ 1 := hno1 x (List.Mem.head xs)
        have hx0 : x % 3 ≠ 0 := by
          intro h0
          have h3x : 3 ∣ x := Nat.dvd_of_mod_eq_zero h0
          have h3z : 3 ∣ z := Nat.dvd_of_mod_eq_zero hz
          have h3g : 3 ∣ Nat.gcd x z := Nat.dvd_gcd h3x h3z
          rw [hcop] at h3g
          omega
        omega
      have ih := oddProd_mod3_one_zero xs hxs_pw hxs_no1 z hmem_xs hz
      have hxs_pos : 1 ≤ xs.length := by
        cases xs with
        | nil => cases hmem_xs
        | cons _ _ => simp
      rw [oddProd_cons, List.length_cons]
      have hlen : xs.length + 1 - 1 = (xs.length - 1) + 1 := by omega
      rw [hlen, Nat.pow_succ]
      have hx3 : (2 * x + 1) % 3 = 2 := by omega
      rw [Nat.mul_mod, hx3, ih, Nat.mul_mod (2 ^ (xs.length - 1)) 2 3,
          Nat.mul_comm 2 (2 ^ (xs.length - 1) % 3)]

private theorem pow2_mod3 : ∀ (n : Nat), (2 ^ n) % 3 = if n % 2 = 0 then 1 else 2
  | 0 => rfl
  | n + 1 => by
    have ih := pow2_mod3 n
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1]

/-- **Mod-3 Parity Lock (Primality-Free)**:
    For any even `k`, no element `d ∈ ds` of a pairwise-coprime solution is divisible by 3. -/
theorem even_k_no_mod3_zero
    (ds : List Nat)
    (heven : ds.length % 2 = 0)
    (hpw : ds.Pairwise (fun a b => Nat.gcd a b = 1))
    (hdvd : (2 * ds.prod) ∣ (oddProd ds - 1)) :
    ∀ d ∈ ds, d % 3 ≠ 0 := by
  intro d hd hd0
  have h3dvd : 3 ∣ oddProd ds - 1 := by
    have h3d : 3 ∣ d := Nat.dvd_of_mod_eq_zero hd0
    have hd_prod : d ∣ ds.prod := mem_dvd_prod hd
    have h3prod : 3 ∣ ds.prod := Nat.dvd_trans h3d hd_prod
    exact Nat.dvd_trans h3prod (Nat.dvd_trans (Nat.dvd_mul_left ds.prod 2) hdvd)
  have hPmod3 : oddProd ds % 3 = 1 := by
    have h := dvd_of_sub_one (oddProd_pos ds) h3dvd
    simpa using h
  have hno1 : ∀ x ∈ ds, x % 3 ≠ 1 := by
    intro x hx hx1
    have h3f : 3 ∣ 2 * x + 1 := by omega
    have h3P : 3 ∣ oddProd ds := Nat.dvd_trans h3f (dvd_prod_map_of_mem hx)
    have hP0 : oddProd ds % 3 = 0 := Nat.mod_eq_zero_of_dvd h3P
    omega
  have hmod2 : oddProd ds % 3 = (2 ^ (ds.length - 1)) % 3 :=
    oddProd_mod3_one_zero ds hpw hno1 d hd hd0
  have hlen_pos : 1 ≤ ds.length := by
    cases ds with
    | nil => cases hd
    | cons _ _ => simp
  have hodd_len : (ds.length - 1) % 2 ≠ 0 := by omega
  rw [pow2_mod3] at hmod2
  have h2 : oddProd ds % 3 = 2 := by
    rw [hmod2]
    simp [hodd_len]
  omega

/-- **Combined Mod-6 Coprimality Lock (Primality-Free)**:
    For any even `k`, every `d ∈ ds` satisfies `Nat.gcd d 6 = 1`. -/
theorem even_k_gcd_six_eq_one
    (ds : List Nat)
    (heven : ds.length % 2 = 0)
    (hpw : ds.Pairwise (fun a b => Nat.gcd a b = 1))
    (hdvd : (2 * ds.prod) ∣ (oddProd ds - 1)) :
    ∀ d ∈ ds, Nat.gcd d 6 = 1 := by
  intro d hd
  have h2 : d % 2 = 1 := even_k_all_odd ds heven hpw hdvd d hd
  have h3 : d % 3 ≠ 0 := even_k_no_mod3_zero ds heven hpw hdvd d hd
  have h6 : d % 6 = 1 ∨ d % 6 = 5 := by omega
  rw [Nat.gcd_comm, Nat.gcd_rec]
  rcases h6 with h | h <;> simp [h]

/-! ### Part 3: Prime-Factor Consequences (`d_i ≡ 5 mod 6` and `m mod 6`) -/

/-- For any even `k`, if `2 * d + 1` is prime and `d > 1`, then `d % 6 = 5`
    (equivalently `2 * d + 1 ≡ 11 (mod 12)`). -/
theorem even_k_prime_mod6_five
    (ds : List Nat)
    (heven : ds.length % 2 = 0)
    (hpw : ds.Pairwise (fun a b => Nat.gcd a b = 1))
    (hprime : ∀ d ∈ ds, NatPrime (2 * d + 1))
    (hdvd : (2 * ds.prod) ∣ (oddProd ds - 1)) :
    ∀ d ∈ ds, 1 < d → d % 6 = 5 := by
  intro d hd hgt1
  have h2 : d % 2 = 1 := even_k_all_odd ds heven hpw hdvd d hd
  have h3 : d % 3 ≠ 0 := even_k_no_mod3_zero ds heven hpw hdvd d hd
  have hp : NatPrime (2 * d + 1) := hprime d hd
  have h6 : d % 6 = 1 ∨ d % 6 = 5 := by omega
  rcases h6 with hd1 | hd5
  · have h3dvd : 3 ∣ 2 * d + 1 := by omega
    rcases hp.2 3 h3dvd with h | h <;> omega
  · exact hd5

private theorem prod_mod3_all_mod2 :
    ∀ (l : List Nat), (∀ x ∈ l, x % 3 = 2) → l.prod % 3 = (2 ^ l.length) % 3
  | [], _ => by simp
  | x :: xs, hall => by
    have hx : x % 3 = 2 := hall x (List.Mem.head xs)
    have hxs : ∀ y ∈ xs, y % 3 = 2 := fun y hy => hall y (List.Mem.tail x hy)
    have ih := prod_mod3_all_mod2 xs hxs
    rw [List.prod_cons, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_mod, hx, ih, Nat.mul_mod (2 ^ xs.length) 2 3, Nat.mul_comm 2 (2 ^ xs.length % 3)]

/-- When `d_1 > 1` (all `d ∈ ds` satisfy `1 < d`) and `k` is even, `m % 6 = 0`. -/
theorem even_k_quotient_mod6_gt1
    (ds : List Nat) (m : Nat)
    (heven : ds.length % 2 = 0)
    (hpw : ds.Pairwise (fun a b => Nat.gcd a b = 1))
    (hprime : ∀ d ∈ ds, NatPrime (2 * d + 1))
    (hgt1 : ∀ d ∈ ds, 1 < d)
    (heq : oddProd ds - 1 = 2 * m * ds.prod) :
    m % 6 = 0 := by
  have hdvd : (2 * ds.prod) ∣ (oddProd ds - 1) := ⟨m, by rw [heq]; ac_rfl⟩
  have hm2 : m % 2 = 0 := even_k_quotient_even ds m heven hpw heq
  have hall5 : ∀ d ∈ ds, d % 6 = 5 := fun d hd =>
    even_k_prime_mod6_five ds heven hpw hprime hdvd d hd (hgt1 d hd)
  have hall2 : ∀ d ∈ ds, d % 3 = 2 := fun d hd => by have := hall5 d hd; omega
  have hP3 : oddProd ds % 3 = 1 := by
    rw [oddProd_mod3_all_mod2 ds hall2, pow2_mod3]
    simp [heven]
  have hD3 : ds.prod % 3 = 1 := by
    rw [prod_mod3_all_mod2 ds hall2, pow2_mod3]
    simp [heven]
  have hPpos : 1 ≤ oddProd ds := oddProd_pos ds
  have hsub3 : (oddProd ds - 1) % 3 = 0 := by omega
  rw [heq] at hsub3
  have hcalc : (2 * m * ds.prod) % 3 = ((2 * (m % 3)) % 3 * (ds.prod % 3)) % 3 := by
    rw [Nat.mul_mod, Nat.mul_mod 2 m 3]
  rw [hD3] at hcalc
  omega

/-- When `ds = 1 :: rest` (with `1 < d` for all `d ∈ rest`) and `k` is even, `m % 6 = 2`. -/
theorem even_k_quotient_mod6_eq1
    (rest : List Nat) (m : Nat)
    (heven : (1 :: rest).length % 2 = 0)
    (hpw : (1 :: rest).Pairwise (fun a b => Nat.gcd a b = 1))
    (hprime : ∀ d ∈ (1 :: rest), NatPrime (2 * d + 1))
    (hgt1 : ∀ d ∈ rest, 1 < d)
    (heq : oddProd (1 :: rest) - 1 = 2 * m * (1 :: rest).prod) :
    m % 6 = 2 := by
  have hdvd : (2 * (1 :: rest).prod) ∣ (oddProd (1 :: rest) - 1) :=
    ⟨m, by rw [heq]; ac_rfl⟩
  have hm2 : m % 2 = 0 := even_k_quotient_even (1 :: rest) m heven hpw heq
  have hrest5 : ∀ d ∈ rest, d % 6 = 5 := fun d hd =>
    even_k_prime_mod6_five (1 :: rest) heven hpw hprime hdvd d (List.Mem.tail 1 hd) (hgt1 d hd)
  have hrest2 : ∀ d ∈ rest, d % 3 = 2 := fun d hd => by have := hrest5 d hd; omega
  have hrest_odd : rest.length % 2 ≠ 0 := by simp at heven; omega
  have hD3 : (1 :: rest).prod % 3 = 2 := by
    simp only [List.prod_cons, Nat.one_mul]
    rw [prod_mod3_all_mod2 rest hrest2, pow2_mod3]
    simp [hrest_odd]
  have hP3 : oddProd (1 :: rest) % 3 = 0 := by
    rw [oddProd_cons]
    omega
  have hPpos : 1 ≤ oddProd (1 :: rest) := oddProd_pos (1 :: rest)
  have hsub3 : (oddProd (1 :: rest) - 1) % 3 = 2 := by omega
  rw [heq] at hsub3
  have hcalc : (2 * m * (1 :: rest).prod) % 3 =
      ((2 * (m % 3)) % 3 * ((1 :: rest).prod % 3)) % 3 := by
    rw [Nat.mul_mod, Nat.mul_mod 2 m 3]
  rw [hD3] at hcalc
  omega

/-! ### Part 4: Zero-Search Algebraic Proof of `k = 4` Carmichael Emptiness -/

private theorem mul3_bound {a b c : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    24 * (a * b * c) + 1 < 3 * (2 * a + 1) * (2 * b + 1) * (2 * c + 1) := by
  have _ := hc
  have h1 : 2 * a * (2 * b) < (2 * a + 1) * (2 * b + 1) := by
    have : (2 * a + 1) * (2 * b + 1) = 2 * a * (2 * b) + 2 * a + 2 * b + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega
  have h2 : 8 * (a * b * c) + 1 < (2 * a + 1) * (2 * b + 1) * (2 * c + 1) := by
    have ha' : 2 * a + 1 ≥ 3 := by omega
    have hb' : 2 * b + 1 ≥ 3 := by omega
    have hprod : (2 * a + 1) * (2 * b + 1) ≥ 2 * a * (2 * b) + 1 := by omega
    have h3 : (2 * a + 1) * (2 * b + 1) * (2 * c + 1) =
        (2 * a + 1) * (2 * b + 1) * (2 * c) + (2 * a + 1) * (2 * b + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have h4 : 2 * a * (2 * b) * (2 * c) = 8 * (a * b * c) := by ac_rfl
    have h5 : (2 * a * (2 * b)) * (2 * c) ≤ (2 * a + 1) * (2 * b + 1) * (2 * c) :=
      Nat.mul_le_mul_right (2 * c) (by omega)
    have h6 : 9 ≤ (2 * a + 1) * (2 * b + 1) := Nat.mul_le_mul ha' hb'
    omega
  have h7 : 3 * (8 * (a * b * c) + 1) < 3 * ((2 * a + 1) * (2 * b + 1) * (2 * c + 1)) :=
    Nat.mul_lt_mul_of_pos_left h2 (by omega)
  have h8 : 3 * ((2 * a + 1) * (2 * b + 1) * (2 * c + 1)) =
      3 * (2 * a + 1) * (2 * b + 1) * (2 * c + 1) := by ac_rfl
  omega

private theorem mul4_bound {a b c d : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    16 * (a * b * c * d) + 1 < (2 * a + 1) * (2 * b + 1) * (2 * c + 1) * (2 * d + 1) := by
  have _ := hd
  have h3 : 8 * (a * b * c) < (2 * a + 1) * (2 * b + 1) * (2 * c + 1) := by
    have := mul3_bound ha hb hc
    have h8 : 3 * ((2 * a + 1) * (2 * b + 1) * (2 * c + 1)) =
        3 * (2 * a + 1) * (2 * b + 1) * (2 * c + 1) := by ac_rfl
    omega
  have h1 : (2 * a + 1) * (2 * b + 1) * (2 * c + 1) * (2 * d + 1) =
      (2 * a + 1) * (2 * b + 1) * (2 * c + 1) * (2 * d) +
      (2 * a + 1) * (2 * b + 1) * (2 * c + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
  have h2 : 8 * (a * b * c) * (2 * d) ≤ (2 * a + 1) * (2 * b + 1) * (2 * c + 1) * (2 * d) :=
    Nat.mul_le_mul_right (2 * d) (by omega)
  have h4 : 8 * (a * b * c) * (2 * d) = 16 * (a * b * c * d) := by ac_rfl
  have h5 : 2 ≤ (2 * a + 1) * (2 * b + 1) * (2 * c + 1) := by
    have habc : 1 ≤ a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc
    omega
  omega

private theorem prod3_ratio_le {a b c A B C p q r : Nat}
    (hA : A * (2 * a + 1) ≤ p * a)
    (hB : B * (2 * b + 1) ≤ q * b)
    (hC : C * (2 * c + 1) ≤ r * c) :
    (A * B * C) * ((2 * a + 1) * (2 * b + 1) * (2 * c + 1)) ≤
    (p * q * r) * (a * b * c) := by
  have hAB : (A * B) * ((2 * a + 1) * (2 * b + 1)) ≤ (p * q) * (a * b) := by
    calc (A * B) * ((2 * a + 1) * (2 * b + 1))
        = (A * (2 * a + 1)) * (B * (2 * b + 1)) := by ac_rfl
      _ ≤ (p * a) * (q * b) := Nat.mul_le_mul hA hB
      _ = (p * q) * (a * b) := by ac_rfl
  calc (A * B * C) * ((2 * a + 1) * (2 * b + 1) * (2 * c + 1))
      = ((A * B) * ((2 * a + 1) * (2 * b + 1))) * (C * (2 * c + 1)) := by ac_rfl
    _ ≤ ((p * q) * (a * b)) * (r * c) := Nat.mul_le_mul hAB hC
    _ = (p * q * r) * (a * b * c) := by ac_rfl

private theorem prod4_ratio_le {a b c d A B C D p q r s : Nat}
    (hA : A * (2 * a + 1) ≤ p * a)
    (hB : B * (2 * b + 1) ≤ q * b)
    (hC : C * (2 * c + 1) ≤ r * c)
    (hD : D * (2 * d + 1) ≤ s * d) :
    (A * B * C * D) * ((2 * a + 1) * (2 * b + 1) * (2 * c + 1) * (2 * d + 1)) ≤
    (p * q * r * s) * (a * b * c * d) := by
  have hABC := prod3_ratio_le hA hB hC
  calc (A * B * C * D) * ((2 * a + 1) * (2 * b + 1) * (2 * c + 1) * (2 * d + 1))
      = ((A * B * C) * ((2 * a + 1) * (2 * b + 1) * (2 * c + 1))) * (D * (2 * d + 1)) := by ac_rfl
    _ ≤ ((p * q * r) * (a * b * c)) * (s * d) := Nat.mul_le_mul hABC hD
    _ = (p * q * r * s) * (a * b * c * d) := by ac_rfl

/-- **Zero-Search Algebraic Proof for `k = 4` (Carmichael / Prime-Factor Case)**:
    Replaces the 3,145-node branch-and-bound tree with pure modular + inequality algebra. -/
theorem k4_carmichael_empty_zero_search
    (d1 d2 d3 d4 : Nat)
    (hd1 : 1 ≤ d1) (h12 : d1 < d2) (h23 : d2 < d3) (h34 : d3 < d4)
    (hg12 : Nat.gcd d1 d2 = 1) (hg13 : Nat.gcd d1 d3 = 1) (hg14 : Nat.gcd d1 d4 = 1)
    (hg23 : Nat.gcd d2 d3 = 1) (hg24 : Nat.gcd d2 d4 = 1) (hg34 : Nat.gcd d3 d4 = 1)
    (hp1 : NatPrime (2 * d1 + 1)) (hp2 : NatPrime (2 * d2 + 1))
    (hp3 : NatPrime (2 * d3 + 1)) (hp4 : NatPrime (2 * d4 + 1))
    (hdvd : 2 * d1 * d2 * d3 * d4 ∣
      (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) - 1) :
    False := by
  let ds : List Nat := [d1, d2, d3, d4]
  have heven : ds.length % 2 = 0 := by simp [ds]
  have hpw : ds.Pairwise (fun a b => Nat.gcd a b = 1) := by
    simp [ds, hg12, hg13, hg14, hg23, hg24, hg34]
  have hprime : ∀ d ∈ ds, NatPrime (2 * d + 1) := by
    intro d hd
    simp only [ds, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> assumption
  have hprod_eq : ds.prod = d1 * d2 * d3 * d4 := by
    simp [ds, Nat.mul_assoc]
  have hodd_eq : oddProd ds = (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) := by
    simp [ds, oddProd, Nat.mul_assoc]
  rcases hdvd with ⟨m, hm⟩
  have heq : oddProd ds - 1 = 2 * m * ds.prod := by
    rw [hodd_eq, hprod_eq, hm]
    ac_rfl
  have hdvd_list : (2 * ds.prod) ∣ (oddProd ds - 1) := ⟨m, by rw [heq]; ac_rfl⟩
  have hmod5 : ∀ d ∈ ds, 1 < d → d % 6 = 5 :=
    even_k_prime_mod6_five ds heven hpw hprime hdvd_list
  have hd2_5 : d2 % 6 = 5 := hmod5 d2 (by simp [ds]) (by omega)
  have hd3_5 : d3 % 6 = 5 := hmod5 d3 (by simp [ds]) (by omega)
  have hd4_5 : d4 % 6 = 5 := hmod5 d4 (by simp [ds]) (by omega)
  -- Split on d1 = 1 vs d1 > 1
  by_cases h1 : d1 = 1
  · subst h1
    have hm6 : m % 6 = 2 :=
      even_k_quotient_mod6_eq1 [d2, d3, d4] m heven hpw hprime
        (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl <;> omega)
        heq
    have hpos : 0 < d2 * d3 * d4 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hm_eq_raw : 3 * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) - 1 =
        (2 * m) * (d2 * d3 * d4) := by
      have htmp : 2 * 1 * d2 * d3 * d4 * m = (2 * m) * (d2 * d3 * d4) := by ac_rfl
      have h3 : (2 * 1 + 1) = 3 := rfl
      rw [h3] at hm
      omega
    -- Lower bound: 24 * (d2*d3*d4) < (2*m)*(d2*d3*d4) => m ≥ 13, and m % 6 = 2 => m ≥ 14
    have hm_ge14 : 14 ≤ m := by
      have hgt := mul3_bound (a := d2) (b := d3) (c := d4) (by omega) (by omega) (by omega)
      have hlt : 24 * (d2 * d3 * d4) < (2 * m) * (d2 * d3 * d4) := by omega
      have h2m : 24 < 2 * m := Nat.lt_of_mul_lt_mul_right hlt
      omega
    -- If d2 ≥ 11, then d3 ≥ 17, d4 ≥ 23, and 3*(23/11)*(35/17)*(47/23) = 3*35*47/(11*17) = 4935/187 < 28
    have hd2_eq5 : d2 = 5 := by
      by_cases h5 : d2 = 5
      · exact h5
      · have hd2_ge11 : 11 ≤ d2 := by omega
        have hd3_ge17 : 17 ≤ d3 := by omega
        have hd4_ge23 : 23 ≤ d4 := by omega
        have hrat := prod3_ratio_le (a := d2) (b := d3) (c := d4)
          (A := 11) (B := 17) (C := 23) (p := 23) (q := 35) (r := 47)
          (by omega) (by omega) (by omega)
        -- 11*17*23 = 4301; 3 * (23*35*47) = 113505; 28 * 4301 = 120428 > 113505
        have hmul : 28 * (d2 * d3 * d4) ≤ (2 * m) * (d2 * d3 * d4) :=
          Nat.mul_le_mul_right _ (by omega)
        have hP : 4301 * (3 * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1)) ≤
            113505 * (d2 * d3 * d4) := by
          have h1 : 4301 * (3 * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1)) =
              3 * ((11 * 17 * 23) * ((2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1))) := by
            change (11 * 17 * 23) * (3 * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1)) = _; ac_rfl
          rw [h1]
          have h2 := Nat.mul_le_mul_left 3 hrat
          have h3 : 3 * ((23 * 35 * 47) * (d2 * d3 * d4)) = 113505 * (d2 * d3 * d4) := by
            change 3 * ((23 * 35 * 47) * (d2 * d3 * d4)) = (3 * (23 * 35 * 47)) * (d2 * d3 * d4); ac_rfl
          rw [h3] at h2
          exact h2
        have h28 : 4301 * (28 * (d2 * d3 * d4)) = 120428 * (d2 * d3 * d4) := by
            change 4301 * (28 * (d2 * d3 * d4)) = (4301 * 28) * (d2 * d3 * d4); ac_rfl
        have hcontra : 120428 * (d2 * d3 * d4) < 113505 * (d2 * d3 * d4) + 4301 := by
          have : 4301 * ((2 * m) * (d2 * d3 * d4)) + 4301 =
              4301 * (3 * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1)) := by
            have hPpos : 1 ≤ 3 * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) :=
              Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
            omega
          have : 4301 * (28 * (d2 * d3 * d4)) ≤ 4301 * ((2 * m) * (d2 * d3 * d4)) :=
            Nat.mul_le_mul_left 4301 hmul
          omega
        have hge : 11 * 17 * 23 ≤ d2 * d3 * d4 :=
          Nat.mul_le_mul (Nat.mul_le_mul hd2_ge11 hd3_ge17) hd4_ge23
        omega
    subst hd2_eq5
    -- Now d1 = 1, d2 = 5, d3 ≥ 11, d4 ≥ 17.
    -- If m ≥ 20, 40 * 5 * d3 * d4 = 200 * d3 * d4, while 33 * (23/11) * (35/17) = 33 * 805 / 187 = 26565 / 187 < 143 < 200.
    have hm_eq14 : m = 14 := by
      by_cases h14 : m = 14
      · exact h14
      · have hm_ge20 : 20 ≤ m := by omega
        have hd3_ge11 : 11 ≤ d3 := by omega
        have hd4_ge17 : 17 ≤ d4 := by omega
        have hC : 11 * (2 * d3 + 1) ≤ 23 * d3 := by omega
        have hD : 17 * (2 * d4 + 1) ≤ 35 * d4 := by omega
        have hCD : (11 * 17) * ((2 * d3 + 1) * (2 * d4 + 1)) ≤ (23 * 35) * (d3 * d4) := by
          calc (11 * 17) * ((2 * d3 + 1) * (2 * d4 + 1))
              = (11 * (2 * d3 + 1)) * (17 * (2 * d4 + 1)) := by ac_rfl
            _ ≤ (23 * d3) * (35 * d4) := Nat.mul_le_mul hC hD
            _ = (23 * 35) * (d3 * d4) := by ac_rfl
        have hP : 187 * (33 * (2 * d3 + 1) * (2 * d4 + 1)) ≤ 26565 * (d3 * d4) := by
          have h1 : 187 * (33 * (2 * d3 + 1) * (2 * d4 + 1)) =
              33 * ((11 * 17) * ((2 * d3 + 1) * (2 * d4 + 1))) := by
            change (11 * 17) * (33 * (2 * d3 + 1) * (2 * d4 + 1)) = _; ac_rfl
          have h2 := Nat.mul_le_mul_left 33 hCD
          have h3 : 33 * ((23 * 35) * (d3 * d4)) = 26565 * (d3 * d4) := by
            change 33 * ((23 * 35) * (d3 * d4)) = (33 * (23 * 35)) * (d3 * d4); ac_rfl
          omega
        have h200 : 200 * (d3 * d4) ≤ (2 * m) * (5 * d3 * d4) := by
          have h1 : 200 * (d3 * d4) = 40 * (5 * d3 * d4) := by
            change (40 * 5) * (d3 * d4) = _; ac_rfl
          rw [h1]
          exact Nat.mul_le_mul_right _ (by omega)
        have hlhs : 33 * (2 * d3 + 1) * (2 * d4 + 1) - 1 = (2 * m) * (5 * d3 * d4) := by
          have : 3 * (2 * 5 + 1) * (2 * d3 + 1) * (2 * d4 + 1) =
              33 * (2 * d3 + 1) * (2 * d4 + 1) := rfl
          omega
        have hge : 11 * 17 ≤ d3 * d4 := Nat.mul_le_mul hd3_ge11 hd4_ge17
        have hmul187 : 187 * (200 * (d3 * d4)) = 37400 * (d3 * d4) := by
            change 187 * (200 * (d3 * d4)) = (187 * 200) * (d3 * d4); ac_rfl
        have : 187 * (200 * (d3 * d4)) ≤ 187 * ((2 * m) * (5 * d3 * d4)) :=
          Nat.mul_le_mul_left 187 h200
        omega
    subst hm_eq14
    -- Now d1 = 1, d2 = 5, m = 14: 140 * d3 * d4 = 33 * (2*d3+1)*(2*d4+1) - 1
    -- Expand: 33 * (4*d3*d4 + 2*d3 + 2*d4 + 1) - 1 = 132*d3*d4 + 66*d3 + 66*d4 + 32
    -- So 8 * (d3 * d4) = 66 * d3 + 66 * d4 + 32, i.e., 4 * (d3 * d4) = 33 * d3 + 33 * d4 + 16
    have hexpand : 3 * (2 * 5 + 1) * (2 * d3 + 1) * (2 * d4 + 1) =
        132 * (d3 * d4) + 66 * d3 + 66 * d4 + 33 := by
      have h1 : (2 * d3 + 1) * (2 * d4 + 1) = 4 * (d3 * d4) + 2 * d3 + 2 * d4 + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have : 2 * d3 * (2 * d4) = 4 * (d3 * d4) := by ac_rfl
        omega
      have h2 : 3 * (2 * 5 + 1) * (2 * d3 + 1) * (2 * d4 + 1) =
          33 * ((2 * d3 + 1) * (2 * d4 + 1)) := by
        change 33 * (2 * d3 + 1) * (2 * d4 + 1) = _; ac_rfl
      rw [h2, h1]
      omega
    have h140 : (2 * 14) * (5 * d3 * d4) = 140 * (d3 * d4) := by
        change (2 * 14) * (5 * d3 * d4) = ((2 * 14) * 5) * (d3 * d4); ac_rfl
    have hred : 4 * (d3 * d4) = 33 * d3 + 33 * d4 + 16 := by omega
    -- If d3 ≥ 17, then 4 * (d3 * d4) ≥ 68 * d4 > 33 * d3 + 33 * d4 + 16 (since d3 < d4 and d4 ≥ 23)
    have hd3_eq11 : d3 = 11 := by
      by_cases h11 : d3 = 11
      · exact h11
      · have hd3_ge17 : 17 ≤ d3 := by omega
        have hd4_ge23 : 23 ≤ d4 := by omega
        have h68 : 68 * d4 ≤ 4 * (d3 * d4) := by
          have h1 : 68 * d4 = (4 * 17) * d4 := by rfl
          have h2 : 4 * (d3 * d4) = (4 * d3) * d4 := by ac_rfl
          rw [h1, h2]
          exact Nat.mul_le_mul_right d4 (by omega)
        omega
    subst hd3_eq11
    -- 4 * (11 * d4) = 33 * 11 + 33 * d4 + 16 => 11 * d4 = 379, impossible!
    omega
  · -- Case d1 > 1: all d_i ≡ 5 (mod 6) and m % 6 = 0, with m ≥ 12
    have hd1_gt1 : 1 < d1 := by omega
    have hd1_5 : d1 % 6 = 5 := hmod5 d1 (by simp [ds]) hd1_gt1
    have hm6 : m % 6 = 0 :=
      even_k_quotient_mod6_gt1 ds m heven hpw hprime
        (by intro d hd; simp only [ds, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl <;> omega)
        heq
    have hm_eq_raw : (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) - 1 =
        (2 * m) * (d1 * d2 * d3 * d4) := by
      have htmp : 2 * d1 * d2 * d3 * d4 * m = (2 * m) * (d1 * d2 * d3 * d4) := by ac_rfl
      omega
    -- Lower bound: 16 * D < 2 * m * D => m ≥ 9, and m % 6 = 0 => m ≥ 12
    have hm_ge12 : 12 ≤ m := by
      have hgt := mul4_bound (a := d1) (b := d2) (c := d3) (d := d4)
        (by omega) (by omega) (by omega) (by omega)
      have hlt : 16 * (d1 * d2 * d3 * d4) < (2 * m) * (d1 * d2 * d3 * d4) := by omega
      have h2m : 16 < 2 * m := Nat.lt_of_mul_lt_mul_right hlt
      omega
    -- Upper bound: d1 ≥ 5, d2 ≥ 11, d3 ≥ 17, d4 ≥ 23
    -- 5*11*17*23 = 21505; 11*23*35*47 = 416185; 24 * 21505 = 516120 > 416185!
    have hd1_ge5 : 5 ≤ d1 := by omega
    have hd2_ge11 : 11 ≤ d2 := by omega
    have hd3_ge17 : 17 ≤ d3 := by omega
    have hd4_ge23 : 23 ≤ d4 := by omega
    have hrat := prod4_ratio_le (a := d1) (b := d2) (c := d3) (d := d4)
      (A := 5) (B := 11) (C := 17) (D := 23) (p := 11) (q := 23) (r := 35) (s := 47)
      (by omega) (by omega) (by omega) (by omega)
    have h24 : 24 * (d1 * d2 * d3 * d4) ≤ (2 * m) * (d1 * d2 * d3 * d4) :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul : 21505 * (24 * (d1 * d2 * d3 * d4)) ≤ 21505 * ((2 * m) * (d1 * d2 * d3 * d4)) :=
      Nat.mul_le_mul_left 21505 h24
    have h516 : 21505 * (24 * (d1 * d2 * d3 * d4)) = 516120 * (d1 * d2 * d3 * d4) := by
        change 21505 * (24 * (d1 * d2 * d3 * d4)) = (21505 * 24) * (d1 * d2 * d3 * d4); ac_rfl
    have hPpos : 1 ≤ (2 * d1 + 1) * (2 * d2 + 1) * (2 * d3 + 1) * (2 * d4 + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    have hDge : 5 * 11 * 17 * 23 ≤ d1 * d2 * d3 * d4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd1_ge5 hd2_ge11) hd3_ge17) hd4_ge23
    have h21505_eq : 5 * 11 * 17 * 23 = 21505 := rfl
    have h416185_eq : 11 * 23 * 35 * 47 = 416185 := rfl
    rw [h21505_eq, h416185_eq] at hrat
    omega


end MinimallyNonCyclicParityLock
