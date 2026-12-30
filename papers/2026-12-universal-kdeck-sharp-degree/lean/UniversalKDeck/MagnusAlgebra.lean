/-!
# Node 1: Magnus Algebra & Manvel's Length-k Deck Reduction

Pure `Init` formalization of:
1. Scattered subsequence counts `subseqCount u w` over `Fin q`.
2. Formal power series `Series q := List (Fin q) → Int` with Cauchy convolution `mul`,
   commutator `comm`, ideal filtration `InIdeal d`, and congruence `EqMod d`.
3. Magnus embedding `magnus w u = (subseqCount u w : Int)` and its multiplicativity
   `magnus (w₁ ++ w₂) = Series.mul (magnus w₁) (magnus w₂)`.
4. Manvel's length-`k` deck reduction: for `|w₁| = |w₂| ≥ k`, equal `k`-decks imply
   `EqMod (k + 1) (magnus w₁) (magnus w₂)` (equal `≤ k`-decks).
-/

namespace UniversalKDeck

abbrev Word (q : Nat) := List (Fin q)

/-- Exact number of occurrences of `u` as a scattered subsequence of `w`. -/
def subseqCount {q : Nat} : Word q → Word q → Nat
  | [], _ => 1
  | _ :: _, [] => 0
  | a :: u, b :: w => (if a = b then subseqCount u w else 0) + subseqCount (a :: u) w

theorem subseqCount_nil_left {q : Nat} (w : Word q) : subseqCount [] w = 1 := by
  cases w <;> rfl

theorem subseqCount_cons_nil {q : Nat} (a : Fin q) (u : Word q) :
    subseqCount (a :: u) [] = 0 := rfl

theorem subseqCount_eq_zero_of_lt {q : Nat} :
    ∀ (u w : Word q), w.length < u.length → subseqCount u w = 0
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _ => rfl
  | a :: u, b :: w, h => by
    simp only [subseqCount]
    have h1 : w.length < u.length := Nat.lt_of_succ_lt_succ h
    have h2 : w.length < (a :: u).length := Nat.lt_trans (Nat.lt_succ_self _) h
    rw [subseqCount_eq_zero_of_lt u w h1, subseqCount_eq_zero_of_lt (a :: u) w h2]
    split <;> rfl

theorem subseqCount_singleton_cons {q : Nat} (a b : Fin q) (w : Word q) :
    subseqCount [a] (b :: w) = (if a = b then 1 else 0) + subseqCount [a] w := by
  simp only [subseqCount, subseqCount_nil_left]

theorem subseqCount_singleton_replicate {q : Nat} (a b : Fin q) :
    ∀ e : Nat, subseqCount [a] (List.replicate e b) = if a = b then e else 0
  | 0 => by simp [subseqCount]
  | e + 1 => by
    simp only [List.replicate_succ, subseqCount_singleton_cons, subseqCount_singleton_replicate a b e]
    split <;> omega

/-- All ordered pairs `(u₁, u₂)` with `u₁ ++ u₂ = u`. -/
def splits {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: u => ([], a :: u) :: (splits u).map (fun p => (a :: p.1, p.2))

theorem splits_length_add {α : Type} :
    ∀ (u : List α) (p : List α × List α), p ∈ splits u → p.1.length + p.2.length = u.length
  | [], p, hp => by
    simp only [splits, List.mem_singleton] at hp
    subst hp; rfl
  | a :: u, p, hp => by
    simp only [splits, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · simp
    · have ih := splits_length_add u q hq
      simp only [List.length_cons]
      omega

theorem splits_append {α : Type} :
    ∀ (u : List α) (p : List α × List α), p ∈ splits u → p.1 ++ p.2 = u
  | [], p, hp => by
    simp only [splits, List.mem_singleton] at hp
    subst hp; rfl
  | a :: u, p, hp => by
    simp only [splits, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · rfl
    · simp [splits_append u q hq]

/-- Helper lemmas for Nat list sums. -/
theorem list_sum_map_add_nat {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem list_sum_map_eq_zero_nat {α : Type} (l : List α) (f : α → Nat)
    (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem list_sum_map_congr_nat {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem list_sum_map_mul_left_nat {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem list_sum_map_mul_right_nat {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

/-- Multiplicativity of subsequence counts on word concatenation. -/
theorem subseqCount_append {q : Nat} :
    ∀ (u w₁ w₂ : Word q),
      subseqCount u (w₁ ++ w₂) =
        ((splits u).map (fun p => subseqCount p.1 w₁ * subseqCount p.2 w₂)).sum
  | [], w₁, w₂ => by simp [splits, subseqCount_nil_left]
  | a :: u, [], w₂ => by
    simp only [List.nil_append, splits, List.map_cons, List.sum_cons, subseqCount_nil_left,
      Nat.one_mul, List.map_map, Function.comp_def]
    have hzero : ((splits u).map (fun p => subseqCount (a :: p.1) [] * subseqCount p.2 w₂)).sum = 0 :=
      list_sum_map_eq_zero_nat _ _ (fun p _ => by simp [subseqCount])
    rw [hzero, Nat.add_zero]
  | a :: u, b :: w₁, w₂ => by
    simp only [List.cons_append, subseqCount]
    rw [subseqCount_append u w₁ w₂, subseqCount_append (a :: u) w₁ w₂]
    simp only [splits, List.map_cons, List.sum_cons, subseqCount_nil_left, Nat.one_mul, List.map_map,
      Function.comp_def]
    have hrhs :
        ((splits u).map (fun x => subseqCount (a :: x.1) (b :: w₁) * subseqCount x.2 w₂)).sum =
        ((splits u).map (fun x =>
            (if a = b then subseqCount x.1 w₁ else 0) * subseqCount x.2 w₂)).sum +
        ((splits u).map (fun x => subseqCount (a :: x.1) w₁ * subseqCount x.2 w₂)).sum := by
      rw [← list_sum_map_add_nat]
      apply list_sum_map_congr_nat
      intro x _
      simp only [subseqCount, Nat.add_mul]
    rw [hrhs]
    by_cases hab : a = b
    · simp only [hab, ite_true]
      omega
    · simp only [hab, ite_false]
      have h0 : ((splits u).map (fun x => 0 * subseqCount x.2 w₂)).sum = 0 :=
        list_sum_map_eq_zero_nat _ _ (fun _ _ => Nat.zero_mul _)
      rw [h0]
      omega

/-! ### Formal Power Series Algebra `Series q` -/

abbrev Series (q : Nat) := Word q → Int

namespace Series

def zero {q : Nat} : Series q := fun _ => 0
def one {q : Nat} : Series q := fun u => if u = [] then 1 else 0
def letter {q : Nat} (a : Fin q) : Series q := fun u => if u = [a] then 1 else 0
def add {q : Nat} (f g : Series q) : Series q := fun u => f u + g u
def sub {q : Nat} (f g : Series q) : Series q := fun u => f u - g u
def neg {q : Nat} (f : Series q) : Series q := fun u => -f u
def smul {q : Nat} (c : Int) (f : Series q) : Series q := fun u => c * f u

def mul {q : Nat} (f g : Series q) : Series q :=
  fun u => ((splits u).map (fun p => f p.1 * g p.2)).sum

def comm {q : Nat} (f g : Series q) : Series q := sub (mul f g) (mul g f)

theorem list_sum_map_add_int {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem list_sum_map_sub_int {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem list_sum_map_mul_left_int {α : Type} (c : Int) (l : List α) (f : α → Int) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem list_sum_map_mul_right_int {α : Type} (c : Int) (l : List α) (f : α → Int) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

theorem list_sum_map_eq_zero_int {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

theorem list_sum_map_congr_int {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem mul_zero {q : Nat} (f : Series q) : mul f zero = zero := by
  funext u
  simp only [mul, zero]
  exact list_sum_map_eq_zero_int _ _ (fun p _ => Int.mul_zero _)

theorem zero_mul {q : Nat} (f : Series q) : mul zero f = zero := by
  funext u
  simp only [mul, zero]
  exact list_sum_map_eq_zero_int _ _ (fun p _ => Int.zero_mul _)

theorem one_mul {q : Nat} (f : Series q) : mul one f = f := by
  funext u
  cases u with
  | nil => simp [mul, splits, one]
  | cons a u =>
    simp only [mul, splits, List.map_cons, List.sum_cons, one, ite_true, Int.one_mul, List.map_map,
      Function.comp_def]
    have h0 : ((splits u).map (fun p => (if a :: p.1 = [] then (1 : Int) else 0) * f p.2)).sum = 0 :=
      list_sum_map_eq_zero_int _ _ (fun p _ => by simp)
    rw [h0, Int.add_zero]

theorem mul_one {q : Nat} (f : Series q) : mul f one = f := by
  funext u
  have hstep : ∀ (g : Series q) (v : Word q),
      ((splits v).map (fun p => g p.1 * (if p.2 = [] then (1 : Int) else 0))).sum = g v := by
    intro g v
    induction v generalizing g with
    | nil => simp [splits]
    | cons c v ihv =>
      simp only [splits, List.map_cons, List.sum_cons, List.cons_ne_nil, ite_false,
        Int.mul_zero, Int.zero_add, List.map_map, Function.comp_def]
      exact ihv (fun x => g (c :: x))
  exact hstep f u

theorem mul_add {q : Nat} (f g h : Series q) : mul f (add g h) = add (mul f g) (mul f h) := by
  funext u
  simp only [mul, add]
  have heq : (fun p : Word q × Word q => f p.1 * (g p.2 + h p.2)) =
      (fun p => f p.1 * g p.2 + f p.1 * h p.2) := by
    funext p; exact Int.mul_add _ _ _
  rw [heq, list_sum_map_add_int]

theorem add_mul {q : Nat} (f g h : Series q) : mul (add f g) h = add (mul f h) (mul g h) := by
  funext u
  simp only [mul, add]
  have heq : (fun p : Word q × Word q => (f p.1 + g p.1) * h p.2) =
      (fun p => f p.1 * h p.2 + g p.1 * h p.2) := by
    funext p; exact Int.add_mul _ _ _
  rw [heq, list_sum_map_add_int]

theorem mul_sub {q : Nat} (f g h : Series q) : mul f (sub g h) = sub (mul f g) (mul f h) := by
  funext u
  simp only [mul, sub]
  have heq : (fun p : Word q × Word q => f p.1 * (g p.2 - h p.2)) =
      (fun p => f p.1 * g p.2 - f p.1 * h p.2) := by
    funext p; exact Int.mul_sub _ _ _
  rw [heq, list_sum_map_sub_int]

theorem sub_mul {q : Nat} (f g h : Series q) : mul (sub f g) h = sub (mul f h) (mul g h) := by
  funext u
  simp only [mul, sub]
  have heq : (fun p : Word q × Word q => (f p.1 - g p.1) * h p.2) =
      (fun p => f p.1 * h p.2 - g p.1 * h p.2) := by
    funext p; exact Int.sub_mul _ _ _
  rw [heq, list_sum_map_sub_int]

theorem smul_mul {q : Nat} (c : Int) (f g : Series q) :
    mul (smul c f) g = smul c (mul f g) := by
  funext u
  simp only [mul, smul]
  have heq : (fun p : Word q × Word q => c * f p.1 * g p.2) =
      (fun p => c * (f p.1 * g p.2)) := by
    funext p; exact Int.mul_assoc _ _ _
  rw [heq, list_sum_map_mul_left_int]

theorem mul_smul {q : Nat} (c : Int) (f g : Series q) :
    mul f (smul c g) = smul c (mul f g) := by
  funext u
  simp only [mul, smul]
  have heq : (fun p : Word q × Word q => f p.1 * (c * g p.2)) =
      (fun p => c * (f p.1 * g p.2)) := by
    funext p; rw [← Int.mul_assoc, Int.mul_comm (f p.1) c, Int.mul_assoc]
  rw [heq, list_sum_map_mul_left_int]

/-- Associativity of Cauchy convolution. -/
theorem mul_assoc {q : Nat} (f g h : Series q) :
    mul (mul f g) h = mul f (mul g h) := by
  funext u
  induction u generalizing f g h with
  | nil =>
    simp [mul, splits, Int.mul_assoc]
  | cons a u ih =>
    simp only [mul, splits, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      Int.add_zero, List.map_map, Function.comp_def]
    have hL :
        ((splits u).map (fun x =>
          (f [] * g (a :: x.1) + ((splits x.1).map (fun r => f (a :: r.1) * g r.2)).sum) * h x.2)).sum =
        f [] * ((splits u).map (fun x => g (a :: x.1) * h x.2)).sum +
        ((splits u).map (fun x =>
          ((splits x.1).map (fun r => f (a :: r.1) * g r.2)).sum * h x.2)).sum := by
      have h1 : ∀ x : Word q × Word q,
          (f [] * g (a :: x.1) + ((splits x.1).map (fun r => f (a :: r.1) * g r.2)).sum) * h x.2 =
          f [] * (g (a :: x.1) * h x.2) +
          ((splits x.1).map (fun r => f (a :: r.1) * g r.2)).sum * h x.2 := by
        intro x
        rw [Int.add_mul, Int.mul_assoc]
      rw [list_sum_map_congr_int _ _ _ (fun x _ => h1 x)]
      rw [list_sum_map_add_int, list_sum_map_mul_left_int]
    rw [hL]
    have hih := ih (fun x => f (a :: x)) g h
    simp only [mul] at hih
    rw [hih]
    have hR : f [] * (g [] * h (a :: u) + ((splits u).map (fun p => g (a :: p.1) * h p.2)).sum) =
        f [] * g [] * h (a :: u) + f [] * ((splits u).map (fun p => g (a :: p.1) * h p.2)).sum := by
      rw [Int.mul_add, Int.mul_assoc]
    rw [hR]
    omega

/-! ### Ideal Filtration `InIdeal d` and Congruence `EqMod d` -/

/-- `f ∈ I^d`: all coefficients of words of length `< d` vanish. -/
def InIdeal {q : Nat} (d : Nat) (f : Series q) : Prop :=
  ∀ u : Word q, u.length < d → f u = 0

/-- `f ≡ g (mod I^d)`: coefficients agree on all words of length `< d`. -/
def EqMod {q : Nat} (d : Nat) (f g : Series q) : Prop :=
  ∀ u : Word q, u.length < d → f u = g u

theorem eqMod_refl {q : Nat} (d : Nat) (f : Series q) : EqMod d f f := fun _ _ => rfl

theorem eqMod_symm {q : Nat} {d : Nat} {f g : Series q} (h : EqMod d f g) : EqMod d g f :=
  fun u hu => (h u hu).symm

theorem eqMod_trans {q : Nat} {d : Nat} {f g h : Series q}
    (h1 : EqMod d f g) (h2 : EqMod d g h) : EqMod d f h :=
  fun u hu => Eq.trans (h1 u hu) (h2 u hu)

theorem eqMod_of_le {q : Nat} {d₁ d₂ : Nat} {f g : Series q}
    (hle : d₁ ≤ d₂) (h : EqMod d₂ f g) : EqMod d₁ f g :=
  fun u hu => h u (Nat.lt_of_lt_of_le hu hle)

theorem inIdeal_of_le {q : Nat} {d₁ d₂ : Nat} {f : Series q}
    (hle : d₁ ≤ d₂) (h : InIdeal d₂ f) : InIdeal d₁ f :=
  fun u hu => h u (Nat.lt_of_lt_of_le hu hle)

theorem eqMod_iff_sub_inIdeal {q : Nat} {d : Nat} {f g : Series q} :
    EqMod d f g ↔ InIdeal d (sub f g) := by
  constructor
  · intro h u hu; simp [sub, h u hu]
  · intro h u hu; have := h u hu; simp [sub] at this; omega

theorem eqMod_add {q : Nat} {d : Nat} {f₁ f₂ g₁ g₂ : Series q}
    (hf : EqMod d f₁ f₂) (hg : EqMod d g₁ g₂) : EqMod d (add f₁ g₁) (add f₂ g₂) :=
  fun u hu => by simp [add, hf u hu, hg u hu]

theorem eqMod_sub {q : Nat} {d : Nat} {f₁ f₂ g₁ g₂ : Series q}
    (hf : EqMod d f₁ f₂) (hg : EqMod d g₁ g₂) : EqMod d (sub f₁ g₁) (sub f₂ g₂) :=
  fun u hu => by simp [sub, hf u hu, hg u hu]

theorem eqMod_smul {q : Nat} {d : Nat} {f g : Series q} (c : Int)
    (hf : EqMod d f g) : EqMod d (smul c f) (smul c g) :=
  fun u hu => by simp [smul, hf u hu]

theorem eqMod_mul {q : Nat} {d : Nat} {f₁ f₂ g₁ g₂ : Series q}
    (hf : EqMod d f₁ f₂) (hg : EqMod d g₁ g₂) : EqMod d (mul f₁ g₁) (mul f₂ g₂) := by
  intro u hu
  simp only [mul]
  apply list_sum_map_congr_int
  intro p hp
  have hlen := splits_length_add u p hp
  have hp1 : p.1.length < d := by omega
  have hp2 : p.2.length < d := by omega
  rw [hf p.1 hp1, hg p.2 hp2]

theorem inIdeal_mul {q : Nat} {d₁ d₂ : Nat} {f g : Series q}
    (hf : InIdeal d₁ f) (hg : InIdeal d₂ g) : InIdeal (d₁ + d₂) (mul f g) := by
  intro u hu
  simp only [mul]
  apply list_sum_map_eq_zero_int
  intro p hp
  have hlen := splits_length_add u p hp
  by_cases h1 : p.1.length < d₁
  · rw [hf p.1 h1, Int.zero_mul]
  · have h2 : p.2.length < d₂ := by omega
    rw [hg p.2 h2, Int.mul_zero]

theorem inIdeal_add {q : Nat} {d : Nat} {f g : Series q}
    (hf : InIdeal d f) (hg : InIdeal d g) : InIdeal d (add f g) :=
  fun u hu => by simp [add, hf u hu, hg u hu]

theorem inIdeal_sub {q : Nat} {d : Nat} {f g : Series q}
    (hf : InIdeal d f) (hg : InIdeal d g) : InIdeal d (sub f g) :=
  fun u hu => by simp [sub, hf u hu, hg u hu]

theorem inIdeal_smul {q : Nat} {d : Nat} {f : Series q} (c : Int)
    (hf : InIdeal d f) : InIdeal d (smul c f) :=
  fun u hu => by simp [smul, hf u hu]

theorem letter_inIdeal {q : Nat} (a : Fin q) : InIdeal 1 (letter a) := by
  intro u hu
  cases u with
  | nil => simp [letter]
  | cons _ _ => simp at hu

end Series

/-! ### Magnus Embedding -/

def magnus {q : Nat} (w : Word q) : Series q :=
  fun u => (subseqCount u w : Int)

theorem magnus_empty_word {q : Nat} (w : Word q) : magnus w [] = 1 := by
  simp [magnus, subseqCount_nil_left]

theorem magnus_nil {q : Nat} : magnus ([] : Word q) = Series.one := by
  funext u
  cases u with
  | nil => rfl
  | cons _ _ => rfl

theorem magnus_singleton {q : Nat} (a : Fin q) :
    magnus [a] = Series.add Series.one (Series.letter a) := by
  funext u
  cases u with
  | nil => rfl
  | cons b u =>
    cases u with
    | nil =>
      simp only [magnus, subseqCount, Series.add, Series.one, Series.letter, List.cons_ne_nil,
        ite_false, Int.zero_add, List.cons.injEq, and_true]
      by_cases h : b = a <;> simp [h]
    | cons c u =>
      simp [magnus, subseqCount, Series.add, Series.one, Series.letter]

theorem int_ofNat_list_sum (l : List Nat) :
    (l.sum : Int) = (l.map (fun n : Nat => (n : Int))).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons, Int.natCast_add, ih]

theorem magnus_append {q : Nat} (w₁ w₂ : Word q) :
    magnus (w₁ ++ w₂) = Series.mul (magnus w₁) (magnus w₂) := by
  funext u
  simp only [magnus, subseqCount_append, Series.mul]
  rw [int_ofNat_list_sum, List.map_map]
  rfl

theorem magnus_sub_one_inIdeal {q : Nat} (w : Word q) :
    Series.InIdeal 1 (Series.sub (magnus w) Series.one) := by
  intro u hu
  cases u with
  | nil => simp [Series.sub, magnus, Series.one, subseqCount_nil_left]
  | cons _ _ => simp at hu

theorem magnus_replicate_eqMod2 {q : Nat} (b : Fin q) (e : Nat) :
    Series.EqMod 2 (magnus (List.replicate e b))
      (Series.add Series.one (Series.smul (e : Int) (Series.letter b))) := by
  intro u hu
  cases u with
  | nil => simp [magnus, subseqCount_nil_left, Series.add, Series.one, Series.smul, Series.letter]
  | cons a u =>
    cases u with
    | nil =>
      simp only [magnus, subseqCount_singleton_replicate, Series.add, Series.one, Series.smul,
        Series.letter, List.cons_ne_nil, ite_false, Int.zero_add, List.cons.injEq, and_true]
      by_cases h : a = b <;> simp [h]
    | cons _ _ => simp at hu; omega

/-! ### Manvel's Length-k Deck Reduction -/

/-- Exact binomial coefficient `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_pos : ∀ {n k : Nat}, k ≤ n → 0 < choose n k
  | _, 0, _ => by simp [choose]
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    simp only [choose]
    have h1 := choose_pos (n := n) (k := k) (by omega)
    omega

/-- All elements of `Fin q` in order `0, 1, ..., q-1`. -/
def finList : (q : Nat) → List (Fin q)
  | 0 => []
  | q + 1 => (finList q).map Fin.castSucc ++ [Fin.last q]

theorem mem_finList : ∀ {q : Nat} (a : Fin q), a ∈ finList q
  | 0, a => nomatch a
  | q + 1, a => by
    simp only [finList, List.mem_append, List.mem_map, List.mem_singleton]
    by_cases h : a.val < q
    · left
      exact ⟨⟨a.val, h⟩, mem_finList ⟨a.val, h⟩, Fin.ext rfl⟩
    · right
      exact Fin.ext (by simp [Fin.last]; omega)

theorem nodup_finList : ∀ (q : Nat), (finList q).Nodup
  | 0 => List.nodup_nil
  | q + 1 => by
    simp only [finList]
    rw [List.nodup_append]
    refine ⟨?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    · exact (nodup_finList q).map Fin.castSucc (fun x y hne heq => hne (Fin.ext (by simpa using congrArg Fin.val heq)))
    · intro x hx y hy
      simp only [List.mem_map] at hx
      simp only [List.mem_singleton] at hy
      rcases hx with ⟨z, _, rfl⟩
      subst hy
      intro heq
      have hval : z.val = q := congrArg Fin.val heq
      omega

/-- All words of length `k` over `Fin q`. -/
def allWords (q : Nat) : Nat → List (Word q)
  | 0 => [[]]
  | k + 1 => (finList q).flatMap (fun a => (allWords q k).map (fun u => a :: u))

theorem length_of_mem_allWords {q : Nat} :
    ∀ {k : Nat} {u : Word q}, u ∈ allWords q k → u.length = k
  | 0, u, hu => by
    simp only [allWords, List.mem_singleton] at hu
    subst hu; rfl
  | k + 1, u, hu => by
    simp only [allWords, List.mem_flatMap, List.mem_map] at hu
    rcases hu with ⟨a, _, u', hu', rfl⟩
    simp [length_of_mem_allWords hu']

theorem list_sum_flatMap_nat {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem list_sum_ite_eq_nat {α : Type} [DecidableEq α] (l : List α) (b : α) (c : Nat)
    (hnodup : l.Nodup) (hmem : b ∈ l) :
    (l.map (fun a => if a = b then c else 0)).sum = c := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.sum_cons]
    by_cases hxb : x = b
    · subst hxb
      have h0 : (xs.map (fun a => if a = x then c else 0)).sum = 0 :=
        list_sum_map_eq_zero_nat xs _ (fun y hy => by
          have hne : y ≠ x := fun h => hnodup.1 (h ▸ hy)
          simp [hne])
      simp [h0]
    · have hmem' : b ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hxb
        · exact h
      simp [hxb, ih hnodup.2 hmem']

/-- Manvel's Identity (1991, Lemma 1):
    `∑_{|u|=k} X_v(u) X_u(w) = C(|w| - |v|, k - |v|) * X_v(w)` whenever `|v| ≤ k`. -/
theorem manvel_identity {q : Nat} :
    ∀ (w : Word q) (k : Nat) (v : Word q), v.length ≤ k →
      ((allWords q k).map (fun u => subseqCount v u * subseqCount u w)).sum =
        choose (w.length - v.length) (k - v.length) * subseqCount v w
  | [], 0, [], _ => by simp [allWords, subseqCount, choose]
  | [], 0, _ :: _, hv => by simp at hv
  | [], k + 1, v, hv => by
    have h0 : ((allWords q (k + 1)).map (fun u => subseqCount v u * subseqCount u [])).sum = 0 :=
      list_sum_map_eq_zero_nat _ _ (fun u hu => by
        have hlen := length_of_mem_allWords hu
        cases u with
        | nil => simp at hlen
        | cons _ _ => simp [subseqCount])
    rw [h0]
    cases v with
    | nil => simp [choose]
    | cons _ _ => simp [subseqCount]
  | b :: w', 0, [], _ => by simp [allWords, subseqCount_nil_left, choose]
  | b :: w', 0, _ :: _, hv => by simp at hv
  | b :: w', k' + 1, v, hv => by
    simp only [allWords]
    rw [list_sum_flatMap_nat]
    have hinner : ∀ a : Fin q,
        (((allWords q k').map (fun u => a :: u)).map
          (fun u => subseqCount v u * subseqCount u (b :: w'))).sum =
        (if a = b then
          ((allWords q k').map (fun u' => subseqCount v (b :: u') * subseqCount u' w')).sum
         else 0) +
        (((allWords q k').map (fun u => a :: u)).map
          (fun u => subseqCount v u * subseqCount u w')).sum := by
      intro a
      simp only [List.map_map, Function.comp_def, subseqCount]
      have heq : (fun u' : Word q =>
          subseqCount v (a :: u') * ((if a = b then subseqCount u' w' else 0) + subseqCount (a :: u') w')) =
        (fun u' =>
          subseqCount v (a :: u') * (if a = b then subseqCount u' w' else 0) +
          subseqCount v (a :: u') * subseqCount (a :: u') w') := by
        funext u'; exact Nat.mul_add _ _ _
      rw [heq, list_sum_map_add_nat]
      congr 1
      by_cases hab : a = b
      · subst hab; simp
      · simp only [hab, ite_false]
        exact list_sum_map_eq_zero_nat _ _ (fun _ _ => Nat.mul_zero _)
    have hmap_eq :
        ((finList q).map (fun a =>
          (((allWords q k').map (fun u => a :: u)).map
            (fun u => subseqCount v u * subseqCount u (b :: w'))).sum)).sum =
        ((finList q).map (fun a =>
          (if a = b then
            ((allWords q k').map (fun u' => subseqCount v (b :: u') * subseqCount u' w')).sum
           else 0) +
          (((allWords q k').map (fun u => a :: u)).map
            (fun u => subseqCount v u * subseqCount u w')).sum)).sum := by
      congr 1
      exact List.map_congr_left (fun a _ => hinner a)
    rw [hmap_eq, list_sum_map_add_nat]
    rw [list_sum_ite_eq_nat (finList q) b _ (nodup_finList q) (mem_finList b)]
    have hB : ((finList q).map (fun a =>
        (((allWords q k').map (fun u => a :: u)).map
          (fun u => subseqCount v u * subseqCount u w')).sum)).sum =
        choose (w'.length - v.length) (k' + 1 - v.length) * subseqCount v w' := by
      rw [← list_sum_flatMap_nat]
      exact manvel_identity w' (k' + 1) v hv
    rw [hB]
    cases v with
    | nil =>
      simp only [subseqCount_nil_left, Nat.one_mul, List.length_nil, Nat.sub_zero,
        List.length_cons, Nat.mul_one]
      have hA := manvel_identity w' k' [] (Nat.zero_le k')
      simp only [subseqCount_nil_left, Nat.one_mul, List.length_nil, Nat.sub_zero, Nat.mul_one] at hA
      rw [hA]
      rfl
    | cons c v' =>
      simp only [subseqCount]
      have hsplitA :
          ((allWords q k').map (fun u' =>
            ((if c = b then subseqCount v' u' else 0) + subseqCount (c :: v') u') *
              subseqCount u' w')).sum =
          ((allWords q k').map (fun u' =>
            (if c = b then subseqCount v' u' else 0) * subseqCount u' w')).sum +
          ((allWords q k').map (fun u' =>
            subseqCount (c :: v') u' * subseqCount u' w')).sum := by
        have heq : (fun u' : Word q =>
            ((if c = b then subseqCount v' u' else 0) + subseqCount (c :: v') u') *
              subseqCount u' w') =
          (fun u' =>
            (if c = b then subseqCount v' u' else 0) * subseqCount u' w' +
            subseqCount (c :: v') u' * subseqCount u' w') := by
          funext u'; exact Nat.add_mul _ _ _
        rw [heq, list_sum_map_add_nat]
      rw [hsplitA]
      have hA1 : ((allWords q k').map (fun u' =>
          (if c = b then subseqCount v' u' else 0) * subseqCount u' w')).sum =
          choose (w'.length - v'.length) (k' - v'.length) *
            (if c = b then subseqCount v' w' else 0) := by
        by_cases hcb : c = b
        · simp only [hcb, ite_true]
          exact manvel_identity w' k' v' (by simp at hv; omega)
        · simp only [hcb, ite_false, Nat.mul_zero]
          exact list_sum_map_eq_zero_nat _ _ (fun _ _ => Nat.zero_mul _)
      rw [hA1]
      simp only [List.length_cons] at hv ⊢
      have hsub1 : w'.length + 1 - (v'.length + 1) = w'.length - v'.length := by omega
      have hsub2 : k' + 1 - (v'.length + 1) = k' - v'.length := by omega
      rw [hsub1, hsub2]
      by_cases hvk : v'.length + 1 ≤ k'
      · have hA2 := manvel_identity w' k' (c :: v') hvk
        simp only [List.length_cons] at hA2
        rw [hA2]
        by_cases hvw : v'.length + 1 ≤ w'.length
        · have hpas : choose (w'.length - (v'.length + 1)) (k' - (v'.length + 1)) +
              choose (w'.length - (v'.length + 1)) (k' - v'.length) =
              choose (w'.length - v'.length) (k' - v'.length) := by
            have hw : w'.length - v'.length = (w'.length - (v'.length + 1)) + 1 := by omega
            have hk : k' - v'.length = (k' - (v'.length + 1)) + 1 := by omega
            rw [hw, hk, choose]
          rw [Nat.mul_add]
          have : choose (w'.length - (v'.length + 1)) (k' - (v'.length + 1)) * subseqCount (c :: v') w' +
              choose (w'.length - (v'.length + 1)) (k' - v'.length) * subseqCount (c :: v') w' =
              choose (w'.length - v'.length) (k' - v'.length) * subseqCount (c :: v') w' := by
            rw [← Nat.add_mul, hpas]
          omega
        · have hzc : subseqCount (c :: v') w' = 0 :=
            subseqCount_eq_zero_of_lt (c :: v') w' (by simp; omega)
          rw [hzc, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero]
      · have hvk_eq : k' = v'.length := by omega
        have hA2_zero : ((allWords q k').map (fun u' =>
            subseqCount (c :: v') u' * subseqCount u' w')).sum = 0 :=
          list_sum_map_eq_zero_nat _ _ (fun u' hu' => by
            have hlen := length_of_mem_allWords hu'
            rw [subseqCount_eq_zero_of_lt (c :: v') u' (by simp; omega), Nat.zero_mul])
        rw [hA2_zero, hvk_eq, Nat.sub_self]
        simp only [choose, Nat.one_mul, Nat.add_zero]

/-- Two words have the same `k`-deck if all length-`k` subsequence counts agree. -/
def DeckEq {q : Nat} (k : Nat) (w₁ w₂ : Word q) : Prop :=
  ∀ u : Word q, u.length = k → subseqCount u w₁ = subseqCount u w₂

/-- Length-`k` deck equality implies equality of the entire `≤ k`-deck (i.e. `EqMod (k + 1)`
    on the Magnus embedding) whenever `|w₁| = |w₂| ≥ k`. -/
theorem deckEq_implies_eqMod {q : Nat} (k : Nat) (w₁ w₂ : Word q)
    (hlen : w₁.length = w₂.length) (hk : k ≤ w₁.length) (hdeck : DeckEq k w₁ w₂) :
    Series.EqMod (k + 1) (magnus w₁) (magnus w₂) := by
  intro v hv
  have hvk : v.length ≤ k := Nat.lt_succ_iff.mp hv
  have h1 := manvel_identity w₁ k v hvk
  have h2 := manvel_identity w₂ k v hvk
  have hsum : ((allWords q k).map (fun u => subseqCount v u * subseqCount u w₁)).sum =
      ((allWords q k).map (fun u => subseqCount v u * subseqCount u w₂)).sum := by
    congr 1
    exact List.map_congr_left (fun u hu => by rw [hdeck u (length_of_mem_allWords hu)])
  rw [hsum, hlen] at h1
  have hmul : choose (w₂.length - v.length) (k - v.length) * subseqCount v w₁ =
      choose (w₂.length - v.length) (k - v.length) * subseqCount v w₂ := by
    omega
  have hpos : 0 < choose (w₂.length - v.length) (k - v.length) :=
    choose_pos (by omega)
  have hnat : subseqCount v w₁ = subseqCount v w₂ := Nat.eq_of_mul_eq_mul_left hpos hmul
  simp [magnus, hnat]

end UniversalKDeck
