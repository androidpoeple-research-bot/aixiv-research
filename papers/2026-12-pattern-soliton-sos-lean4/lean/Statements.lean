/-!
# Statements.lean — Clean Mathematical Specifications for `nlin.PS` Lattice Models

Pure Lean 4 `Init` (zero Mathlib, zero external dependencies).
This file contains ONLY:
1. The standard algebraic structure `OrderedCommRing` (instantiated by `Int`, `Rat`, `Real`).
2. Exact definitions of the three canonical `nlin.PS` lattice energy functionals:
   - Model 1A: 1D Discrete Swift–Hohenberg (Brazovskii) functional (`c = 3, γ = 1`)
   - Model 1B: 2D Discrete Swift–Hohenberg functional on the square lattice (`c = 4, γ = 1`)
   - Model 2:  Discrete `φ⁴` Kink (polynomial Frenkel–Kontorova) soliton lattice
3. All 15 certified lower-bound theorem statements, completely free of SOS or certificate data.
-/

namespace NlinPsSos

/-- A torsion-free ordered commutative ring (satisfied by `ℤ`, `ℚ`, `ℝ`). -/
class OrderedCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  add_comm : ∀ a b : R, add a b = add b a
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_neg_cancel : ∀ a : R, add a (neg a) = zero
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  add_le_add_left : ∀ a b c : R, le a b → le (add c a) (add c b)
  sq_nonneg : ∀ a : R, le zero (mul a a)
  mul_nonneg : ∀ a b : R, le zero a → le zero b → le zero (mul a b)
  zero_le_one : le zero one
  nat_cancel_le : ∀ (n : Nat), 0 < n → ∀ a b : R,
    le (mul (Nat.rec zero (fun _ acc => add acc one) n) a)
       (mul (Nat.rec zero (fun _ acc => add acc one) n) b) → le a b

namespace OrderedCommRing

variable {R : Type} [OrderedCommRing R]

def sub (a b : R) : R := add a (neg b)

def ofNat : Nat → R
  | 0 => zero
  | n + 1 => add (ofNat n) one

def ofInt : Int → R
  | Int.ofNat n => ofNat n
  | Int.negSucc n => neg (ofNat (n + 1))

def pow (x : R) : Nat → R
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Finite sum `∑_{k=0}^{n-1} f k`. -/
def sumNat : (n : Nat) → (Nat → R) → R
  | 0, _ => zero
  | n + 1, f => add (sumNat n f) (f n)

end OrderedCommRing

/-- Standard instance confirming `OrderedCommRing` is satisfied by `Int`. -/
instance : OrderedCommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  le := (· ≤ ·)
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le_refl := Int.le_refl
  le_trans := @Int.le_trans
  add_le_add_left := fun _ _ c h => Int.add_le_add_left h c
  sq_nonneg := fun a => by
    cases a with
    | ofNat n => exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
    | negSucc n =>
      have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
        show Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1))
        exact Int.negSucc_mul_negSucc n n
      rw [h]
      exact Int.natCast_nonneg _
  mul_nonneg := fun _ _ ha hb => Int.mul_nonneg ha hb
  zero_le_one := by decide
  nat_cancel_le := by
    intro n hn a b h
    have hof : ∀ k : Nat, (Nat.rec (0 : Int) (fun _ acc => acc + 1) k) = (k : Int) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        show (Nat.rec (0 : Int) (fun _ acc => acc + 1) k) + 1 = ((k + 1 : Nat) : Int)
        rw [ih]; omega
    rw [hof n] at h
    have hpos : (0 : Int) < (n : Int) := by omega
    exact Int.le_of_mul_le_mul_left h hpos

section EnergyFunctionals

open OrderedCommRing

variable {R : Type} [OrderedCommRing R]

-- ============================================================================
-- Model 1A: 1D Discrete Swift–Hohenberg (Brazovskii), c = 3, γ = 1
-- ============================================================================

/-- Cleared-denominator local energy density `12 * r_den * e_1D(x, y, z)` where
    `e_1D(x, y, z) = (1/2)(x + y + z)^2 - (r/2) y^2 - (1/3) y^3 + (1/4) y^4` with `r = r_num / r_den`. -/
def sh1dLocal (r_num r_den : Int) (x y z : R) : R :=
  let s := add (add x y) z
  let t1 := mul (ofInt (6 * r_den)) (mul s s)
  let t2 := mul (ofInt (-6 * r_num)) (pow y 2)
  let t3 := mul (ofInt (-4 * r_den)) (pow y 3)
  let t4 := mul (ofInt (3 * r_den)) (pow y 4)
  add (add (add t1 t2) t3) t4

/-- Total periodic 1D Swift–Hohenberg energy `12 * r_den * ∑_{j=0}^{N-1} e_1D(u_{j-1}, u_j, u_{j+1})`
    on `ℤ / Nℤ` for arbitrary `N > 0`. -/
def sh1dTotal (N : Nat) (hN : 0 < N) (r_num r_den : Int) (u : Fin N → R) : R :=
  sumNat N (fun j =>
    let jm : Fin N := ⟨(j + N - 1) % N, Nat.mod_lt _ hN⟩
    let jc : Fin N := ⟨j % N, Nat.mod_lt _ hN⟩
    let jp : Fin N := ⟨(j + 1) % N, Nat.mod_lt _ hN⟩
    sh1dLocal r_num r_den (u jm) (u jc) (u jp))

/-- Universal lower-bound statement for Model 1A:
    For any ordered commutative ring `R`, any periodic size `N > 0`, and any configuration `u : Fin N → R`,
    `e_den * (12 * r_den * ∑ e_1D) ≥ 12 * r_den * e_num * N`,
    equivalently `(1/N) ∑ e_1D ≥ e_num / e_den`. -/
def SH1DBoundStmt (r_num r_den e_num e_den : Int) : Prop :=
  ∀ {R : Type} [OrderedCommRing R] (N : Nat) (hN : 0 < N) (u : Fin N → R),
    le (mul (ofInt (12 * r_den * e_num)) (ofNat N))
       (mul (ofInt e_den) (sh1dTotal N hN r_num r_den u))

-- ============================================================================
-- Model 1B: 2D Discrete Swift–Hohenberg (Square Lattice), c = 4, γ = 1
-- ============================================================================

/-- Cleared-denominator local energy density `12 * r_den * e_2D(u_c, u_e, u_w, u_n, u_s)` where
    `e_2D = (1/2)(u_e + u_w + u_n + u_s)^2 - (r/2) u_c^2 - (1/3) u_c^3 + (1/4) u_c^4`. -/
def sh2dLocal (r_num r_den : Int) (uc ue uw un us : R) : R :=
  let s := add (add ue uw) (add un us)
  let t1 := mul (ofInt (6 * r_den)) (mul s s)
  let t2 := mul (ofInt (-6 * r_num)) (pow uc 2)
  let t3 := mul (ofInt (-4 * r_den)) (pow uc 3)
  let t4 := mul (ofInt (3 * r_den)) (pow uc 4)
  add (add (add t1 t2) t3) t4

/-- Total periodic 2D Swift–Hohenberg energy on `(ℤ / Nx ℤ) × (ℤ / Ny ℤ)`. -/
def sh2dTotal (Nx Ny : Nat) (hNx : 0 < Nx) (hNy : 0 < Ny) (r_num r_den : Int)
    (u : Fin Nx → Fin Ny → R) : R :=
  sumNat Nx (fun i =>
    let ic : Fin Nx := ⟨i % Nx, Nat.mod_lt _ hNx⟩
    let ie : Fin Nx := ⟨(i + 1) % Nx, Nat.mod_lt _ hNx⟩
    let iw : Fin Nx := ⟨(i + Nx - 1) % Nx, Nat.mod_lt _ hNx⟩
    sumNat Ny (fun j =>
      let jc : Fin Ny := ⟨j % Ny, Nat.mod_lt _ hNy⟩
      let jn : Fin Ny := ⟨(j + 1) % Ny, Nat.mod_lt _ hNy⟩
      let js : Fin Ny := ⟨(j + Ny - 1) % Ny, Nat.mod_lt _ hNy⟩
      sh2dLocal r_num r_den (u ic jc) (u ie jc) (u iw jc) (u ic jn) (u ic js)))

/-- Universal lower-bound statement for Model 1B:
    `(1 / (Nx * Ny)) ∑_{i,j} e_2D ≥ e_num / e_den` for all `Nx, Ny > 0`. -/
def SH2DBoundStmt (r_num r_den e_num e_den : Int) : Prop :=
  ∀ {R : Type} [OrderedCommRing R] (Nx Ny : Nat) (hNx : 0 < Nx) (hNy : 0 < Ny)
    (u : Fin Nx → Fin Ny → R),
    le (mul (ofInt (12 * r_den * e_num)) (mul (ofNat Nx) (ofNat Ny)))
       (mul (ofInt e_den) (sh2dTotal Nx Ny hNx hNy r_num r_den u))

-- ============================================================================
-- Model 2: Discrete φ⁴ Kink (Polynomial Frenkel–Kontorova) Soliton Lattice
-- ============================================================================

/-- Total discrete `φ⁴` kink energy `12 * k_den * H_{φ⁴}(L, κ, u)` on a chain of length `L + 2`
    (sites `0, 1, ..., L + 1`) with `κ = k_num / k_den`:
    `H_{φ⁴} = ∑_{j=0}^{L} (κ/2)(u_{j+1} - u_j)^2 + ∑_{j=0}^{L+1} (1/4)(u_j^2 - 1)^2`. -/
def phi4KinkTotal (L : Nat) (k_num k_den : Int) (u : Nat → R) : R :=
  let gradSum := sumNat (L + 1) (fun j =>
    let d := sub (u (j + 1)) (u j)
    mul (ofInt (6 * k_num)) (mul d d))
  let potSum := sumNat (L + 2) (fun j =>
    let v := sub (pow (u j) 2) one
    mul (ofInt (3 * k_den)) (mul v v))
  add gradSum potSum

/-- Universal discrete Bogomol'nyi lower-bound statement for Model 2:
    For any ordered commutative ring `R`, any chain parameter `L ≥ 1`, and any kink configuration
    satisfying pinned vacuum boundaries `u 0 = -1, u 1 = -1, u L = 1, u (L + 1) = 1`,
    `e_den * (12 * k_den * H_{φ⁴}) ≥ 12 * k_den * e_num`,
    equivalently `H_{φ⁴}[u] ≥ e_num / e_den`. -/
def Phi4KinkBoundStmt (k_num k_den e_num e_den : Int) : Prop :=
  ∀ {R : Type} [OrderedCommRing R] (L : Nat) (_hL : 1 ≤ L) (u : Nat → R),
    u 0 = neg one → u 1 = neg one → u L = one → u (L + 1) = one →
    le (ofInt (12 * k_den * e_num))
       (mul (ofInt e_den) (phi4KinkTotal L k_num k_den u))

-- ============================================================================
-- All 15 Certified Theorem Specifications
-- ============================================================================

-- Model 1A: 1D Discrete Swift–Hohenberg (c = 3, γ = 1)
def stmt_sh1d_r_neg1_5 : Prop := SH1DBoundStmt (-1) 5 0 1
def stmt_sh1d_r_0      : Prop := SH1DBoundStmt 0 1 (-1) 125
def stmt_sh1d_r_1_2    : Prop := SH1DBoundStmt 1 2 (-27) 200
def stmt_sh1d_r_1      : Prop := SH1DBoundStmt 1 1 (-3) 8
def stmt_sh1d_r_2      : Prop := SH1DBoundStmt 2 1 (-7) 6

-- Model 1B: 2D Discrete Swift–Hohenberg (c = 4, γ = 1)
def stmt_sh2d_r_neg1_4 : Prop := SH2DBoundStmt (-1) 4 0 1
def stmt_sh2d_r_0      : Prop := SH2DBoundStmt 0 1 (-3) 200
def stmt_sh2d_r_1_2    : Prop := SH2DBoundStmt 1 2 (-67) 500
def stmt_sh2d_r_2      : Prop := SH2DBoundStmt 2 1 (-251) 200
def stmt_sh2d_r_4      : Prop := SH2DBoundStmt 4 1 (-227) 50

-- Model 2: Discrete φ⁴ Kink (Polynomial Frenkel–Kontorova)
def stmt_kink_kappa_1_4 : Prop := Phi4KinkBoundStmt 1 4 73 200
def stmt_kink_kappa_1_2 : Prop := Phi4KinkBoundStmt 1 2 589 1000
def stmt_kink_kappa_1   : Prop := Phi4KinkBoundStmt 1 1 891 1000
def stmt_kink_kappa_2   : Prop := Phi4KinkBoundStmt 2 1 13 10
def stmt_kink_kappa_4   : Prop := Phi4KinkBoundStmt 4 1 1863 1000


-- ============================================================================
-- Model 2B: Site-Centered Odd φ⁴ Kink & Peierls–Nabarro Barrier Specifications
-- ============================================================================

/-- Cleared-denominator total discrete `φ⁴` site-centered odd kink energy `12 * k_den * H_{φ⁴}^{site}`
    on half-line sites `u 0, u 1, ..., u L` (`u 0 = 0`, `u (-j) = -u j`, `u L = 1`):
    `H_{φ⁴}^{site} = 2 * [1/8 + ∑_{j=0}^{L-1} (κ/2)(u_{j+1} - u_j)^2 + ∑_{j=1}^{L-1} (1/4)(u_j^2 - 1)^2]`. -/
def phi4SiteTotal (L : Nat) (k_num k_den : Int) (u : Nat → R) : R :=
  let gradSum := sumNat L (fun j =>
    let d := sub (u (j + 1)) (u j)
    mul (ofInt (12 * k_num)) (mul d d))
  let potSum := add (ofInt (3 * k_den)) (sumNat (L - 1) (fun j =>
    let v := sub (pow (u (j + 1)) 2) one
    mul (ofInt (6 * k_den)) (mul v v)))
  add gradSum potSum

/-- Universal site-centered odd kink lower-bound statement for Model 2B:
    For any ordered commutative ring `R`, any `L ≥ 1`, and any half-line configuration
    with `u 0 = 0` and `u L = 1`, `H_{φ⁴}^{site}[u] ≥ e_num / e_den`. -/
def Phi4SiteKinkBoundStmt (k_num k_den e_num e_den : Int) : Prop :=
  ∀ {R : Type} [OrderedCommRing R] (L : Nat) (_hL : 1 ≤ L) (u : Nat → R),
    u 0 = zero → u L = one →
    le (ofInt (12 * k_den * e_num))
       (mul (ofInt e_den) (phi4SiteTotal L k_num k_den u))

def stmt_site_kink_kappa_1_4 : Prop := Phi4SiteKinkBoundStmt 1 4 2361 5000
def stmt_site_kink_kappa_1_2 : Prop := Phi4SiteKinkBoundStmt 1 2 6507 10000
def stmt_site_kink_kappa_1   : Prop := Phi4SiteKinkBoundStmt 1 1 1853 2000

/-- Exact cleared-denominator integer energy `4 * D^4 * k_den * H_{φ⁴}[ns / D]`
    for an explicit rational kink profile `ns / D` (`ns : List Int`). -/
def kinkScaledEnergyNum (k_num k_den D : Int) (ns : List Int) : Int :=
  let grad := (ns.zip (ns.drop 1)).foldl
    (fun acc p => acc + 2 * k_num * D * D * (p.2 - p.1) * (p.2 - p.1)) 0
  let pot := ns.foldl
    (fun acc a => acc + k_den * (a * a - D * D) * (a * a - D * D)) 0
  grad + pot

/-- Exact rational upper-bound statement `E_{bond,UB}^2 < (8/9) * κ = E_{cont}^2`
    certified directly from an explicit profile `ns / D` with pinned vacuum ends `±D`. -/
def BondSubContStmt (k_num k_den D : Int) (ns : List Int) : Prop :=
  ns.head? = some (-D) ∧ ns.getLast? = some D ∧
  let s := kinkScaledEnergyNum k_num k_den D ns
  9 * s * s < 8 * k_num * k_den * (4 * D * D * D * D) * (4 * D * D * D * D)

/-- Strict Peierls–Nabarro barrier positivity statement `E_{bond,UB} < E_{site,LB}`
    (so combined with `Phi4SiteKinkBoundStmt`, `ΔE_{PN} = E_{site} - E_{bond} > 0`). -/
def PeierlsNabarroPosStmt (k_num k_den e_num e_den D : Int) (ns : List Int) : Prop :=
  ns.head? = some (-D) ∧ ns.getLast? = some D ∧
  let s := kinkScaledEnergyNum k_num k_den D ns
  e_den * s < 4 * D * D * D * D * k_den * e_num

end EnergyFunctionals

end NlinPsSos
