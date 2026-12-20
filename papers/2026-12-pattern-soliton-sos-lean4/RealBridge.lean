import Mathlib.Data.Real.Basic
import Statements
import Proofs

/-!
# RealBridge.lean — Targeted Tier-C `ℝ` Instantiation for `NlinPsSos`

Imports ONLY the single leaf module `Mathlib.Data.Real.Basic` (zero umbrella `import Mathlib`)
to instantiate `NlinPsSos.OrderedCommRing ℝ`, rigorously specializing all 18 pure-kernel
lower-bound theorems from `lean/Proofs.lean` directly to the real numbers `ℝ`.
-/

namespace NlinPsSos

private theorem natRec_eq_natCast_real (k : Nat) :
    (Nat.rec (0 : ℝ) (fun _ acc => acc + 1) k) = (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (Nat.rec (0 : ℝ) (fun _ acc => acc + 1) k) + 1 = ((k + 1 : Nat) : ℝ)
    rw [ih, Nat.cast_succ]

/-- Canonical `OrderedCommRing` instance for the real numbers `ℝ`. -/
noncomputable instance : OrderedCommRing ℝ where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  le := (· ≤ ·)
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  left_distrib := mul_add
  le_refl := le_refl
  le_trans := fun _ _ _ hab hbc => le_trans hab hbc
  add_le_add_left := fun _ _ c h => add_le_add (le_refl c) h
  sq_nonneg := fun a => mul_self_nonneg a
  mul_nonneg := fun _ _ ha hb => mul_nonneg ha hb
  zero_le_one := zero_le_one
  nat_cancel_le := by
    intro n hn a b h
    rw [natRec_eq_natCast_real n] at h
    exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr hn)

-- Direct real-number instantiations of all 18 certified SOS lower-bound theorems
theorem sh1d_r_neg1_5_real (N : Nat) (hN : 0 < N) (u : Fin N → ℝ) :=
  sh1d_r_neg1_5_bound (R := ℝ) N hN u
theorem sh1d_r_0_real (N : Nat) (hN : 0 < N) (u : Fin N → ℝ) :=
  sh1d_r_0_bound (R := ℝ) N hN u
theorem sh1d_r_1_2_real (N : Nat) (hN : 0 < N) (u : Fin N → ℝ) :=
  sh1d_r_1_2_bound (R := ℝ) N hN u
theorem sh1d_r_1_real (N : Nat) (hN : 0 < N) (u : Fin N → ℝ) :=
  sh1d_r_1_bound (R := ℝ) N hN u
theorem sh1d_r_2_real (N : Nat) (hN : 0 < N) (u : Fin N → ℝ) :=
  sh1d_r_2_bound (R := ℝ) N hN u

theorem sh2d_r_neg1_4_real (Nx Ny : Nat) (hNx : 0 < Nx) (hNy : 0 < Ny) (u : Fin Nx → Fin Ny → ℝ) :=
  sh2d_r_neg1_4_bound (R := ℝ) Nx Ny hNx hNy u
theorem sh2d_r_0_real (Nx Ny : Nat) (hNx : 0 < Nx) (hNy : 0 < Ny) (u : Fin Nx → Fin Ny → ℝ) :=
  sh2d_r_0_bound (R := ℝ) Nx Ny hNx hNy u
theorem sh2d_r_1_2_real (Nx Ny : Nat) (hNx : 0 < Nx) (hNy : 0 < Ny) (u : Fin Nx → Fin Ny → ℝ) :=
  sh2d_r_1_2_bound (R := ℝ) Nx Ny hNx hNy u
theorem sh2d_r_2_real (Nx Ny : Nat) (hNx : 0 < Nx) (hNy : 0 < Ny) (u : Fin Nx → Fin Ny → ℝ) :=
  sh2d_r_2_bound (R := ℝ) Nx Ny hNx hNy u
theorem sh2d_r_4_real (Nx Ny : Nat) (hNx : 0 < Nx) (hNy : 0 < Ny) (u : Fin Nx → Fin Ny → ℝ) :=
  sh2d_r_4_bound (R := ℝ) Nx Ny hNx hNy u

theorem kink_kappa_1_4_real (L : Nat) (hL : 1 ≤ L) (u : Nat → ℝ) :=
  kink_kappa_1_4_bound (R := ℝ) L hL u
theorem kink_kappa_1_2_real (L : Nat) (hL : 1 ≤ L) (u : Nat → ℝ) :=
  kink_kappa_1_2_bound (R := ℝ) L hL u
theorem kink_kappa_1_real (L : Nat) (hL : 1 ≤ L) (u : Nat → ℝ) :=
  kink_kappa_1_bound (R := ℝ) L hL u
theorem kink_kappa_2_real (L : Nat) (hL : 1 ≤ L) (u : Nat → ℝ) :=
  kink_kappa_2_bound (R := ℝ) L hL u
theorem kink_kappa_4_real (L : Nat) (hL : 1 ≤ L) (u : Nat → ℝ) :=
  kink_kappa_4_bound (R := ℝ) L hL u

theorem site_kink_kappa_1_4_real (L : Nat) (hL : 1 ≤ L) (u : Nat → ℝ) :=
  site_kink_kappa_1_4_bound (R := ℝ) L hL u
theorem site_kink_kappa_1_2_real (L : Nat) (hL : 1 ≤ L) (u : Nat → ℝ) :=
  site_kink_kappa_1_2_bound (R := ℝ) L hL u
theorem site_kink_kappa_1_real (L : Nat) (hL : 1 ≤ L) (u : Nat → ℝ) :=
  site_kink_kappa_1_bound (R := ℝ) L hL u

#print axioms site_kink_kappa_1_4_real
#print axioms sh1d_r_2_real
#print axioms sh2d_r_4_real

end NlinPsSos
