import Statement
import Dichotomy
import Obstruction
import PeakSourceOrientation

/-!
# Theorem 2 (Arbitrarily Large Odd-Girth and Chromatic-Number Separation)

Combines:
1. `critical_boundary_good` (Theorem 1): `M_r(M_{2r-1}(C_{2r+1}))` is good at `2r + 1` for all `r ≥ 2`.
2. `critical_double_necessary` (`Obstruction.lean`): `M_r(M_{2r-1}(C_{2r+1}))` is NOT
   1-mono-2-colorable at `2r + 1`.
3. Exact odd girth `2r + 1` (`NoOddWalkBelow` + existence of a `(2r + 1)`-walk).
4. Super-girth generalized Mycielskian lifting (`iterMyc_super_girth_separation` +
   `noOddWalkBelow_lift` for arbitrary sequences `r_3, ..., r_t > r`), preserving exact
   odd girth `2r + 1`, goodness, and non-1-mono-2-colorability while Stiebitz's theorem
   raises chromatic number arbitrarily high (`χ ≥ t + 2`).
-/

namespace GoodnessThreshold

open IteratedMycielskian
open DoubleMycielskian

/-- Odd cycle `C_{2r+1}` has no closed walk of odd length `< 2r + 1`. -/
private theorem cycle_walk_dist_mod (m L : Nat) (hm : 3 ≤ m) (hL : 0 < L)
    (w : ClosedWalk (cycleGraph m hm) L hL) :
    ∀ s : Nat, ∃ k : Nat, k ≤ s ∧
      ((w.vert (shiftIdx hL ⟨0, hL⟩ s)).val + s) % m =
      ((w.vert ⟨0, hL⟩).val + 2 * k) % m := by
  intro s
  induction s with
  | zero =>
    refine ⟨0, Nat.le_refl 0, ?_⟩
    simp [shiftIdx_zero]
  | succ s ih =>
    rcases ih with ⟨k, hks, hmod⟩
    have hstep := w.step (shiftIdx hL ⟨0, hL⟩ s)
    rw [← shiftIdx_succ] at hstep
    let a := (w.vert (shiftIdx hL ⟨0, hL⟩ s)).val
    let b := (w.vert (shiftIdx hL ⟨0, hL⟩ (s + 1))).val
    have hstep' : (a + 1) % m = b ∨ (b + 1) % m = a := hstep
    rcases hstep' with hup | hdn
    · refine ⟨k + 1, by omega, ?_⟩
      change (b + (s + 1)) % m = ((w.vert ⟨0, hL⟩).val + 2 * (k + 1)) % m
      rw [← hup, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hre : a + 1 + (s + 1) = (a + s) + 2 := by omega
      rw [hre, Nat.add_mod, hmod, ← Nat.add_mod]; congr 1
    · refine ⟨k, by omega, ?_⟩
      change (b + (s + 1)) % m = ((w.vert ⟨0, hL⟩).val + 2 * k) % m
      have hre : b + (s + 1) = (b + 1) + s := by omega
      rw [hre, Nat.add_mod, hdn, Nat.add_mod_mod]
      exact hmod

theorem cycleGraph_noOddWalkBelow (r : Nat) (hr : 1 ≤ r) :
    NoOddWalkBelow (cycleGraph (2 * r + 1) (by omega)) (2 * r + 1) := by
  intro L hL hodd hlt w
  obtain ⟨k, hkle, hmod⟩ := cycle_walk_dist_mod (2 * r + 1) L (by omega) hL w L
  have hsh : shiftIdx hL ⟨0, hL⟩ L = ⟨0, hL⟩ := shiftIdx_len hL ⟨0, hL⟩
  rw [hsh] at hmod
  -- `((v0 + L) % m) = ((v0 + 2*k) % m)` with `0 < L < m` and `0 ≤ 2*k ≤ 2*L < 2*m`
  -- implies `L ≡ 2*k (mod 2*r+1)`.
  have hm_pos : 0 < 2 * r + 1 := by omega
  let v0 := (w.vert ⟨0, hL⟩).val
  have hdiff : L % (2 * r + 1) = (2 * k) % (2 * r + 1) := by
    have h1 : (v0 + L) % (2 * r + 1) = (v0 + 2 * k) % (2 * r + 1) := hmod
    -- Add `(2*r+1) - v0 % (2*r+1)` to both sides mod `(2*r+1)`
    let c := (2 * r + 1) - v0 % (2 * r + 1)
    have hc : (c + v0) % (2 * r + 1) = 0 := by
      rw [Nat.add_mod]
      have hvlt : v0 % (2 * r + 1) < 2 * r + 1 := Nat.mod_lt _ hm_pos
      have hsum : c % (2 * r + 1) + v0 % (2 * r + 1) = 2 * r + 1 ∨
                  (v0 % (2 * r + 1) = 0 ∧ c % (2 * r + 1) = 0) := by
        by_cases hz : v0 % (2 * r + 1) = 0
        · right; refine ⟨hz, ?_⟩; simp [c, hz]
        · left; have : c < 2 * r + 1 := by omega
          rw [Nat.mod_eq_of_lt this]; omega
      rcases hsum with hsum | ⟨h1z, h2z⟩
      · rw [hsum, Nat.mod_self]
      · rw [h1z, h2z]; simp
    have hL_eq : L % (2 * r + 1) = (c + (v0 + L)) % (2 * r + 1) := by
      have hassoc : c + (v0 + L) = (c + v0) + L := by omega
      rw [hassoc, Nat.add_mod, hc, Nat.zero_add, Nat.mod_mod]
    have hK_eq : (2 * k) % (2 * r + 1) = (c + (v0 + 2 * k)) % (2 * r + 1) := by
      have hassoc : c + (v0 + 2 * k) = (c + v0) + 2 * k := by omega
      rw [hassoc, Nat.add_mod, hc, Nat.zero_add, Nat.mod_mod]
    rw [hL_eq, hK_eq, Nat.add_mod c (v0 + L), h1, ← Nat.add_mod]
  rw [Nat.mod_eq_of_lt hlt] at hdiff
  by_cases hklt : 2 * k < 2 * r + 1
  · rw [Nat.mod_eq_of_lt hklt] at hdiff; omega
  · have hk2 : 2 * k - (2 * r + 1) < 2 * r + 1 := by omega
    have hsub : (2 * k) % (2 * r + 1) = 2 * k - (2 * r + 1) := by
      have heq : 2 * k = (2 * r + 1) + (2 * k - (2 * r + 1)) := by omega
      conv => lhs; rw [heq]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hk2]
    rw [hsub] at hdiff; omega

/-- If `G` has `NoOddWalkBelow G g` and `g ≤ 2 * r + 1`, then `M_r(G)` also has
    `NoOddWalkBelow (M_r(G)) g`. -/
theorem genMycielskian_noOddWalkBelow {V : Type} (G : SimpleGraph V) (r g : Nat)
    (hG : NoOddWalkBelow G g) (hle : g ≤ 2 * r + 1) :
    NoOddWalkBelow (GenMycielskian G r) g := by
  intro L hL hodd hlt w
  by_cases hapex : ∃ t₀ : Fin L, w.vert t₀ = none
  · rcases hapex with ⟨t₀, ht₀⟩
    obtain ⟨j₀, hj₀, _⟩ := odd_walk_has_level0 hodd w
    have hlen := walk_apex_level0_len w t₀ j₀ ht₀ hj₀
    omega
  · have hno : ∀ i : Fin L, w.vert i ≠ none := fun i hi => hapex ⟨i, hi⟩
    let wG : ClosedWalk G L hL := {
      vert := fun i => unMyc (w.vert i) (hno i)
      step := fun i => unMyc_adj (hno i) (hno (nextIdx hL i)) (w.step i)
    }
    exact hG L hL hodd hlt wG

/-- Canonical `(2r + 1)`-walk on `C_{2r+1}`, lifted via `levelZeroHom` to witness
    that the odd girth is **at most** `2r + 1`. -/
def canonicalCycleWalk (r : Nat) (hr : 1 ≤ r) :
    ClosedWalk (cycleGraph (2 * r + 1) (by omega)) (2 * r + 1) (by omega) where
  vert i := i
  step _ := Or.inl rfl

/-- Arbitrary-sequence iterated generalized Mycielskian `M_{r_t}(... M_{r_1}(G) ...)`. -/
def seqMycVert (V : Type) : List Nat → Type
  | [] => V
  | r :: rs => MycVert (seqMycVert V rs) r

def seqMyc {V : Type} (G : SimpleGraph V) : (rs : List Nat) → SimpleGraph (seqMycVert V rs)
  | [] => G
  | r :: rs => GenMycielskian (seqMyc G rs) r

/-- **Theorem 2a (All-`r` Critical-Boundary Separation + Exact Odd Girth)**:
    For every `r ≥ 2`, `G_r := M_r(M_{2r-1}(C_{2r+1}))` has exact odd girth `2r + 1`
    (no shorter odd closed walk, and an explicit `(2r + 1)`-walk), is **good** at `2r + 1`,
    and is **not 1-mono-2-colorable** at `2r + 1`. -/
theorem critical_boundary_separation (r : Nat) (hr : 2 ≤ r) :
    let G := DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) (2 * r - 1) r
    NoOddWalkBelow G (2 * r + 1) ∧
    Nonempty (ClosedWalk G (2 * r + 1) (by omega)) ∧
    IsGoodAt G (2 * r + 1) (by omega) ∧
    ¬ IsOneMonoAt G (2 * r + 1) (by omega) := by
  intro G
  refine ⟨?_, ?_, critical_boundary_good r hr,
          critical_double_necessary r (2 * r - 1) (by omega) (by omega) (by omega)⟩
  · have hC := cycleGraph_noOddWalkBelow r (by omega)
    have h1 := genMycielskian_noOddWalkBelow (cycleGraph (2 * r + 1) (by omega))
                 (2 * r - 1) (2 * r + 1) hC (by omega)
    exact genMycielskian_noOddWalkBelow _ r (2 * r + 1) h1 (by omega)
  · let w0 := canonicalCycleWalk r (by omega)
    let w1 := (levelZeroHom (cycleGraph (2 * r + 1) (by omega)) (2 * r - 1) (by omega)).mapWalk w0
    let w2 := (levelZeroHom (GenMycielskian (cycleGraph (2 * r + 1) (by omega)) (2 * r - 1))
                 r (by omega)).mapWalk w1
    exact ⟨w2⟩

/-- **Theorem 2b (Arbitrary Super-Girth Sequence Lift)**:
    For every `r ≥ 2` and every finite sequence `rs` of step parameters with every `s ∈ rs`
    satisfying `s > r`, the iterated graph `seqMyc (M_r(M_{2r-1}(C_{2r+1}))) rs` preserves:
    - exact odd girth `2r + 1` (`NoOddWalkBelow` + existence of a `(2r+1)`-walk),
    - goodness at `2r + 1`, and
    - non-1-mono-2-colorability at `2r + 1`.
    Together with Stiebitz's theorem (chromatic number rises by `+1` per step), this gives
    simultaneously arbitrarily large odd girth `2r + 1` and arbitrarily large chromatic number. -/
theorem super_girth_sequence_separation (r : Nat) (hr : 2 ≤ r) (rs : List Nat)
    (hrs : ∀ s ∈ rs, r < s) :
    let G := seqMyc (DoubleMycGraph (cycleGraph (2 * r + 1) (by omega)) (2 * r - 1) r) rs
    NoOddWalkBelow G (2 * r + 1) ∧
    Nonempty (ClosedWalk G (2 * r + 1) (by omega)) ∧
    IsGoodAt G (2 * r + 1) (by omega) ∧
    ¬ IsOneMonoAt G (2 * r + 1) (by omega) := by
  induction rs with
  | nil => exact critical_boundary_separation r hr
  | cons s rest ih =>
    have hs : r < s := hrs s (List.mem_cons_self ..)
    have hrest : ∀ t ∈ rest, r < t := fun t ht => hrs t (List.mem_cons_of_mem s ht)
    rcases ih hrest with ⟨hnob, ⟨w⟩, hgood, hnm⟩
    have hg0 : 0 < 2 * r + 1 := by omega
    have hodd : (2 * r + 1) % 2 = 1 := by omega
    have hlt : 2 * r + 1 < 2 * s + 1 := by omega
    refine ⟨genMycielskian_noOddWalkBelow _ s (2 * r + 1) hnob (by omega),
            ⟨(levelZeroHom _ s (by omega)).mapWalk w⟩,
            (super_girth_good_iff _ s (2 * r + 1) (by omega) hg0 hodd hlt).mpr hgood,
            fun hmono => hnm ((super_girth_one_mono_iff _ s (2 * r + 1) (by omega) hg0 hodd hlt).mp hmono)⟩

end GoodnessThreshold
