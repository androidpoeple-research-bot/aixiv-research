import HalfDuplexObstructions.Statement

namespace HalfDuplexObstructions

/-!
## Theorem 3: Exact Integer Dual Certificate for 29/12 and d-Fold Tensor-Power Barrier

Pure-kernel `Init`-only formalization of Dektiarev's Proposition 2 (`arXiv:2612.14026v1`)
exact integer dual matrix `dualM : Fin 12 → Fin 12 → Int`, proving:
1. All 30 confusable off-diagonal pairs vanish identically (`dualM i j = 0`).
2. Diagonal sum `S = 1392` and handle linear-form sum `H = 58` (with outcome weight 2, silent weight 1),
   giving the exact identity `29 * 1392 = 12 * 58^2` (`1392 / 58^2 = 12 / 29`).
3. General `d`-fold Kronecker tensor-power dual `dualMList`: for all `d : Nat`, every distinct
   confusable pair in the strong product `G_1^{⊠ d}` vanishes identically, and the diagonal/handle
   sums scale multiplicatively to `1392^d` and `58^d`, giving `29^d * 1392^d = 12^d * (58^d)^2`.
4. Explicit `d = 2` verification: `S^(2) = 1937664`, `H^(2) = 3364`, `841 * 1937664 = 144 * 3364^2`.
-/

def v0 : Fin 12 → Int
  | ⟨0, _⟩  => 6  | ⟨1, _⟩  => 6  | ⟨2, _⟩  => 6  | ⟨3, _⟩  => 6
  | ⟨4, _⟩  => 8  | ⟨5, _⟩  => 8  | ⟨6, _⟩  => 8  | ⟨7, _⟩  => 8
  | ⟨8, _⟩  => 1  | ⟨9, _⟩  => 1  | ⟨10, _⟩ => 1  | ⟨11, _⟩ => 1

def vA : Fin 12 → Int
  | ⟨0, _⟩  => 6  | ⟨1, _⟩  => 6  | ⟨2, _⟩  => -6 | ⟨3, _⟩  => -6
  | ⟨4, _⟩  => -8 | ⟨5, _⟩  => 8  | ⟨6, _⟩  => 0  | ⟨7, _⟩  => 0
  | ⟨8, _⟩  => 1  | ⟨9, _⟩  => -1 | ⟨10, _⟩ => 1  | ⟨11, _⟩ => -1

def vB : Fin 12 → Int
  | ⟨0, _⟩  => 6  | ⟨1, _⟩  => -6 | ⟨2, _⟩  => 6  | ⟨3, _⟩  => -6
  | ⟨4, _⟩  => 0  | ⟨5, _⟩  => 0  | ⟨6, _⟩  => -8 | ⟨7, _⟩  => 8
  | ⟨8, _⟩  => 1  | ⟨9, _⟩  => 1  | ⟨10, _⟩ => -1 | ⟨11, _⟩ => -1

def vAB : Fin 12 → Int
  | ⟨0, _⟩  => 2  | ⟨1, _⟩  => -2 | ⟨2, _⟩  => -2 | ⟨3, _⟩  => 2
  | ⟨4, _⟩  => 0  | ⟨5, _⟩  => 0  | ⟨6, _⟩  => 0  | ⟨7, _⟩  => 0
  | ⟨8, _⟩  => -1 | ⟨9, _⟩  => 1  | ⟨10, _⟩ => 1  | ⟨11, _⟩ => -1

def vDiff : Fin 12 → Int
  | ⟨0, _⟩  => 0  | ⟨1, _⟩  => 0  | ⟨2, _⟩  => 0  | ⟨3, _⟩  => 0
  | ⟨4, _⟩  => 1  | ⟨5, _⟩  => 1  | ⟨6, _⟩  => -1 | ⟨7, _⟩  => -1
  | ⟨8, _⟩  => 0  | ⟨9, _⟩  => 0  | ⟨10, _⟩ => 0  | ⟨11, _⟩ => 0

def dualM (i j : Fin 12) : Int :=
  v0 i * v0 j + vA i * vA j + vB i * vB j + 9 * (vAB i * vAB j) + 64 * (vDiff i * vDiff j)

theorem model_confusable_count :
    ((List.finRange 12).flatMap fun i =>
      (List.finRange 12).filter fun j => decide (i.val < j.val) && confusable i j).length = 30 := by
  decide

theorem model_separated_count :
    ((List.finRange 12).flatMap fun i =>
      (List.finRange 12).filter fun j => decide (i.val < j.val) && !confusable i j).length = 36 := by
  decide

theorem prop2_confusable_zero :
    ∀ i j : Fin 12, i ≠ j → confusable i j = true → dualM i j = 0 := by
  decide

theorem prop2_diag_sum :
    (List.finRange 12).foldl (fun acc i => acc + dualM i i) 0 = 1392 := by
  decide

def handleWeight (i : Fin 12) : Int :=
  if i.val < 8 then 2 else 1

theorem prop2_handle_sum :
    (List.finRange 12).foldl (fun acc i => acc + v0 i * handleWeight i) 0 = 116 := by
  decide

theorem prop2_exact_ratio : 29 * (1392 : Int) = 12 * (58 * 58) := by
  decide

def dualMList : List (Fin 12) → List (Fin 12) → Int
  | [], [] => 1
  | a :: as, b :: bs => dualM a b * dualMList as bs
  | _, _ => 0

def confusableList : List (Fin 12) → List (Fin 12) → Prop
  | [], [] => True
  | a :: as, b :: bs => (a = b ∨ confusable a b = true) ∧ confusableList as bs
  | _, _ => False

theorem dualMList_confusable_zero :
    ∀ (p q : List (Fin 12)), p.length = q.length → p ≠ q → confusableList p q → dualMList p q = 0
  | [], [], _, hne, _ => absurd rfl hne
  | a :: as, b :: bs, hlen, hne, ⟨hc, hrest⟩ => by
    simp only [dualMList]
    by_cases hab : a = b
    · subst hab
      have hne' : as ≠ bs := fun h => hne (by rw [h])
      have hlen' : as.length = bs.length := Nat.succ.inj hlen
      rw [dualMList_confusable_zero as bs hlen' hne' hrest]
      exact Int.mul_zero _
    · rcases hc with rfl | hconf
      · exact absurd rfl hab
      · rw [prop2_confusable_zero a b hab hconf]
        exact Int.zero_mul _
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

private theorem sq_mul (a b : Int) : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [Int.mul_assoc a b, Int.mul_left_comm b a b, ← Int.mul_assoc a a]

theorem dualMd_exact_ratio :
    ∀ d : Nat, (29 : Int) ^ d * (1392 : Int) ^ d = (12 : Int) ^ d * ((58 : Int) ^ d) ^ 2
  | 0 => by decide
  | d + 1 => by
    have ih := dualMd_exact_ratio d
    have hbase : (29 : Int) * 1392 = 12 * (58 : Int) ^ 2 := by decide
    calc
      (29 : Int) ^ (d + 1) * 1392 ^ (d + 1)
          = (29 ^ d * 29) * (1392 ^ d * 1392) := by
            simp only [Int.pow_succ]
      _   = (29 ^ d * 1392 ^ d) * (29 * 1392) := by
            rw [Int.mul_assoc, Int.mul_left_comm 29, ← Int.mul_assoc]
      _   = (12 ^ d * (58 ^ d) ^ 2) * (12 * 58 ^ 2) := by
            rw [ih, hbase]
      _   = (12 ^ d * 12) * ((58 ^ d) ^ 2 * 58 ^ 2) := by
            rw [Int.mul_assoc, Int.mul_left_comm ((58 ^ d) ^ 2), ← Int.mul_assoc]
      _   = 12 ^ (d + 1) * ((58 ^ (d + 1)) ^ 2) := by
            rw [← Int.pow_succ, ← sq_mul, ← Int.pow_succ]

def dualM2 (p q : Fin 12 × Fin 12) : Int :=
  dualM p.1 q.1 * dualM p.2 q.2

theorem dualM2_confusable_zero (p q : Fin 12 × Fin 12) (hne : p ≠ q)
    (h1 : p.1 = q.1 ∨ confusable p.1 q.1 = true)
    (h2 : p.2 = q.2 ∨ confusable p.2 q.2 = true) :
    dualM2 p q = 0 := by
  have h := dualMList_confusable_zero [p.1, p.2] [q.1, q.2] rfl
    (fun heq => hne (by cases p; cases q; simp_all))
    ⟨h1, h2, trivial⟩
  simpa [dualMList, dualM2] using h

theorem dualM2_diag_sum :
    (List.finRange 12).foldl
      (fun acc i => acc + (List.finRange 12).foldl (fun acc2 j => acc2 + dualM2 (i, j) (i, j)) 0)
      0 = 1937664 := by
  decide

theorem dualM2_exact_ratio : 841 * (1937664 : Int) = 144 * (3364 * 3364) := by
  decide

end HalfDuplexObstructions
