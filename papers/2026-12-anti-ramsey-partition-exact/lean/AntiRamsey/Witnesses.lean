import AntiRamsey.Defs

/-!
# Theorem 2 (Lower Bounds): Pure-Kernel Witness Certificates for `ar*(4..7)`

Pure-kernel (`decide`) certificates establishing (0 axioms for color counts; standard `[propext, Classical.choice]` for RPF checks):
- `ar*(4) ≥ 4`
- `ar*(5) ≥ 5`
- `ar*(6) ≥ 11`
- `ar*(7) ≥ 17`
-/

namespace AntiRamsey

/-- Canonical witness coloring achieving `binom(r-1, ceil(r/2)) + c(ceil(r/2))` colors
    on canonical complementary-pair representatives `1 .. 2^(r-1) - 1`. -/
def witnessCol (r : Nat) (s : Nat) : Nat :=
  let m := (r + 1) / 2
  let sz := popcount s
  if sz == m then
    10 + s
  else
    if m == 4 && sz % 4 == 2 then 1 else 0

theorem r4_witness_rpf : isRpfBool 4 (witnessCol 4) = true := by decide
theorem r4_witness_colors : countDistinctColors 4 (witnessCol 4) = 4 := by decide

theorem r5_witness_rpf : isRpfBool 5 (witnessCol 5) = true := by decide
theorem r5_witness_colors : countDistinctColors 5 (witnessCol 5) = 5 := by decide

theorem r6_witness_rpf : isRpfBool 6 (witnessCol 6) = true := by decide
theorem r6_witness_colors : countDistinctColors 6 (witnessCol 6) = 11 := by decide

theorem r7_witness_rpf : isRpfBool 7 (witnessCol 7) = true := by decide
set_option maxRecDepth 4096 in
theorem r7_witness_colors : countDistinctColors 7 (witnessCol 7) = 17 := by decide

end AntiRamsey
