module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PackedCoarse
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

/-! Complete kernel enumeration of the 12⁵ source bins using the packed column tests.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 65536
namespace QatlibOpenQuestions.MUB6.Seed0PackedCoarse

/-- Sum the disjoint two-coordinate slices with the same first free index. -/
def slice (a : Fin 12) : ℕ := ((List.finRange 12).map (countRow a)).sum

/-- Kernel-checked number of flagged bins for each first digit, in source order. -/
def byDigit : Fin 12 → ℕ := ![14791, 14710, 14696, 14721, 14857, 14941, 14787, 14721, 14749, 14767, 14828, 14953]

/-- Splitting the reduction by the first digit bounds kernel memory usage. -/
theorem slices (a : Fin 12) : slice a = byDigit a := by
  fin_cases a <;> decide +kernel

/-- Exactly 177,521 of the 248,832 five-dimensional coarse bins pass the physical rejection test. -/
theorem total : ((List.finRange 12).map Seed0CyclicSplit.rejectedAt).sum = 177521 := by
  have h : Seed0CyclicSplit.rejectedAt = byDigit := by
    funext a
    change ((List.finRange 12).map (Seed0CyclicSplit.rejectedRow a)).sum = byDigit a
    rw [← show countRow a = Seed0CyclicSplit.rejectedRow a from funext (row_eq a)]
    exact slices a
  rw [h]
  decide +kernel

#print axioms total
run_cmd do
  for ax in ← Lean.collectAxioms ``total do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.Seed0PackedCoarse
