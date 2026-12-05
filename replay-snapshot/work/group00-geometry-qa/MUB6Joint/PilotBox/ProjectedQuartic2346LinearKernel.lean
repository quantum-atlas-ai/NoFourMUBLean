import MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernelRows00
import MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernelRows03
import MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernelRows06
import MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernelRows09
import MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernelRows12
import MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernelRows15
import MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernelRows18

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernel

/-- The original indexed Gram defect. -/
def defect (i j : Fin 21) : Int :=
  (List.ofFn fun k : Fin columns => entry midpointData i k * entry midpointData j k).sum
  + (List.ofFn fun k : Fin 21 => entry complementData i k * entry complementData j k).sum
  - (if i = j then center^2 else 0)

private theorem midpoint_size : ∀ i : Fin 21, (row midpointData i).size = columns := by
  decide +kernel

private theorem complement_size : ∀ i : Fin 21, (row complementData i).size = 21 := by
  decide +kernel

private theorem width_size : ∀ i : Fin 21, (row widthData i).size = columns := by
  decide +kernel

private theorem defect_eq (i j : Fin 21) : fastDefect i j = defect i j := by
  unfold fastDefect defect entry
  rw [IntegerSpectralLists.dot_eq _ _ (midpoint_size i) (midpoint_size j),
    IntegerSpectralLists.dot_eq _ _ (complement_size i) (complement_size j)]

/-- The sum of the squares of the original indexed widths. -/
def mass : Int :=
  (List.ofFn fun i : Fin 21 =>
    (List.ofFn fun j : Fin columns => (entry widthData i j)^2).sum).sum

private theorem mass_eq : fastMass = mass := by
  unfold fastMass mass entry
  exact congrArg (fun f : Fin 21 → Int => (List.ofFn f).sum)
    (funext fun i => IntegerSpectralLists.squares_eq (row widthData i) (width_size i))

/-- The exact squared width budget with integer denominators cleared. -/
theorem mass_checked : mass * (65536 : Int)^2 ≤ (widthScale * 39)^2 := by
  rw [← mass_eq]
  decide +kernel

/-- Checked integer Gram-defect bound at row 0. -/
theorem row00 (j : Fin 21) : (defect 0 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow00 j

/-- Checked integer Gram-defect bound at row 1. -/
theorem row01 (j : Fin 21) : (defect 1 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow01 j

/-- Checked integer Gram-defect bound at row 2. -/
theorem row02 (j : Fin 21) : (defect 2 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow02 j

/-- Checked integer Gram-defect bound at row 3. -/
theorem row03 (j : Fin 21) : (defect 3 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow03 j

/-- Checked integer Gram-defect bound at row 4. -/
theorem row04 (j : Fin 21) : (defect 4 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow04 j

/-- Checked integer Gram-defect bound at row 5. -/
theorem row05 (j : Fin 21) : (defect 5 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow05 j

/-- Checked integer Gram-defect bound at row 6. -/
theorem row06 (j : Fin 21) : (defect 6 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow06 j

/-- Checked integer Gram-defect bound at row 7. -/
theorem row07 (j : Fin 21) : (defect 7 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow07 j

/-- Checked integer Gram-defect bound at row 8. -/
theorem row08 (j : Fin 21) : (defect 8 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow08 j

/-- Checked integer Gram-defect bound at row 9. -/
theorem row09 (j : Fin 21) : (defect 9 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow09 j

/-- Checked integer Gram-defect bound at row 10. -/
theorem row10 (j : Fin 21) : (defect 10 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow10 j

/-- Checked integer Gram-defect bound at row 11. -/
theorem row11 (j : Fin 21) : (defect 11 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow11 j

/-- Checked integer Gram-defect bound at row 12. -/
theorem row12 (j : Fin 21) : (defect 12 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow12 j

/-- Checked integer Gram-defect bound at row 13. -/
theorem row13 (j : Fin 21) : (defect 13 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow13 j

/-- Checked integer Gram-defect bound at row 14. -/
theorem row14 (j : Fin 21) : (defect 14 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow14 j

/-- Checked integer Gram-defect bound at row 15. -/
theorem row15 (j : Fin 21) : (defect 15 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow15 j

/-- Checked integer Gram-defect bound at row 16. -/
theorem row16 (j : Fin 21) : (defect 16 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow16 j

/-- Checked integer Gram-defect bound at row 17. -/
theorem row17 (j : Fin 21) : (defect 17 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow17 j

/-- Checked integer Gram-defect bound at row 18. -/
theorem row18 (j : Fin 21) : (defect 18 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow18 j

/-- Checked integer Gram-defect bound at row 19. -/
theorem row19 (j : Fin 21) : (defect 19 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow19 j

/-- Checked integer Gram-defect bound at row 20. -/
theorem row20 (j : Fin 21) : (defect 20 j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow20 j

#print axioms mass_checked
#print axioms row00

run_cmd do
  for decl in #[``mass_checked, ``row00, ``row01, ``row02, ``row03, ``row04, ``row05, ``row06, ``row07, ``row08, ``row09, ``row10, ``row11, ``row12, ``row13, ``row14, ``row15, ``row16, ``row17, ``row18, ``row19, ``row20] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernel
