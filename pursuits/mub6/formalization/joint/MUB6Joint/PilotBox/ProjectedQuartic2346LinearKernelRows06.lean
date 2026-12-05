import MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernelData

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernel
/-- Every entry of the original Gram defect row is within the allowance. -/
theorem fastRow06 : ∀ j : Fin 21, (fastDefect 6 j).natAbs ≤ allowance := by
  decide +kernel

/-- Every entry of the original Gram defect row is within the allowance. -/
theorem fastRow07 : ∀ j : Fin 21, (fastDefect 7 j).natAbs ≤ allowance := by
  decide +kernel

/-- Every entry of the original Gram defect row is within the allowance. -/
theorem fastRow08 : ∀ j : Fin 21, (fastDefect 8 j).natAbs ≤ allowance := by
  decide +kernel

end MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernel
