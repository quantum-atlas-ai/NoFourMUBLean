import MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernelData

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernel
/-- Every entry of the original Gram defect row is within the allowance. -/
theorem fastRow09 : ∀ j : Fin 21, (fastDefect 9 j).natAbs ≤ allowance := by
  decide +kernel

/-- Every entry of the original Gram defect row is within the allowance. -/
theorem fastRow10 : ∀ j : Fin 21, (fastDefect 10 j).natAbs ≤ allowance := by
  decide +kernel

/-- Every entry of the original Gram defect row is within the allowance. -/
theorem fastRow11 : ∀ j : Fin 21, (fastDefect 11 j).natAbs ≤ allowance := by
  decide +kernel

end MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernel
