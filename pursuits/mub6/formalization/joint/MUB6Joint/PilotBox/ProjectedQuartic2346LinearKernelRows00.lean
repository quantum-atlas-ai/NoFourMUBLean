import MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernelData

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernel
/-- Every entry of the original Gram defect row is within the allowance. -/
theorem fastRow00 : ∀ j : Fin 21, (fastDefect 0 j).natAbs ≤ allowance := by
  decide +kernel

/-- Every entry of the original Gram defect row is within the allowance. -/
theorem fastRow01 : ∀ j : Fin 21, (fastDefect 1 j).natAbs ≤ allowance := by
  decide +kernel

/-- Every entry of the original Gram defect row is within the allowance. -/
theorem fastRow02 : ∀ j : Fin 21, (fastDefect 2 j).natAbs ≤ allowance := by
  decide +kernel

end MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernel
