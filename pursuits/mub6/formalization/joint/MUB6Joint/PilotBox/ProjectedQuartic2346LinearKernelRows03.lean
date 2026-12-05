import MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernelData

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernel
/-- Every entry of the original Gram defect row is within the allowance. -/
theorem fastRow03 : ∀ j : Fin 21, (fastDefect 3 j).natAbs ≤ allowance := by
  decide +kernel

/-- Every entry of the original Gram defect row is within the allowance. -/
theorem fastRow04 : ∀ j : Fin 21, (fastDefect 4 j).natAbs ≤ allowance := by
  decide +kernel

/-- Every entry of the original Gram defect row is within the allowance. -/
theorem fastRow05 : ∀ j : Fin 21, (fastDefect 5 j).natAbs ≤ allowance := by
  decide +kernel

end MUB6Joint.PilotBox.ProjectedQuartic2346LinearKernel
