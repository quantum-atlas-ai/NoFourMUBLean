import KernelAtlas.X.SC175.ColorRelaxation.ContainsRow

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas


/-- The original row masks are included throughout this finite interval. -/
theorem Contains368.checked : allNat 16 (fun i => containsRow (368 + i)) = true := by
  decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
