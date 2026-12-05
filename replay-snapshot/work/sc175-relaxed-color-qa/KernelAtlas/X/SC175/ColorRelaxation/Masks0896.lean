import KernelAtlas.X.SC175.ColorRelaxation.Checks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
theorem checkMasks0896 : rowsPass maskRow 896 3 = true := by decide +kernel
end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
