import KernelAtlas.Seed1Check.PhysicalColor.Checks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalColor
theorem checkCovers0576 : rowsPass subsetCheck 576 64 = true := by decide +kernel

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalColor
