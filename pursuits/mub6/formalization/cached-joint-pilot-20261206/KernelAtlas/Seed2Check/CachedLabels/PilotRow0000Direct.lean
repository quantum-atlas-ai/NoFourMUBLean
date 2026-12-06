import KernelAtlas.Seed2Check.CachedLabels.PilotRow0000
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed2Check.CachedLabels
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs
open NoFourMUBs.KernelAtlas.CachedJoint (Packed pack labelData)
theorem baseline_checked : allNat 32 NoFourMUBs.KernelAtlas.Seed2Check.CachedLabels.original = true := by decide +kernel

end NoFourMUBs.KernelAtlas.Seed2Check.CachedLabels
