import KernelAtlas.Seed2Check.CachedLabels.Table
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed2Check.CachedLabels
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs
open NoFourMUBs.KernelAtlas.CachedJoint (Packed pack labelData)
theorem checked0024 : allNat 8 (fun k => binding (24+k)) = true := by decide +kernel

end NoFourMUBs.KernelAtlas.Seed2Check.CachedLabels
