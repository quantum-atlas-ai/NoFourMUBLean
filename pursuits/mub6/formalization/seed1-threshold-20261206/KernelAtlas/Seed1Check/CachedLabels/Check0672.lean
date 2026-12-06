import KernelAtlas.Seed1Check.CachedLabels.Table
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.CachedLabels
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas.CachedJoint (Packed pack labelData)
theorem checked0672 : allNat 32 (fun k => binding (672+k)) = true := by decide +kernel

end NoFourMUBs.KernelAtlas.Seed1Check.CachedLabels
