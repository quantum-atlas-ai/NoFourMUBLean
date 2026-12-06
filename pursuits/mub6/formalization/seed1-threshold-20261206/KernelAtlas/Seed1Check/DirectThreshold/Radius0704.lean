import KernelAtlas.Seed1Check.DirectThreshold.Table

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.DirectThreshold
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas.DirectThreshold (Threshold Valid)
theorem checked0704 : allNat 64 (fun k => radiusCheck (704+k)) = true := by decide +kernel

end NoFourMUBs.KernelAtlas.Seed1Check.DirectThreshold
