import KernelAtlas.X.SC175.PairReplay.Row000Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

theorem checked0from128 : allNat 16 (fun k => pair0 (128 + k)) = true := by decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
