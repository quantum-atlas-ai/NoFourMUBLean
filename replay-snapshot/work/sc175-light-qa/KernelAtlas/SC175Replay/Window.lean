import KernelAtlas.SC175Replay.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows
open NoFourMUBs.KernelAtlas


/-- A published pair of root indices together with its full checked integer hint stream. -/
structure Window where
  first : Fin L1.length
  second : Fin L2.length
  checked : ∃ hs, subL cfg t2cfg (leafLH labs2 labT2 408) (L1.get first) (L2.get second) L3 L4 L5 hs = true

end NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows
