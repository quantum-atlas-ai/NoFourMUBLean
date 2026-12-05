import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 78–78 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_78 : allNat 3 (fun k => erow (780 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
