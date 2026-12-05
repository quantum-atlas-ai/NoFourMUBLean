import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 69–71 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_69 : allNat 10 (fun k => erow (690 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_70 : allNat 10 (fun k => erow (700 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_71 : allNat 10 (fun k => erow (710 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
