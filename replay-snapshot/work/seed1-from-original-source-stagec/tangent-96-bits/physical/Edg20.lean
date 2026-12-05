import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 60–62 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_60 : allNat 10 (fun k => erow (600 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_61 : allNat 10 (fun k => erow (610 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_62 : allNat 10 (fun k => erow (620 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
