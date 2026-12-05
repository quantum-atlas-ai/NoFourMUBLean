import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 6–8 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_6 : allNat 10 (fun k => erow (60 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_7 : allNat 10 (fun k => erow (70 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_8 : allNat 10 (fun k => erow (80 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
