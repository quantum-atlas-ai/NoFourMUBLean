import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 66–68 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_66 : allNat 10 (fun k => erow (660 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_67 : allNat 10 (fun k => erow (670 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_68 : allNat 10 (fun k => erow (680 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
