import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 33–35 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_33 : allNat 10 (fun k => erow (330 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_34 : allNat 10 (fun k => erow (340 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_35 : allNat 10 (fun k => erow (350 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
