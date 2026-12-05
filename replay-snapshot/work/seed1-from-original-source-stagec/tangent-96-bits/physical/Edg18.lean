import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 54–56 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_54 : allNat 10 (fun k => erow (540 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_55 : allNat 10 (fun k => erow (550 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_56 : allNat 10 (fun k => erow (560 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
