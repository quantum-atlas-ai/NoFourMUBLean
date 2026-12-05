import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 48–50 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_48 : allNat 10 (fun k => erow (480 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_49 : allNat 10 (fun k => erow (490 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_50 : allNat 10 (fun k => erow (500 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
