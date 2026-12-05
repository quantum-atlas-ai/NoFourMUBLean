import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 12–14 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_12 : allNat 10 (fun k => erow (120 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_13 : allNat 10 (fun k => erow (130 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_14 : allNat 10 (fun k => erow (140 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
