import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 21–23 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_21 : allNat 10 (fun k => erow (210 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_22 : allNat 10 (fun k => erow (220 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_23 : allNat 10 (fun k => erow (230 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
