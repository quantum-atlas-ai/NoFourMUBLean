import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 57–59 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_57 : allNat 10 (fun k => erow (570 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_58 : allNat 10 (fun k => erow (580 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_59 : allNat 10 (fun k => erow (590 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
