import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 51–53 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_51 : allNat 10 (fun k => erow (510 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_52 : allNat 10 (fun k => erow (520 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_53 : allNat 10 (fun k => erow (530 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
