import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 72–74 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_72 : allNat 10 (fun k => erow (720 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_73 : allNat 10 (fun k => erow (730 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_74 : allNat 10 (fun k => erow (740 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
