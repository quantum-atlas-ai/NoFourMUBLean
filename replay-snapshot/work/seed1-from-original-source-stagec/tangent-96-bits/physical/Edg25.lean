import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 75–77 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_75 : allNat 10 (fun k => erow (750 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_76 : allNat 10 (fun k => erow (760 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_77 : allNat 10 (fun k => erow (770 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
