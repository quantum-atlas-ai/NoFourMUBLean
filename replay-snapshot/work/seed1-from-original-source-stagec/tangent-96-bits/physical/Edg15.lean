import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 45–47 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_45 : allNat 10 (fun k => erow (450 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_46 : allNat 10 (fun k => erow (460 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_47 : allNat 10 (fun k => erow (470 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
