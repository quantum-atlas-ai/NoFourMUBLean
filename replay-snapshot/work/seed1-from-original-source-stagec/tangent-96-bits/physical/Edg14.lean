import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 42–44 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_42 : allNat 10 (fun k => erow (420 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_43 : allNat 10 (fun k => erow (430 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_44 : allNat 10 (fun k => erow (440 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
