import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 27–29 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_27 : allNat 10 (fun k => erow (270 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_28 : allNat 10 (fun k => erow (280 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_29 : allNat 10 (fun k => erow (290 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
