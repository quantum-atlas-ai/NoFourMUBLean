import KernelAtlas.Seed1Check.Hints2

/-! the published seed 1 graph on the original label centers: edge decisions 18–20 (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ck_18 : allNat 10 (fun k => erow (180 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_19 : allNat 10 (fun k => erow (190 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_20 : allNat 10 (fun k => erow (200 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
