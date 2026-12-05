import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 360–369 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_360 : allNat 1 (fun k => pairOK rowT2 labs2.length (141217 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_361 : allNat 1 (fun k => pairOK rowT2 labs2.length (141218 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_362 : allNat 1 (fun k => pairOK rowT2 labs2.length (141219 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_363 : allNat 1 (fun k => pairOK rowT2 labs2.length (141220 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_364 : allNat 1 (fun k => pairOK rowT2 labs2.length (141221 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_365 : allNat 1 (fun k => pairOK rowT2 labs2.length (141222 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_366 : allNat 1 (fun k => pairOK rowT2 labs2.length (141223 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_367 : allNat 1 (fun k => pairOK rowT2 labs2.length (141224 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_368 : allNat 6 (fun k => pairOK rowT2 labs2.length (141225 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_369 : allNat 1 (fun k => pairOK rowT2 labs2.length (141231 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
