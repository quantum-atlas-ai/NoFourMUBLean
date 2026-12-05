import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 430–439 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_430 : allNat 1 (fun k => pairOK rowT2 labs2.length (143567 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_431 : allNat 1 (fun k => pairOK rowT2 labs2.length (143568 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_432 : allNat 1 (fun k => pairOK rowT2 labs2.length (143569 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_433 : allNat 1 (fun k => pairOK rowT2 labs2.length (143570 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_434 : allNat 1 (fun k => pairOK rowT2 labs2.length (143571 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_435 : allNat 1 (fun k => pairOK rowT2 labs2.length (143572 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_436 : allNat 1 (fun k => pairOK rowT2 labs2.length (143573 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_437 : allNat 6 (fun k => pairOK rowT2 labs2.length (143574 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_438 : allNat 1 (fun k => pairOK rowT2 labs2.length (143580 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_439 : allNat 16 (fun k => pairOK rowT2 labs2.length (143581 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
