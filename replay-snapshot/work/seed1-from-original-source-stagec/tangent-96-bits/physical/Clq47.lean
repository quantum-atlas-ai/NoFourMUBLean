import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 470–479 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_470 : allNat 1 (fun k => pairOK rowT2 labs2.length (145127 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_471 : allNat 1 (fun k => pairOK rowT2 labs2.length (145128 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_472 : allNat 1 (fun k => pairOK rowT2 labs2.length (145129 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_473 : allNat 1 (fun k => pairOK rowT2 labs2.length (145130 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_474 : allNat 1 (fun k => pairOK rowT2 labs2.length (145131 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_475 : allNat 1 (fun k => pairOK rowT2 labs2.length (145132 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_476 : allNat 1 (fun k => pairOK rowT2 labs2.length (145133 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_477 : allNat 1 (fun k => pairOK rowT2 labs2.length (145134 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_478 : allNat 1 (fun k => pairOK rowT2 labs2.length (145135 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_479 : allNat 1 (fun k => pairOK rowT2 labs2.length (145136 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
