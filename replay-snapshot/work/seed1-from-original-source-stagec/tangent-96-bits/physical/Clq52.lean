import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 520–529 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_520 : allNat 1 (fun k => pairOK rowT2 labs2.length (146697 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_521 : allNat 1 (fun k => pairOK rowT2 labs2.length (146698 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_522 : allNat 1 (fun k => pairOK rowT2 labs2.length (146699 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_523 : allNat 1 (fun k => pairOK rowT2 labs2.length (146700 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_524 : allNat 1 (fun k => pairOK rowT2 labs2.length (146701 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_525 : allNat 1 (fun k => pairOK rowT2 labs2.length (146702 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_526 : allNat 1 (fun k => pairOK rowT2 labs2.length (146703 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_527 : allNat 1 (fun k => pairOK rowT2 labs2.length (146704 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_528 : allNat 1 (fun k => pairOK rowT2 labs2.length (146705 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_529 : allNat 6 (fun k => pairOK rowT2 labs2.length (146706 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
