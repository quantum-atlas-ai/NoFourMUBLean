import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 540–549 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_540 : allNat 1 (fun k => pairOK rowT2 labs2.length (189786 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_541 : allNat 1 (fun k => pairOK rowT2 labs2.length (189787 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_542 : allNat 1 (fun k => pairOK rowT2 labs2.length (189788 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_543 : allNat 2 (fun k => pairOK rowT2 labs2.length (189789 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_544 : allNat 1 (fun k => pairOK rowT2 labs2.length (189791 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_545 : allNat 1 (fun k => pairOK rowT2 labs2.length (189792 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_546 : allNat 10 (fun k => pairOK rowT2 labs2.length (189793 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_547 : allNat 2 (fun k => pairOK rowT2 labs2.length (189803 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_548 : allNat 3 (fun k => pairOK rowT2 labs2.length (189805 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_549 : allNat 3 (fun k => pairOK rowT2 labs2.length (189808 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
