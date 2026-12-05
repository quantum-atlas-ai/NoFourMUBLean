import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 550–559 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_550 : allNat 3 (fun k => pairOK rowT2 labs2.length (189811 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_551 : allNat 5 (fun k => pairOK rowT2 labs2.length (189814 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_552 : allNat 264 (fun k => pairOK rowT2 labs2.length (189819 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_553 : allNat 479 (fun k => pairOK rowT2 labs2.length (190083 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_554 : allNat 1 (fun k => pairOK rowT2 labs2.length (190562 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_555 : allNat 4 (fun k => pairOK rowT2 labs2.length (190563 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_556 : allNat 1 (fun k => pairOK rowT2 labs2.length (190567 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_557 : allNat 1 (fun k => pairOK rowT2 labs2.length (190568 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_558 : allNat 1 (fun k => pairOK rowT2 labs2.length (190569 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_559 : allNat 1 (fun k => pairOK rowT2 labs2.length (190570 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
