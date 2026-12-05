import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 590–599 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_590 : allNat 1 (fun k => pairOK rowT2 labs2.length (192133 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_591 : allNat 1 (fun k => pairOK rowT2 labs2.length (192134 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_592 : allNat 1 (fun k => pairOK rowT2 labs2.length (192135 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_593 : allNat 1 (fun k => pairOK rowT2 labs2.length (192136 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_594 : allNat 1 (fun k => pairOK rowT2 labs2.length (192137 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_595 : allNat 2 (fun k => pairOK rowT2 labs2.length (192138 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_596 : allNat 1 (fun k => pairOK rowT2 labs2.length (192140 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_597 : allNat 1 (fun k => pairOK rowT2 labs2.length (192141 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_598 : allNat 10 (fun k => pairOK rowT2 labs2.length (192142 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_599 : allNat 2 (fun k => pairOK rowT2 labs2.length (192152 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
