import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 570–579 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_570 : allNat 741 (fun k => pairOK rowT2 labs2.length (190604 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_571 : allNat 1 (fun k => pairOK rowT2 labs2.length (191345 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_572 : allNat 4 (fun k => pairOK rowT2 labs2.length (191346 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_573 : allNat 1 (fun k => pairOK rowT2 labs2.length (191350 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_574 : allNat 1 (fun k => pairOK rowT2 labs2.length (191351 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_575 : allNat 1 (fun k => pairOK rowT2 labs2.length (191352 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_576 : allNat 1 (fun k => pairOK rowT2 labs2.length (191353 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_577 : allNat 1 (fun k => pairOK rowT2 labs2.length (191354 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_578 : allNat 2 (fun k => pairOK rowT2 labs2.length (191355 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_579 : allNat 1 (fun k => pairOK rowT2 labs2.length (191357 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
