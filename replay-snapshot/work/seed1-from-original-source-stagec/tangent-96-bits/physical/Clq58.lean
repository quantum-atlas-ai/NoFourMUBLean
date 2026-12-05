import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 580–589 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_580 : allNat 1 (fun k => pairOK rowT2 labs2.length (191358 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_581 : allNat 10 (fun k => pairOK rowT2 labs2.length (191359 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_582 : allNat 3 (fun k => pairOK rowT2 labs2.length (191369 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_583 : allNat 3 (fun k => pairOK rowT2 labs2.length (191372 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_584 : allNat 3 (fun k => pairOK rowT2 labs2.length (191375 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_585 : allNat 4 (fun k => pairOK rowT2 labs2.length (191378 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_586 : allNat 5 (fun k => pairOK rowT2 labs2.length (191382 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_587 : allNat 741 (fun k => pairOK rowT2 labs2.length (191387 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_588 : allNat 1 (fun k => pairOK rowT2 labs2.length (192128 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_589 : allNat 4 (fun k => pairOK rowT2 labs2.length (192129 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
