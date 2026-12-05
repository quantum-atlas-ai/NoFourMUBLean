import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 560–569 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_560 : allNat 1 (fun k => pairOK rowT2 labs2.length (190571 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_561 : allNat 2 (fun k => pairOK rowT2 labs2.length (190572 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_562 : allNat 1 (fun k => pairOK rowT2 labs2.length (190574 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_563 : allNat 1 (fun k => pairOK rowT2 labs2.length (190575 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_564 : allNat 10 (fun k => pairOK rowT2 labs2.length (190576 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_565 : allNat 3 (fun k => pairOK rowT2 labs2.length (190586 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_566 : allNat 3 (fun k => pairOK rowT2 labs2.length (190589 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_567 : allNat 3 (fun k => pairOK rowT2 labs2.length (190592 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_568 : allNat 4 (fun k => pairOK rowT2 labs2.length (190595 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_569 : allNat 5 (fun k => pairOK rowT2 labs2.length (190599 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
