import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 530–539 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_530 : allNat 17 (fun k => pairOK rowT2 labs2.length (146712 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_531 : allNat 1 (fun k => pairOK rowT2 labs2.length (146729 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_532 : allNat 1 (fun k => pairOK rowT2 labs2.length (146730 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_533 : allNat 2 (fun k => pairOK rowT2 labs2.length (146731 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_534 : allNat 40 (fun k => pairOK rowT2 labs2.length (146733 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_535 : allNat 43006 (fun k => pairOK rowT2 labs2.length (146773 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_536 : allNat 1 (fun k => pairOK rowT2 labs2.length (189779 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_537 : allNat 4 (fun k => pairOK rowT2 labs2.length (189780 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_538 : allNat 1 (fun k => pairOK rowT2 labs2.length (189784 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_539 : allNat 1 (fun k => pairOK rowT2 labs2.length (189785 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
