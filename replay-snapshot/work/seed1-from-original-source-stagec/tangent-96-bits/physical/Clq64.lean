import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 640–649 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_640 : allNat 1 (fun k => pairOK rowT2 labs2.length (194484 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_641 : allNat 1 (fun k => pairOK rowT2 labs2.length (194485 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_642 : allNat 1 (fun k => pairOK rowT2 labs2.length (194486 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_643 : allNat 2 (fun k => pairOK rowT2 labs2.length (194487 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_644 : allNat 1 (fun k => pairOK rowT2 labs2.length (194489 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_645 : allNat 1 (fun k => pairOK rowT2 labs2.length (194490 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_646 : allNat 11 (fun k => pairOK rowT2 labs2.length (194491 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_647 : allNat 4 (fun k => pairOK rowT2 labs2.length (194502 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_648 : allNat 4 (fun k => pairOK rowT2 labs2.length (194506 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_649 : allNat 5 (fun k => pairOK rowT2 labs2.length (194510 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
