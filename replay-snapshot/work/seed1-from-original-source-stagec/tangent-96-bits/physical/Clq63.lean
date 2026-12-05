import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 630–639 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_630 : allNat 10 (fun k => pairOK rowT2 labs2.length (193708 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_631 : allNat 3 (fun k => pairOK rowT2 labs2.length (193718 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_632 : allNat 3 (fun k => pairOK rowT2 labs2.length (193721 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_633 : allNat 3 (fun k => pairOK rowT2 labs2.length (193724 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_634 : allNat 4 (fun k => pairOK rowT2 labs2.length (193727 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_635 : allNat 6 (fun k => pairOK rowT2 labs2.length (193731 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_636 : allNat 740 (fun k => pairOK rowT2 labs2.length (193737 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_637 : allNat 1 (fun k => pairOK rowT2 labs2.length (194477 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_638 : allNat 5 (fun k => pairOK rowT2 labs2.length (194478 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_639 : allNat 1 (fun k => pairOK rowT2 labs2.length (194483 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
