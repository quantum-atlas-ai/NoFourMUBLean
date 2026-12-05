import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 620–629 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_620 : allNat 1 (fun k => pairOK rowT2 labs2.length (193694 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_621 : allNat 4 (fun k => pairOK rowT2 labs2.length (193695 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_622 : allNat 1 (fun k => pairOK rowT2 labs2.length (193699 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_623 : allNat 1 (fun k => pairOK rowT2 labs2.length (193700 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_624 : allNat 1 (fun k => pairOK rowT2 labs2.length (193701 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_625 : allNat 1 (fun k => pairOK rowT2 labs2.length (193702 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_626 : allNat 1 (fun k => pairOK rowT2 labs2.length (193703 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_627 : allNat 2 (fun k => pairOK rowT2 labs2.length (193704 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_628 : allNat 1 (fun k => pairOK rowT2 labs2.length (193706 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_629 : allNat 1 (fun k => pairOK rowT2 labs2.length (193707 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
