import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 400–409 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_400 : allNat 614 (fun k => pairOK rowT2 labs2.length (142164 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_401 : allNat 1 (fun k => pairOK rowT2 labs2.length (142778 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_402 : allNat 1 (fun k => pairOK rowT2 labs2.length (142779 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_403 : allNat 1 (fun k => pairOK rowT2 labs2.length (142780 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_404 : allNat 1 (fun k => pairOK rowT2 labs2.length (142781 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_405 : allNat 1 (fun k => pairOK rowT2 labs2.length (142782 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_406 : allNat 1 (fun k => pairOK rowT2 labs2.length (142783 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_407 : allNat 1 (fun k => pairOK rowT2 labs2.length (142784 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_408 : allNat 1 (fun k => pairOK rowT2 labs2.length (142785 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_409 : allNat 1 (fun k => pairOK rowT2 labs2.length (142786 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
