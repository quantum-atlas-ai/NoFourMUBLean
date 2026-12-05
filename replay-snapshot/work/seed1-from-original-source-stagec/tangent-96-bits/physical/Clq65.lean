import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 650–659 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_650 : allNat 745 (fun k => pairOK rowT2 labs2.length (194515 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_651 : allNat 1 (fun k => pairOK rowT2 labs2.length (195260 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_652 : allNat 5 (fun k => pairOK rowT2 labs2.length (195261 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_653 : allNat 1 (fun k => pairOK rowT2 labs2.length (195266 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_654 : allNat 1 (fun k => pairOK rowT2 labs2.length (195267 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_655 : allNat 1 (fun k => pairOK rowT2 labs2.length (195268 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_656 : allNat 1 (fun k => pairOK rowT2 labs2.length (195269 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_657 : allNat 2 (fun k => pairOK rowT2 labs2.length (195270 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_658 : allNat 1 (fun k => pairOK rowT2 labs2.length (195272 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_659 : allNat 1 (fun k => pairOK rowT2 labs2.length (195273 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
