import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 110–119 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_110 : allNat 719 (fun k => pairOK rowT2 labs2.length (131880 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_111 : allNat 1 (fun k => pairOK rowT2 labs2.length (132599 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_112 : allNat 1 (fun k => pairOK rowT2 labs2.length (132600 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_113 : allNat 1 (fun k => pairOK rowT2 labs2.length (132601 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_114 : allNat 1 (fun k => pairOK rowT2 labs2.length (132602 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_115 : allNat 1 (fun k => pairOK rowT2 labs2.length (132603 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_116 : allNat 1 (fun k => pairOK rowT2 labs2.length (132604 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_117 : allNat 1 (fun k => pairOK rowT2 labs2.length (132605 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_118 : allNat 1 (fun k => pairOK rowT2 labs2.length (132606 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_119 : allNat 1 (fun k => pairOK rowT2 labs2.length (132607 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
