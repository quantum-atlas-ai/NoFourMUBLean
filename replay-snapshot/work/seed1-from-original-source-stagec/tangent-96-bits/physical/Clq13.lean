import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 130–139 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_130 : allNat 1 (fun k => pairOK rowT2 labs2.length (132638 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_131 : allNat 1 (fun k => pairOK rowT2 labs2.length (132639 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_132 : allNat 62 (fun k => pairOK rowT2 labs2.length (132640 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_133 : allNat 680 (fun k => pairOK rowT2 labs2.length (132702 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_134 : allNat 1 (fun k => pairOK rowT2 labs2.length (133382 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_135 : allNat 1 (fun k => pairOK rowT2 labs2.length (133383 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_136 : allNat 1 (fun k => pairOK rowT2 labs2.length (133384 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_137 : allNat 1 (fun k => pairOK rowT2 labs2.length (133385 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_138 : allNat 1 (fun k => pairOK rowT2 labs2.length (133386 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_139 : allNat 1 (fun k => pairOK rowT2 labs2.length (133387 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
