import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 140–149 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_140 : allNat 1 (fun k => pairOK rowT2 labs2.length (133388 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_141 : allNat 1 (fun k => pairOK rowT2 labs2.length (133389 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_142 : allNat 1 (fun k => pairOK rowT2 labs2.length (133390 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_143 : allNat 1 (fun k => pairOK rowT2 labs2.length (133391 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_144 : allNat 1 (fun k => pairOK rowT2 labs2.length (133392 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_145 : allNat 1 (fun k => pairOK rowT2 labs2.length (133393 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_146 : allNat 1 (fun k => pairOK rowT2 labs2.length (133394 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_147 : allNat 6 (fun k => pairOK rowT2 labs2.length (133395 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_148 : allNat 1 (fun k => pairOK rowT2 labs2.length (133401 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_149 : allNat 16 (fun k => pairOK rowT2 labs2.length (133402 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
