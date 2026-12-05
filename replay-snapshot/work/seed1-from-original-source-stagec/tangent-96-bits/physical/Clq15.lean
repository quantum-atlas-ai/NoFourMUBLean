import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 150–159 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_150 : allNat 1 (fun k => pairOK rowT2 labs2.length (133418 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_151 : allNat 1 (fun k => pairOK rowT2 labs2.length (133419 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_152 : allNat 1 (fun k => pairOK rowT2 labs2.length (133420 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_153 : allNat 1 (fun k => pairOK rowT2 labs2.length (133421 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_154 : allNat 1 (fun k => pairOK rowT2 labs2.length (133422 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_155 : allNat 62 (fun k => pairOK rowT2 labs2.length (133423 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_156 : allNat 680 (fun k => pairOK rowT2 labs2.length (133485 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_157 : allNat 1 (fun k => pairOK rowT2 labs2.length (134165 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_158 : allNat 1 (fun k => pairOK rowT2 labs2.length (134166 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_159 : allNat 1 (fun k => pairOK rowT2 labs2.length (134167 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
