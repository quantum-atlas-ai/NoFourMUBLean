import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 190–199 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_190 : allNat 24 (fun k => pairOK rowT2 labs2.length (134960 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_191 : allNat 1 (fun k => pairOK rowT2 labs2.length (134984 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_192 : allNat 1 (fun k => pairOK rowT2 labs2.length (134985 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_193 : allNat 745 (fun k => pairOK rowT2 labs2.length (134986 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_194 : allNat 1 (fun k => pairOK rowT2 labs2.length (135731 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_195 : allNat 1 (fun k => pairOK rowT2 labs2.length (135732 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_196 : allNat 1 (fun k => pairOK rowT2 labs2.length (135733 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_197 : allNat 1 (fun k => pairOK rowT2 labs2.length (135734 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_198 : allNat 1 (fun k => pairOK rowT2 labs2.length (135735 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_199 : allNat 1 (fun k => pairOK rowT2 labs2.length (135736 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
