import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 210–219 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_210 : allNat 1 (fun k => pairOK rowT2 labs2.length (135767 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_211 : allNat 1 (fun k => pairOK rowT2 labs2.length (135768 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_212 : allNat 1 (fun k => pairOK rowT2 labs2.length (135769 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_213 : allNat 1 (fun k => pairOK rowT2 labs2.length (135770 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_214 : allNat 1 (fun k => pairOK rowT2 labs2.length (135771 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_215 : allNat 62 (fun k => pairOK rowT2 labs2.length (135772 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_216 : allNat 680 (fun k => pairOK rowT2 labs2.length (135834 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_217 : allNat 1 (fun k => pairOK rowT2 labs2.length (136514 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_218 : allNat 1 (fun k => pairOK rowT2 labs2.length (136515 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_219 : allNat 1 (fun k => pairOK rowT2 labs2.length (136516 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
