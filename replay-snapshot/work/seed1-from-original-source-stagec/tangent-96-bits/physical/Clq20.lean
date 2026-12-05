import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 200–209 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_200 : allNat 1 (fun k => pairOK rowT2 labs2.length (135737 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_201 : allNat 1 (fun k => pairOK rowT2 labs2.length (135738 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_202 : allNat 1 (fun k => pairOK rowT2 labs2.length (135739 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_203 : allNat 1 (fun k => pairOK rowT2 labs2.length (135740 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_204 : allNat 1 (fun k => pairOK rowT2 labs2.length (135741 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_205 : allNat 1 (fun k => pairOK rowT2 labs2.length (135742 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_206 : allNat 1 (fun k => pairOK rowT2 labs2.length (135743 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_207 : allNat 6 (fun k => pairOK rowT2 labs2.length (135744 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_208 : allNat 1 (fun k => pairOK rowT2 labs2.length (135750 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_209 : allNat 16 (fun k => pairOK rowT2 labs2.length (135751 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
