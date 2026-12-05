import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 270–279 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_270 : allNat 1 (fun k => pairOK rowT2 labs2.length (138087 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_271 : allNat 1 (fun k => pairOK rowT2 labs2.length (138088 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_272 : allNat 1 (fun k => pairOK rowT2 labs2.length (138089 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_273 : allNat 1 (fun k => pairOK rowT2 labs2.length (138090 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_274 : allNat 1 (fun k => pairOK rowT2 labs2.length (138091 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_275 : allNat 1 (fun k => pairOK rowT2 labs2.length (138092 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_276 : allNat 6 (fun k => pairOK rowT2 labs2.length (138093 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_277 : allNat 1 (fun k => pairOK rowT2 labs2.length (138099 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_278 : allNat 16 (fun k => pairOK rowT2 labs2.length (138100 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_279 : allNat 1 (fun k => pairOK rowT2 labs2.length (138116 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
