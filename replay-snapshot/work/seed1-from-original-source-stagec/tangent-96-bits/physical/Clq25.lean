import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 250–259 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_250 : allNat 1 (fun k => pairOK rowT2 labs2.length (137307 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_251 : allNat 1 (fun k => pairOK rowT2 labs2.length (137308 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_252 : allNat 1 (fun k => pairOK rowT2 labs2.length (137309 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_253 : allNat 6 (fun k => pairOK rowT2 labs2.length (137310 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_254 : allNat 1 (fun k => pairOK rowT2 labs2.length (137316 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_255 : allNat 16 (fun k => pairOK rowT2 labs2.length (137317 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_256 : allNat 1 (fun k => pairOK rowT2 labs2.length (137333 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_257 : allNat 1 (fun k => pairOK rowT2 labs2.length (137334 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_258 : allNat 1 (fun k => pairOK rowT2 labs2.length (137335 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_259 : allNat 1 (fun k => pairOK rowT2 labs2.length (137336 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
