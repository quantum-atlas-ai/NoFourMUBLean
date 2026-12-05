import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 280–289 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_280 : allNat 1 (fun k => pairOK rowT2 labs2.length (138117 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_281 : allNat 1 (fun k => pairOK rowT2 labs2.length (138118 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_282 : allNat 1 (fun k => pairOK rowT2 labs2.length (138119 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_283 : allNat 1 (fun k => pairOK rowT2 labs2.length (138120 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_284 : allNat 62 (fun k => pairOK rowT2 labs2.length (138121 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_285 : allNat 680 (fun k => pairOK rowT2 labs2.length (138183 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_286 : allNat 1 (fun k => pairOK rowT2 labs2.length (138863 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_287 : allNat 1 (fun k => pairOK rowT2 labs2.length (138864 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_288 : allNat 1 (fun k => pairOK rowT2 labs2.length (138865 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_289 : allNat 1 (fun k => pairOK rowT2 labs2.length (138866 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
