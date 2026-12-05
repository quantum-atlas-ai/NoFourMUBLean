import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 290–299 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_290 : allNat 1 (fun k => pairOK rowT2 labs2.length (138867 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_291 : allNat 1 (fun k => pairOK rowT2 labs2.length (138868 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_292 : allNat 1 (fun k => pairOK rowT2 labs2.length (138869 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_293 : allNat 1 (fun k => pairOK rowT2 labs2.length (138870 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_294 : allNat 1 (fun k => pairOK rowT2 labs2.length (138871 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_295 : allNat 1 (fun k => pairOK rowT2 labs2.length (138872 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_296 : allNat 1 (fun k => pairOK rowT2 labs2.length (138873 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_297 : allNat 1 (fun k => pairOK rowT2 labs2.length (138874 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_298 : allNat 1 (fun k => pairOK rowT2 labs2.length (138875 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_299 : allNat 6 (fun k => pairOK rowT2 labs2.length (138876 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
