import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 320–329 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_320 : allNat 1 (fun k => pairOK rowT2 labs2.length (139657 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_321 : allNat 1 (fun k => pairOK rowT2 labs2.length (139658 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_322 : allNat 6 (fun k => pairOK rowT2 labs2.length (139659 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_323 : allNat 1 (fun k => pairOK rowT2 labs2.length (139665 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_324 : allNat 16 (fun k => pairOK rowT2 labs2.length (139666 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_325 : allNat 1 (fun k => pairOK rowT2 labs2.length (139682 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_326 : allNat 1 (fun k => pairOK rowT2 labs2.length (139683 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_327 : allNat 1 (fun k => pairOK rowT2 labs2.length (139684 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_328 : allNat 1 (fun k => pairOK rowT2 labs2.length (139685 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_329 : allNat 1 (fun k => pairOK rowT2 labs2.length (139686 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
