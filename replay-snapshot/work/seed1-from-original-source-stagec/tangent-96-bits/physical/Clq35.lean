import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 350–359 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_350 : allNat 1 (fun k => pairOK rowT2 labs2.length (140467 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_351 : allNat 1 (fun k => pairOK rowT2 labs2.length (140468 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_352 : allNat 1 (fun k => pairOK rowT2 labs2.length (140469 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_353 : allNat 62 (fun k => pairOK rowT2 labs2.length (140470 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_354 : allNat 680 (fun k => pairOK rowT2 labs2.length (140532 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_355 : allNat 1 (fun k => pairOK rowT2 labs2.length (141212 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_356 : allNat 1 (fun k => pairOK rowT2 labs2.length (141213 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_357 : allNat 1 (fun k => pairOK rowT2 labs2.length (141214 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_358 : allNat 1 (fun k => pairOK rowT2 labs2.length (141215 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_359 : allNat 1 (fun k => pairOK rowT2 labs2.length (141216 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
