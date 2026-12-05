import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 340–349 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_340 : allNat 1 (fun k => pairOK rowT2 labs2.length (140437 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_341 : allNat 1 (fun k => pairOK rowT2 labs2.length (140438 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_342 : allNat 1 (fun k => pairOK rowT2 labs2.length (140439 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_343 : allNat 1 (fun k => pairOK rowT2 labs2.length (140440 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_344 : allNat 1 (fun k => pairOK rowT2 labs2.length (140441 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_345 : allNat 6 (fun k => pairOK rowT2 labs2.length (140442 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_346 : allNat 1 (fun k => pairOK rowT2 labs2.length (140448 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_347 : allNat 16 (fun k => pairOK rowT2 labs2.length (140449 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_348 : allNat 1 (fun k => pairOK rowT2 labs2.length (140465 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_349 : allNat 1 (fun k => pairOK rowT2 labs2.length (140466 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
