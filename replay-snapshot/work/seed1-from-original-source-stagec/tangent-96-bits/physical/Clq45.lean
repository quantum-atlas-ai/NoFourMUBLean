import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 450–459 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_450 : allNat 1 (fun k => pairOK rowT2 labs2.length (144347 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_451 : allNat 1 (fun k => pairOK rowT2 labs2.length (144348 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_452 : allNat 1 (fun k => pairOK rowT2 labs2.length (144349 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_453 : allNat 1 (fun k => pairOK rowT2 labs2.length (144350 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_454 : allNat 1 (fun k => pairOK rowT2 labs2.length (144351 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_455 : allNat 1 (fun k => pairOK rowT2 labs2.length (144352 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_456 : allNat 1 (fun k => pairOK rowT2 labs2.length (144353 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_457 : allNat 1 (fun k => pairOK rowT2 labs2.length (144354 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_458 : allNat 1 (fun k => pairOK rowT2 labs2.length (144355 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_459 : allNat 1 (fun k => pairOK rowT2 labs2.length (144356 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
