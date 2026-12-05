import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 460–469 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_460 : allNat 6 (fun k => pairOK rowT2 labs2.length (144357 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_461 : allNat 1 (fun k => pairOK rowT2 labs2.length (144363 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_462 : allNat 16 (fun k => pairOK rowT2 labs2.length (144364 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_463 : allNat 1 (fun k => pairOK rowT2 labs2.length (144380 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_464 : allNat 1 (fun k => pairOK rowT2 labs2.length (144381 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_465 : allNat 1 (fun k => pairOK rowT2 labs2.length (144382 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_466 : allNat 1 (fun k => pairOK rowT2 labs2.length (144383 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_467 : allNat 1 (fun k => pairOK rowT2 labs2.length (144384 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_468 : allNat 136 (fun k => pairOK rowT2 labs2.length (144385 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_469 : allNat 606 (fun k => pairOK rowT2 labs2.length (144521 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
