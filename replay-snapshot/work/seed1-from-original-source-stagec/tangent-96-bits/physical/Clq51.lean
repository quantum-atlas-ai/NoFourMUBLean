import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 510–519 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_510 : allNat 1 (fun k => pairOK rowT2 labs2.length (145947 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_511 : allNat 1 (fun k => pairOK rowT2 labs2.length (145948 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_512 : allNat 1 (fun k => pairOK rowT2 labs2.length (145949 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_513 : allNat 1 (fun k => pairOK rowT2 labs2.length (145950 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_514 : allNat 137 (fun k => pairOK rowT2 labs2.length (145951 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_515 : allNat 605 (fun k => pairOK rowT2 labs2.length (146088 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_516 : allNat 1 (fun k => pairOK rowT2 labs2.length (146693 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_517 : allNat 1 (fun k => pairOK rowT2 labs2.length (146694 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_518 : allNat 1 (fun k => pairOK rowT2 labs2.length (146695 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_519 : allNat 1 (fun k => pairOK rowT2 labs2.length (146696 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
