import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 490–499 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_490 : allNat 1 (fun k => pairOK rowT2 labs2.length (145167 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_491 : allNat 62 (fun k => pairOK rowT2 labs2.length (145168 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_492 : allNat 680 (fun k => pairOK rowT2 labs2.length (145230 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_493 : allNat 1 (fun k => pairOK rowT2 labs2.length (145910 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_494 : allNat 1 (fun k => pairOK rowT2 labs2.length (145911 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_495 : allNat 1 (fun k => pairOK rowT2 labs2.length (145912 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_496 : allNat 1 (fun k => pairOK rowT2 labs2.length (145913 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_497 : allNat 1 (fun k => pairOK rowT2 labs2.length (145914 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_498 : allNat 1 (fun k => pairOK rowT2 labs2.length (145915 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_499 : allNat 1 (fun k => pairOK rowT2 labs2.length (145916 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
