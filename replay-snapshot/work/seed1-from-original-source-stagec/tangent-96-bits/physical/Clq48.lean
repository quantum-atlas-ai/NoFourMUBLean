import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 480–489 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_480 : allNat 1 (fun k => pairOK rowT2 labs2.length (145137 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_481 : allNat 1 (fun k => pairOK rowT2 labs2.length (145138 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_482 : allNat 1 (fun k => pairOK rowT2 labs2.length (145139 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_483 : allNat 6 (fun k => pairOK rowT2 labs2.length (145140 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_484 : allNat 1 (fun k => pairOK rowT2 labs2.length (145146 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_485 : allNat 16 (fun k => pairOK rowT2 labs2.length (145147 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_486 : allNat 1 (fun k => pairOK rowT2 labs2.length (145163 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_487 : allNat 1 (fun k => pairOK rowT2 labs2.length (145164 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_488 : allNat 1 (fun k => pairOK rowT2 labs2.length (145165 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_489 : allNat 1 (fun k => pairOK rowT2 labs2.length (145166 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
