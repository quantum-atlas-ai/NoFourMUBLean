import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 440–449 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_440 : allNat 1 (fun k => pairOK rowT2 labs2.length (143597 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_441 : allNat 1 (fun k => pairOK rowT2 labs2.length (143598 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_442 : allNat 1 (fun k => pairOK rowT2 labs2.length (143599 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_443 : allNat 1 (fun k => pairOK rowT2 labs2.length (143600 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_444 : allNat 1 (fun k => pairOK rowT2 labs2.length (143601 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_445 : allNat 62 (fun k => pairOK rowT2 labs2.length (143602 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_446 : allNat 680 (fun k => pairOK rowT2 labs2.length (143664 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_447 : allNat 1 (fun k => pairOK rowT2 labs2.length (144344 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_448 : allNat 1 (fun k => pairOK rowT2 labs2.length (144345 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_449 : allNat 1 (fun k => pairOK rowT2 labs2.length (144346 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
