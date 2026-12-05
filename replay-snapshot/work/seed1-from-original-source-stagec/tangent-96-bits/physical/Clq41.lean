import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 410–419 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_410 : allNat 1 (fun k => pairOK rowT2 labs2.length (142787 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_411 : allNat 1 (fun k => pairOK rowT2 labs2.length (142788 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_412 : allNat 1 (fun k => pairOK rowT2 labs2.length (142789 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_413 : allNat 1 (fun k => pairOK rowT2 labs2.length (142790 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_414 : allNat 6 (fun k => pairOK rowT2 labs2.length (142791 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_415 : allNat 1 (fun k => pairOK rowT2 labs2.length (142797 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_416 : allNat 16 (fun k => pairOK rowT2 labs2.length (142798 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_417 : allNat 1 (fun k => pairOK rowT2 labs2.length (142814 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_418 : allNat 1 (fun k => pairOK rowT2 labs2.length (142815 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_419 : allNat 1 (fun k => pairOK rowT2 labs2.length (142816 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
