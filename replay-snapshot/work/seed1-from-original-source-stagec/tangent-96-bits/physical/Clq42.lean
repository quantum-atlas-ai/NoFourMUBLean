import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 420–429 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_420 : allNat 1 (fun k => pairOK rowT2 labs2.length (142817 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_421 : allNat 1 (fun k => pairOK rowT2 labs2.length (142818 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_422 : allNat 62 (fun k => pairOK rowT2 labs2.length (142819 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_423 : allNat 680 (fun k => pairOK rowT2 labs2.length (142881 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_424 : allNat 1 (fun k => pairOK rowT2 labs2.length (143561 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_425 : allNat 1 (fun k => pairOK rowT2 labs2.length (143562 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_426 : allNat 1 (fun k => pairOK rowT2 labs2.length (143563 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_427 : allNat 1 (fun k => pairOK rowT2 labs2.length (143564 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_428 : allNat 1 (fun k => pairOK rowT2 labs2.length (143565 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_429 : allNat 1 (fun k => pairOK rowT2 labs2.length (143566 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
