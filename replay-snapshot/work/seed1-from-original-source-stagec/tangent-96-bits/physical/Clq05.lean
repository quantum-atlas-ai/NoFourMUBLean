import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 50–59 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_50 : allNat 1 (fun k => pairOK rowT2 labs2.length (129494 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_51 : allNat 1 (fun k => pairOK rowT2 labs2.length (129495 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_52 : allNat 1 (fun k => pairOK rowT2 labs2.length (129496 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_53 : allNat 1 (fun k => pairOK rowT2 labs2.length (129497 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_54 : allNat 2 (fun k => pairOK rowT2 labs2.length (129498 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_55 : allNat 1 (fun k => pairOK rowT2 labs2.length (129500 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_56 : allNat 1 (fun k => pairOK rowT2 labs2.length (129501 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_57 : allNat 10 (fun k => pairOK rowT2 labs2.length (129502 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_58 : allNat 2 (fun k => pairOK rowT2 labs2.length (129512 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_59 : allNat 3 (fun k => pairOK rowT2 labs2.length (129514 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
