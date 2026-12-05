import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 780–789 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_780 : allNat 1 (fun k => pairOK rowT2 labs2.length (201536 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_781 : allNat 1 (fun k => pairOK rowT2 labs2.length (201537 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_782 : allNat 9 (fun k => pairOK rowT2 labs2.length (201538 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_783 : allNat 3 (fun k => pairOK rowT2 labs2.length (201547 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_784 : allNat 3 (fun k => pairOK rowT2 labs2.length (201550 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_785 : allNat 3 (fun k => pairOK rowT2 labs2.length (201553 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_786 : allNat 3 (fun k => pairOK rowT2 labs2.length (201556 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_787 : allNat 3 (fun k => pairOK rowT2 labs2.length (201559 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_788 : allNat 5 (fun k => pairOK rowT2 labs2.length (201562 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_789 : allNat 740 (fun k => pairOK rowT2 labs2.length (201567 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
