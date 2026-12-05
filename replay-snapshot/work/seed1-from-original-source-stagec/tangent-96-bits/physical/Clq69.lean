import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 690–699 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_690 : allNat 1 (fun k => pairOK rowT2 labs2.length (197621 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_691 : allNat 1 (fun k => pairOK rowT2 labs2.length (197622 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_692 : allNat 10 (fun k => pairOK rowT2 labs2.length (197623 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_693 : allNat 2 (fun k => pairOK rowT2 labs2.length (197633 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_694 : allNat 3 (fun k => pairOK rowT2 labs2.length (197635 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_695 : allNat 3 (fun k => pairOK rowT2 labs2.length (197638 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_696 : allNat 3 (fun k => pairOK rowT2 labs2.length (197641 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_697 : allNat 5 (fun k => pairOK rowT2 labs2.length (197644 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_698 : allNat 263 (fun k => pairOK rowT2 labs2.length (197649 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_699 : allNat 480 (fun k => pairOK rowT2 labs2.length (197912 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
