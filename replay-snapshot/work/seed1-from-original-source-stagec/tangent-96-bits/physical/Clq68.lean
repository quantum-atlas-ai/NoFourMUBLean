import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 680–689 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_680 : allNat 6 (fun k => pairOK rowT2 labs2.length (196080 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_681 : allNat 1523 (fun k => pairOK rowT2 labs2.length (196086 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_682 : allNat 1 (fun k => pairOK rowT2 labs2.length (197609 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_683 : allNat 4 (fun k => pairOK rowT2 labs2.length (197610 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_684 : allNat 1 (fun k => pairOK rowT2 labs2.length (197614 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_685 : allNat 1 (fun k => pairOK rowT2 labs2.length (197615 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_686 : allNat 1 (fun k => pairOK rowT2 labs2.length (197616 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_687 : allNat 1 (fun k => pairOK rowT2 labs2.length (197617 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_688 : allNat 1 (fun k => pairOK rowT2 labs2.length (197618 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_689 : allNat 2 (fun k => pairOK rowT2 labs2.length (197619 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
