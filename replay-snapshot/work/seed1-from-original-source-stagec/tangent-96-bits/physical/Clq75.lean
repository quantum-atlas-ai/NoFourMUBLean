import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 750–759 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_750 : allNat 3 (fun k => pairOK rowT2 labs2.length (199990 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_751 : allNat 3 (fun k => pairOK rowT2 labs2.length (199993 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_752 : allNat 5 (fun k => pairOK rowT2 labs2.length (199996 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_753 : allNat 740 (fun k => pairOK rowT2 labs2.length (200001 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_754 : allNat 1 (fun k => pairOK rowT2 labs2.length (200741 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_755 : allNat 4 (fun k => pairOK rowT2 labs2.length (200742 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_756 : allNat 1 (fun k => pairOK rowT2 labs2.length (200746 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_757 : allNat 1 (fun k => pairOK rowT2 labs2.length (200747 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_758 : allNat 1 (fun k => pairOK rowT2 labs2.length (200748 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_759 : allNat 1 (fun k => pairOK rowT2 labs2.length (200749 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
