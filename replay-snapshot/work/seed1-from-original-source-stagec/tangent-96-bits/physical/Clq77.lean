import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 770–779 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_770 : allNat 5 (fun k => pairOK rowT2 labs2.length (200777 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_771 : allNat 742 (fun k => pairOK rowT2 labs2.length (200782 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_772 : allNat 1 (fun k => pairOK rowT2 labs2.length (201524 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_773 : allNat 4 (fun k => pairOK rowT2 labs2.length (201525 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_774 : allNat 1 (fun k => pairOK rowT2 labs2.length (201529 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_775 : allNat 1 (fun k => pairOK rowT2 labs2.length (201530 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_776 : allNat 1 (fun k => pairOK rowT2 labs2.length (201531 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_777 : allNat 1 (fun k => pairOK rowT2 labs2.length (201532 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_778 : allNat 1 (fun k => pairOK rowT2 labs2.length (201533 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_779 : allNat 2 (fun k => pairOK rowT2 labs2.length (201534 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
