import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 760–769 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_760 : allNat 1 (fun k => pairOK rowT2 labs2.length (200750 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_761 : allNat 2 (fun k => pairOK rowT2 labs2.length (200751 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_762 : allNat 1 (fun k => pairOK rowT2 labs2.length (200753 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_763 : allNat 1 (fun k => pairOK rowT2 labs2.length (200754 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_764 : allNat 9 (fun k => pairOK rowT2 labs2.length (200755 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_765 : allNat 2 (fun k => pairOK rowT2 labs2.length (200764 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_766 : allNat 2 (fun k => pairOK rowT2 labs2.length (200766 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_767 : allNat 3 (fun k => pairOK rowT2 labs2.length (200768 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_768 : allNat 3 (fun k => pairOK rowT2 labs2.length (200771 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_769 : allNat 3 (fun k => pairOK rowT2 labs2.length (200774 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
