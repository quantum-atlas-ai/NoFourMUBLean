import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 910–919 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_910 : allNat 1555 (fun k => pairOK rowT2 labs2.length (237578 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_911 : allNat 779 (fun k => pairOK rowT2 labs2.length (239133 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_912 : allNat 104 (fun k => pairOK rowT2 labs2.length (239912 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_913 : allNat 1505 (fun k => pairOK rowT2 labs2.length (240016 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_914 : allNat 775 (fun k => pairOK rowT2 labs2.length (241521 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_915 : allNat 92 (fun k => pairOK rowT2 labs2.length (242296 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_916 : allNat 700 (fun k => pairOK rowT2 labs2.length (242388 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_917 : allNat 782 (fun k => pairOK rowT2 labs2.length (243088 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_918 : allNat 785 (fun k => pairOK rowT2 labs2.length (243870 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_919 : allNat 1539 (fun k => pairOK rowT2 labs2.length (244655 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
