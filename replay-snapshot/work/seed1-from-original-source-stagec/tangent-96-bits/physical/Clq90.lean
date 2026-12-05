import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 900–909 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_900 : allNat 1448 (fun k => pairOK rowT2 labs2.length (228295 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_901 : allNat 780 (fun k => pairOK rowT2 labs2.length (229743 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_902 : allNat 2347 (fun k => pairOK rowT2 labs2.length (230523 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_903 : allNat 791 (fun k => pairOK rowT2 labs2.length (232870 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_904 : allNat 779 (fun k => pairOK rowT2 labs2.length (233661 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_905 : allNat 779 (fun k => pairOK rowT2 labs2.length (234440 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_906 : allNat 779 (fun k => pairOK rowT2 labs2.length (235219 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_907 : allNat 781 (fun k => pairOK rowT2 labs2.length (235998 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_908 : allNat 18 (fun k => pairOK rowT2 labs2.length (236779 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_909 : allNat 781 (fun k => pairOK rowT2 labs2.length (236797 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
