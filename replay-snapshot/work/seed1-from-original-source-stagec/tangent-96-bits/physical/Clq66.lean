import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 660–669 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_660 : allNat 11 (fun k => pairOK rowT2 labs2.length (195274 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_661 : allNat 4 (fun k => pairOK rowT2 labs2.length (195285 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_662 : allNat 4 (fun k => pairOK rowT2 labs2.length (195289 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_663 : allNat 5 (fun k => pairOK rowT2 labs2.length (195293 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_664 : allNat 745 (fun k => pairOK rowT2 labs2.length (195298 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_665 : allNat 1 (fun k => pairOK rowT2 labs2.length (196043 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_666 : allNat 4 (fun k => pairOK rowT2 labs2.length (196044 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_667 : allNat 1 (fun k => pairOK rowT2 labs2.length (196048 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_668 : allNat 1 (fun k => pairOK rowT2 labs2.length (196049 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_669 : allNat 1 (fun k => pairOK rowT2 labs2.length (196050 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
