import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 90–99 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_90 : allNat 1 (fun k => pairOK rowT2 labs2.length (131066 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_91 : allNat 1 (fun k => pairOK rowT2 labs2.length (131067 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_92 : allNat 10 (fun k => pairOK rowT2 labs2.length (131068 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_93 : allNat 3 (fun k => pairOK rowT2 labs2.length (131078 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_94 : allNat 3 (fun k => pairOK rowT2 labs2.length (131081 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_95 : allNat 3 (fun k => pairOK rowT2 labs2.length (131084 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_96 : allNat 4 (fun k => pairOK rowT2 labs2.length (131087 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_97 : allNat 5 (fun k => pairOK rowT2 labs2.length (131091 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_98 : allNat 741 (fun k => pairOK rowT2 labs2.length (131096 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_99 : allNat 6 (fun k => pairOK rowT2 labs2.length (131837 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
