import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 800–809 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_800 : allNat 9 (fun k => pairOK rowT2 labs2.length (202321 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_801 : allNat 2 (fun k => pairOK rowT2 labs2.length (202330 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_802 : allNat 2 (fun k => pairOK rowT2 labs2.length (202332 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_803 : allNat 3 (fun k => pairOK rowT2 labs2.length (202334 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_804 : allNat 3 (fun k => pairOK rowT2 labs2.length (202337 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_805 : allNat 3 (fun k => pairOK rowT2 labs2.length (202340 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_806 : allNat 5 (fun k => pairOK rowT2 labs2.length (202343 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_807 : allNat 742 (fun k => pairOK rowT2 labs2.length (202348 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_808 : allNat 1 (fun k => pairOK rowT2 labs2.length (203090 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_809 : allNat 4 (fun k => pairOK rowT2 labs2.length (203091 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
