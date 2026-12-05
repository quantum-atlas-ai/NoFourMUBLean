import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 810–819 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_810 : allNat 1 (fun k => pairOK rowT2 labs2.length (203095 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_811 : allNat 1 (fun k => pairOK rowT2 labs2.length (203096 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_812 : allNat 1 (fun k => pairOK rowT2 labs2.length (203097 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_813 : allNat 1 (fun k => pairOK rowT2 labs2.length (203098 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_814 : allNat 1 (fun k => pairOK rowT2 labs2.length (203099 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_815 : allNat 2 (fun k => pairOK rowT2 labs2.length (203100 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_816 : allNat 1 (fun k => pairOK rowT2 labs2.length (203102 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_817 : allNat 1 (fun k => pairOK rowT2 labs2.length (203103 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_818 : allNat 11 (fun k => pairOK rowT2 labs2.length (203104 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_819 : allNat 3 (fun k => pairOK rowT2 labs2.length (203115 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
