import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 850–859 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_850 : allNat 2 (fun k => pairOK rowT2 labs2.length (204666 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_851 : allNat 1 (fun k => pairOK rowT2 labs2.length (204668 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_852 : allNat 1 (fun k => pairOK rowT2 labs2.length (204669 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_853 : allNat 10 (fun k => pairOK rowT2 labs2.length (204670 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_854 : allNat 3 (fun k => pairOK rowT2 labs2.length (204680 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_855 : allNat 3 (fun k => pairOK rowT2 labs2.length (204683 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_856 : allNat 3 (fun k => pairOK rowT2 labs2.length (204686 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_857 : allNat 3 (fun k => pairOK rowT2 labs2.length (204689 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_858 : allNat 5 (fun k => pairOK rowT2 labs2.length (204692 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_859 : allNat 742 (fun k => pairOK rowT2 labs2.length (204697 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
