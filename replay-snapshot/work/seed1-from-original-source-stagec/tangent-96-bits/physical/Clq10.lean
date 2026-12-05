import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 100–109 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_100 : allNat 1 (fun k => pairOK rowT2 labs2.length (131843 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_101 : allNat 1 (fun k => pairOK rowT2 labs2.length (131844 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_102 : allNat 1 (fun k => pairOK rowT2 labs2.length (131845 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_103 : allNat 1 (fun k => pairOK rowT2 labs2.length (131846 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_104 : allNat 3 (fun k => pairOK rowT2 labs2.length (131847 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_105 : allNat 1 (fun k => pairOK rowT2 labs2.length (131850 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_106 : allNat 12 (fun k => pairOK rowT2 labs2.length (131851 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_107 : allNat 4 (fun k => pairOK rowT2 labs2.length (131863 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_108 : allNat 5 (fun k => pairOK rowT2 labs2.length (131867 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_109 : allNat 8 (fun k => pairOK rowT2 labs2.length (131872 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
