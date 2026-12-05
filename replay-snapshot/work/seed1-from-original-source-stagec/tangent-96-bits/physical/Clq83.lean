import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 830–839 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_830 : allNat 1 (fun k => pairOK rowT2 labs2.length (203881 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_831 : allNat 1 (fun k => pairOK rowT2 labs2.length (203882 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_832 : allNat 2 (fun k => pairOK rowT2 labs2.length (203883 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_833 : allNat 1 (fun k => pairOK rowT2 labs2.length (203885 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_834 : allNat 1 (fun k => pairOK rowT2 labs2.length (203886 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_835 : allNat 9 (fun k => pairOK rowT2 labs2.length (203887 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_836 : allNat 3 (fun k => pairOK rowT2 labs2.length (203896 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_837 : allNat 3 (fun k => pairOK rowT2 labs2.length (203899 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_838 : allNat 3 (fun k => pairOK rowT2 labs2.length (203902 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_839 : allNat 3 (fun k => pairOK rowT2 labs2.length (203905 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
