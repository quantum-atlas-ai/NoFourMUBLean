import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 820–829 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_820 : allNat 3 (fun k => pairOK rowT2 labs2.length (203118 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_821 : allNat 3 (fun k => pairOK rowT2 labs2.length (203121 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_822 : allNat 4 (fun k => pairOK rowT2 labs2.length (203124 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_823 : allNat 5 (fun k => pairOK rowT2 labs2.length (203128 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_824 : allNat 740 (fun k => pairOK rowT2 labs2.length (203133 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_825 : allNat 1 (fun k => pairOK rowT2 labs2.length (203873 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_826 : allNat 4 (fun k => pairOK rowT2 labs2.length (203874 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_827 : allNat 1 (fun k => pairOK rowT2 labs2.length (203878 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_828 : allNat 1 (fun k => pairOK rowT2 labs2.length (203879 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_829 : allNat 1 (fun k => pairOK rowT2 labs2.length (203880 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
