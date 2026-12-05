import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 870–879 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_870 : allNat 2 (fun k => pairOK rowT2 labs2.length (206232 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_871 : allNat 1 (fun k => pairOK rowT2 labs2.length (206234 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_872 : allNat 1 (fun k => pairOK rowT2 labs2.length (206235 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_873 : allNat 9 (fun k => pairOK rowT2 labs2.length (206236 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_874 : allNat 3 (fun k => pairOK rowT2 labs2.length (206245 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_875 : allNat 3 (fun k => pairOK rowT2 labs2.length (206248 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_876 : allNat 3 (fun k => pairOK rowT2 labs2.length (206251 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_877 : allNat 3 (fun k => pairOK rowT2 labs2.length (206254 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_878 : allNat 3 (fun k => pairOK rowT2 labs2.length (206257 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_879 : allNat 5 (fun k => pairOK rowT2 labs2.length (206260 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
