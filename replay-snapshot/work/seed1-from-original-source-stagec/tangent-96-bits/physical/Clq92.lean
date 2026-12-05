import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 920–929 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_920 : allNat 2350 (fun k => pairOK rowT2 labs2.length (246194 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_921 : allNat 1746 (fun k => pairOK rowT2 labs2.length (248544 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_922 : allNat 2173 (fun k => pairOK rowT2 labs2.length (250290 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_923 : allNat 2348 (fun k => pairOK rowT2 labs2.length (252463 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_924 : allNat 3129 (fun k => pairOK rowT2 labs2.length (254811 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_925 : allNat 3218 (fun k => pairOK rowT2 labs2.length (257940 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_926 : allNat 15041 (fun k => pairOK rowT2 labs2.length (261158 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_927 : allNat 52476 (fun k => pairOK rowT2 labs2.length (276199 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_928 : allNat 158379 (fun k => pairOK rowT2 labs2.length (328675 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_929 : allNat 126035 (fun k => pairOK rowT2 labs2.length (487054 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
