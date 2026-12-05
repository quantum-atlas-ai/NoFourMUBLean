import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 730–739 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_730 : allNat 3 (fun k => pairOK rowT2 labs2.length (199201 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_731 : allNat 3 (fun k => pairOK rowT2 labs2.length (199204 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_732 : allNat 3 (fun k => pairOK rowT2 labs2.length (199207 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_733 : allNat 3 (fun k => pairOK rowT2 labs2.length (199210 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_734 : allNat 5 (fun k => pairOK rowT2 labs2.length (199213 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_735 : allNat 740 (fun k => pairOK rowT2 labs2.length (199218 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_736 : allNat 1 (fun k => pairOK rowT2 labs2.length (199958 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_737 : allNat 4 (fun k => pairOK rowT2 labs2.length (199959 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_738 : allNat 1 (fun k => pairOK rowT2 labs2.length (199963 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_739 : allNat 1 (fun k => pairOK rowT2 labs2.length (199964 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
