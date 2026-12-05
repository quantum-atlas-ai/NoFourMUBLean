import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 740–749 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_740 : allNat 1 (fun k => pairOK rowT2 labs2.length (199965 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_741 : allNat 1 (fun k => pairOK rowT2 labs2.length (199966 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_742 : allNat 1 (fun k => pairOK rowT2 labs2.length (199967 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_743 : allNat 2 (fun k => pairOK rowT2 labs2.length (199968 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_744 : allNat 1 (fun k => pairOK rowT2 labs2.length (199970 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_745 : allNat 1 (fun k => pairOK rowT2 labs2.length (199971 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_746 : allNat 10 (fun k => pairOK rowT2 labs2.length (199972 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_747 : allNat 2 (fun k => pairOK rowT2 labs2.length (199982 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_748 : allNat 3 (fun k => pairOK rowT2 labs2.length (199984 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_749 : allNat 3 (fun k => pairOK rowT2 labs2.length (199987 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
