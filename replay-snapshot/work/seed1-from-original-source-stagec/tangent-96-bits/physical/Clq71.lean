import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 710–719 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_710 : allNat 9 (fun k => pairOK rowT2 labs2.length (198406 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_711 : allNat 2 (fun k => pairOK rowT2 labs2.length (198415 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_712 : allNat 2 (fun k => pairOK rowT2 labs2.length (198417 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_713 : allNat 3 (fun k => pairOK rowT2 labs2.length (198419 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_714 : allNat 3 (fun k => pairOK rowT2 labs2.length (198422 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_715 : allNat 3 (fun k => pairOK rowT2 labs2.length (198425 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_716 : allNat 5 (fun k => pairOK rowT2 labs2.length (198428 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_717 : allNat 742 (fun k => pairOK rowT2 labs2.length (198433 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_718 : allNat 1 (fun k => pairOK rowT2 labs2.length (199175 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_719 : allNat 4 (fun k => pairOK rowT2 labs2.length (199176 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
