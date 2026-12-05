import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 60–69 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_60 : allNat 3 (fun k => pairOK rowT2 labs2.length (129517 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_61 : allNat 3 (fun k => pairOK rowT2 labs2.length (129520 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_62 : allNat 5 (fun k => pairOK rowT2 labs2.length (129523 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_63 : allNat 264 (fun k => pairOK rowT2 labs2.length (129528 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_64 : allNat 479 (fun k => pairOK rowT2 labs2.length (129792 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_65 : allNat 1 (fun k => pairOK rowT2 labs2.length (130271 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_66 : allNat 4 (fun k => pairOK rowT2 labs2.length (130272 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_67 : allNat 1 (fun k => pairOK rowT2 labs2.length (130276 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_68 : allNat 1 (fun k => pairOK rowT2 labs2.length (130277 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_69 : allNat 1 (fun k => pairOK rowT2 labs2.length (130278 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
