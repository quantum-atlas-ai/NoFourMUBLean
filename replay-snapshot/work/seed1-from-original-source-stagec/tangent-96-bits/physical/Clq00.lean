import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 0–9 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_0 : allNat 102845 (fun k => pairOK rowT2 labs2.length (0 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_1 : allNat 1 (fun k => pairOK rowT2 labs2.length (102845 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_2 : allNat 1 (fun k => pairOK rowT2 labs2.length (102846 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_3 : allNat 1 (fun k => pairOK rowT2 labs2.length (102847 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_4 : allNat 1 (fun k => pairOK rowT2 labs2.length (102848 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_5 : allNat 1 (fun k => pairOK rowT2 labs2.length (102849 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_6 : allNat 1 (fun k => pairOK rowT2 labs2.length (102850 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_7 : allNat 1 (fun k => pairOK rowT2 labs2.length (102851 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_8 : allNat 1 (fun k => pairOK rowT2 labs2.length (102852 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_9 : allNat 1 (fun k => pairOK rowT2 labs2.length (102853 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
