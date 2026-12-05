import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 10–19 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_10 : allNat 1 (fun k => pairOK rowT2 labs2.length (102854 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_11 : allNat 1 (fun k => pairOK rowT2 labs2.length (102855 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_12 : allNat 1 (fun k => pairOK rowT2 labs2.length (102856 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_13 : allNat 1 (fun k => pairOK rowT2 labs2.length (102857 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_14 : allNat 6 (fun k => pairOK rowT2 labs2.length (102858 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_15 : allNat 1 (fun k => pairOK rowT2 labs2.length (102864 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_16 : allNat 16 (fun k => pairOK rowT2 labs2.length (102865 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_17 : allNat 1 (fun k => pairOK rowT2 labs2.length (102881 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_18 : allNat 1 (fun k => pairOK rowT2 labs2.length (102882 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_19 : allNat 1 (fun k => pairOK rowT2 labs2.length (102883 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
