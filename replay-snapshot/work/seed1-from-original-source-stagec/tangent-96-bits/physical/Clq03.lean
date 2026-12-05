import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 30–39 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_30 : allNat 1 (fun k => pairOK rowT2 labs2.length (103634 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_31 : allNat 1 (fun k => pairOK rowT2 labs2.length (103635 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_32 : allNat 1 (fun k => pairOK rowT2 labs2.length (103636 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_33 : allNat 1 (fun k => pairOK rowT2 labs2.length (103637 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_34 : allNat 1 (fun k => pairOK rowT2 labs2.length (103638 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_35 : allNat 1 (fun k => pairOK rowT2 labs2.length (103639 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_36 : allNat 1 (fun k => pairOK rowT2 labs2.length (103640 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_37 : allNat 6 (fun k => pairOK rowT2 labs2.length (103641 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_38 : allNat 1 (fun k => pairOK rowT2 labs2.length (103647 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_39 : allNat 16 (fun k => pairOK rowT2 labs2.length (103648 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
