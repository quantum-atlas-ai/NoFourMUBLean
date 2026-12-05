import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 20–29 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_20 : allNat 1 (fun k => pairOK rowT2 labs2.length (102884 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_21 : allNat 1 (fun k => pairOK rowT2 labs2.length (102885 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_22 : allNat 137 (fun k => pairOK rowT2 labs2.length (102886 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_23 : allNat 605 (fun k => pairOK rowT2 labs2.length (103023 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_24 : allNat 1 (fun k => pairOK rowT2 labs2.length (103628 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_25 : allNat 1 (fun k => pairOK rowT2 labs2.length (103629 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_26 : allNat 1 (fun k => pairOK rowT2 labs2.length (103630 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_27 : allNat 1 (fun k => pairOK rowT2 labs2.length (103631 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_28 : allNat 1 (fun k => pairOK rowT2 labs2.length (103632 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_29 : allNat 1 (fun k => pairOK rowT2 labs2.length (103633 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
