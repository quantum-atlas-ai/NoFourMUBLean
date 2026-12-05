import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 600–609 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_600 : allNat 2 (fun k => pairOK rowT2 labs2.length (192154 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_601 : allNat 3 (fun k => pairOK rowT2 labs2.length (192156 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_602 : allNat 3 (fun k => pairOK rowT2 labs2.length (192159 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_603 : allNat 3 (fun k => pairOK rowT2 labs2.length (192162 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_604 : allNat 5 (fun k => pairOK rowT2 labs2.length (192165 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_605 : allNat 741 (fun k => pairOK rowT2 labs2.length (192170 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_606 : allNat 1 (fun k => pairOK rowT2 labs2.length (192911 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_607 : allNat 5 (fun k => pairOK rowT2 labs2.length (192912 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_608 : allNat 1 (fun k => pairOK rowT2 labs2.length (192917 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_609 : allNat 1 (fun k => pairOK rowT2 labs2.length (192918 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
