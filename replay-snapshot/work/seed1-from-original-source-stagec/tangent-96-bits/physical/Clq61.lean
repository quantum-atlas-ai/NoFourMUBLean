import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 610–619 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_610 : allNat 1 (fun k => pairOK rowT2 labs2.length (192919 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_611 : allNat 1 (fun k => pairOK rowT2 labs2.length (192920 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_612 : allNat 2 (fun k => pairOK rowT2 labs2.length (192921 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_613 : allNat 1 (fun k => pairOK rowT2 labs2.length (192923 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_614 : allNat 1 (fun k => pairOK rowT2 labs2.length (192924 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_615 : allNat 11 (fun k => pairOK rowT2 labs2.length (192925 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_616 : allNat 4 (fun k => pairOK rowT2 labs2.length (192936 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_617 : allNat 4 (fun k => pairOK rowT2 labs2.length (192940 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_618 : allNat 5 (fun k => pairOK rowT2 labs2.length (192944 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_619 : allNat 745 (fun k => pairOK rowT2 labs2.length (192949 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
