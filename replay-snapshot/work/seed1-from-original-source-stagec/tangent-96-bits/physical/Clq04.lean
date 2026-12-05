import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 40–49 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_40 : allNat 1 (fun k => pairOK rowT2 labs2.length (103664 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_41 : allNat 1 (fun k => pairOK rowT2 labs2.length (103665 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_42 : allNat 1 (fun k => pairOK rowT2 labs2.length (103666 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_43 : allNat 1 (fun k => pairOK rowT2 labs2.length (103667 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_44 : allNat 1 (fun k => pairOK rowT2 labs2.length (103668 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_45 : allNat 136 (fun k => pairOK rowT2 labs2.length (103669 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_46 : allNat 25683 (fun k => pairOK rowT2 labs2.length (103805 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_47 : allNat 1 (fun k => pairOK rowT2 labs2.length (129488 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_48 : allNat 4 (fun k => pairOK rowT2 labs2.length (129489 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_49 : allNat 1 (fun k => pairOK rowT2 labs2.length (129493 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
