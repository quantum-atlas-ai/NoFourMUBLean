import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 120–129 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_120 : allNat 1 (fun k => pairOK rowT2 labs2.length (132608 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_121 : allNat 1 (fun k => pairOK rowT2 labs2.length (132609 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_122 : allNat 1 (fun k => pairOK rowT2 labs2.length (132610 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_123 : allNat 1 (fun k => pairOK rowT2 labs2.length (132611 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_124 : allNat 6 (fun k => pairOK rowT2 labs2.length (132612 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_125 : allNat 1 (fun k => pairOK rowT2 labs2.length (132618 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_126 : allNat 16 (fun k => pairOK rowT2 labs2.length (132619 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_127 : allNat 1 (fun k => pairOK rowT2 labs2.length (132635 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_128 : allNat 1 (fun k => pairOK rowT2 labs2.length (132636 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_129 : allNat 1 (fun k => pairOK rowT2 labs2.length (132637 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
