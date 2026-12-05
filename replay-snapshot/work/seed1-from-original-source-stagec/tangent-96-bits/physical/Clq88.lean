import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 880–889 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_880 : allNat 7062 (fun k => pairOK rowT2 labs2.length (206265 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_881 : allNat 99 (fun k => pairOK rowT2 labs2.length (213327 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_882 : allNat 691 (fun k => pairOK rowT2 labs2.length (213426 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_883 : allNat 774 (fun k => pairOK rowT2 labs2.length (214117 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_884 : allNat 93 (fun k => pairOK rowT2 labs2.length (214891 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_885 : allNat 698 (fun k => pairOK rowT2 labs2.length (214984 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_886 : allNat 774 (fun k => pairOK rowT2 labs2.length (215682 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_887 : allNat 93 (fun k => pairOK rowT2 labs2.length (216456 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_888 : allNat 697 (fun k => pairOK rowT2 labs2.length (216549 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_889 : allNat 226 (fun k => pairOK rowT2 labs2.length (217246 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
