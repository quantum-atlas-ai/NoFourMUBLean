import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 70–79 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_70 : allNat 1 (fun k => pairOK rowT2 labs2.length (130279 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_71 : allNat 1 (fun k => pairOK rowT2 labs2.length (130280 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_72 : allNat 2 (fun k => pairOK rowT2 labs2.length (130281 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_73 : allNat 1 (fun k => pairOK rowT2 labs2.length (130283 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_74 : allNat 1 (fun k => pairOK rowT2 labs2.length (130284 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_75 : allNat 10 (fun k => pairOK rowT2 labs2.length (130285 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_76 : allNat 3 (fun k => pairOK rowT2 labs2.length (130295 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_77 : allNat 3 (fun k => pairOK rowT2 labs2.length (130298 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_78 : allNat 3 (fun k => pairOK rowT2 labs2.length (130301 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_79 : allNat 4 (fun k => pairOK rowT2 labs2.length (130304 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
