import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 80–89 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_80 : allNat 5 (fun k => pairOK rowT2 labs2.length (130308 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_81 : allNat 741 (fun k => pairOK rowT2 labs2.length (130313 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_82 : allNat 1 (fun k => pairOK rowT2 labs2.length (131054 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_83 : allNat 4 (fun k => pairOK rowT2 labs2.length (131055 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_84 : allNat 1 (fun k => pairOK rowT2 labs2.length (131059 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_85 : allNat 1 (fun k => pairOK rowT2 labs2.length (131060 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_86 : allNat 1 (fun k => pairOK rowT2 labs2.length (131061 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_87 : allNat 1 (fun k => pairOK rowT2 labs2.length (131062 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_88 : allNat 1 (fun k => pairOK rowT2 labs2.length (131063 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_89 : allNat 2 (fun k => pairOK rowT2 labs2.length (131064 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
