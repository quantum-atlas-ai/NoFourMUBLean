import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 670–679 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_670 : allNat 1 (fun k => pairOK rowT2 labs2.length (196051 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_671 : allNat 1 (fun k => pairOK rowT2 labs2.length (196052 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_672 : allNat 2 (fun k => pairOK rowT2 labs2.length (196053 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_673 : allNat 1 (fun k => pairOK rowT2 labs2.length (196055 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_674 : allNat 1 (fun k => pairOK rowT2 labs2.length (196056 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_675 : allNat 10 (fun k => pairOK rowT2 labs2.length (196057 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_676 : allNat 3 (fun k => pairOK rowT2 labs2.length (196067 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_677 : allNat 3 (fun k => pairOK rowT2 labs2.length (196070 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_678 : allNat 3 (fun k => pairOK rowT2 labs2.length (196073 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_679 : allNat 4 (fun k => pairOK rowT2 labs2.length (196076 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
