import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 790–799 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_790 : allNat 1 (fun k => pairOK rowT2 labs2.length (202307 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_791 : allNat 4 (fun k => pairOK rowT2 labs2.length (202308 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_792 : allNat 1 (fun k => pairOK rowT2 labs2.length (202312 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_793 : allNat 1 (fun k => pairOK rowT2 labs2.length (202313 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_794 : allNat 1 (fun k => pairOK rowT2 labs2.length (202314 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_795 : allNat 1 (fun k => pairOK rowT2 labs2.length (202315 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_796 : allNat 1 (fun k => pairOK rowT2 labs2.length (202316 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_797 : allNat 2 (fun k => pairOK rowT2 labs2.length (202317 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_798 : allNat 1 (fun k => pairOK rowT2 labs2.length (202319 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_799 : allNat 1 (fun k => pairOK rowT2 labs2.length (202320 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
