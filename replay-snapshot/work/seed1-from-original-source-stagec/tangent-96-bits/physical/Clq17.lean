import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 170–179 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_170 : allNat 6 (fun k => pairOK rowT2 labs2.length (134178 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_171 : allNat 1 (fun k => pairOK rowT2 labs2.length (134184 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_172 : allNat 16 (fun k => pairOK rowT2 labs2.length (134185 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_173 : allNat 1 (fun k => pairOK rowT2 labs2.length (134201 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_174 : allNat 1 (fun k => pairOK rowT2 labs2.length (134202 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_175 : allNat 1 (fun k => pairOK rowT2 labs2.length (134203 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_176 : allNat 1 (fun k => pairOK rowT2 labs2.length (134204 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_177 : allNat 1 (fun k => pairOK rowT2 labs2.length (134205 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_178 : allNat 62 (fun k => pairOK rowT2 labs2.length (134206 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_179 : allNat 680 (fun k => pairOK rowT2 labs2.length (134268 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
