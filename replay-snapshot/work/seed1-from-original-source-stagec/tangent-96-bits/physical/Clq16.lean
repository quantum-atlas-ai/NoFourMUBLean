import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 160–169 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_160 : allNat 1 (fun k => pairOK rowT2 labs2.length (134168 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_161 : allNat 1 (fun k => pairOK rowT2 labs2.length (134169 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_162 : allNat 1 (fun k => pairOK rowT2 labs2.length (134170 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_163 : allNat 1 (fun k => pairOK rowT2 labs2.length (134171 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_164 : allNat 1 (fun k => pairOK rowT2 labs2.length (134172 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_165 : allNat 1 (fun k => pairOK rowT2 labs2.length (134173 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_166 : allNat 1 (fun k => pairOK rowT2 labs2.length (134174 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_167 : allNat 1 (fun k => pairOK rowT2 labs2.length (134175 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_168 : allNat 1 (fun k => pairOK rowT2 labs2.length (134176 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_169 : allNat 1 (fun k => pairOK rowT2 labs2.length (134177 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
