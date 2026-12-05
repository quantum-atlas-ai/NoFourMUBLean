import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 180–189 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_180 : allNat 1 (fun k => pairOK rowT2 labs2.length (134948 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_181 : allNat 1 (fun k => pairOK rowT2 labs2.length (134949 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_182 : allNat 1 (fun k => pairOK rowT2 labs2.length (134950 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_183 : allNat 1 (fun k => pairOK rowT2 labs2.length (134951 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_184 : allNat 1 (fun k => pairOK rowT2 labs2.length (134952 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_185 : allNat 1 (fun k => pairOK rowT2 labs2.length (134953 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_186 : allNat 1 (fun k => pairOK rowT2 labs2.length (134954 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_187 : allNat 1 (fun k => pairOK rowT2 labs2.length (134955 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_188 : allNat 3 (fun k => pairOK rowT2 labs2.length (134956 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_189 : allNat 1 (fun k => pairOK rowT2 labs2.length (134959 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
