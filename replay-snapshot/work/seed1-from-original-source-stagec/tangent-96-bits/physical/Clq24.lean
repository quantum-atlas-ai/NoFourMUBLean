import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 240–249 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_240 : allNat 1 (fun k => pairOK rowT2 labs2.length (137297 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_241 : allNat 1 (fun k => pairOK rowT2 labs2.length (137298 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_242 : allNat 1 (fun k => pairOK rowT2 labs2.length (137299 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_243 : allNat 1 (fun k => pairOK rowT2 labs2.length (137300 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_244 : allNat 1 (fun k => pairOK rowT2 labs2.length (137301 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_245 : allNat 1 (fun k => pairOK rowT2 labs2.length (137302 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_246 : allNat 1 (fun k => pairOK rowT2 labs2.length (137303 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_247 : allNat 1 (fun k => pairOK rowT2 labs2.length (137304 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_248 : allNat 1 (fun k => pairOK rowT2 labs2.length (137305 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_249 : allNat 1 (fun k => pairOK rowT2 labs2.length (137306 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
