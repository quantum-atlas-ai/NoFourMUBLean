import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 370–379 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_370 : allNat 16 (fun k => pairOK rowT2 labs2.length (141232 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_371 : allNat 1 (fun k => pairOK rowT2 labs2.length (141248 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_372 : allNat 1 (fun k => pairOK rowT2 labs2.length (141249 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_373 : allNat 1 (fun k => pairOK rowT2 labs2.length (141250 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_374 : allNat 1 (fun k => pairOK rowT2 labs2.length (141251 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_375 : allNat 1 (fun k => pairOK rowT2 labs2.length (141252 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_376 : allNat 62 (fun k => pairOK rowT2 labs2.length (141253 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_377 : allNat 680 (fun k => pairOK rowT2 labs2.length (141315 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_378 : allNat 1 (fun k => pairOK rowT2 labs2.length (141995 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_379 : allNat 1 (fun k => pairOK rowT2 labs2.length (141996 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
