import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 310–319 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_310 : allNat 1 (fun k => pairOK rowT2 labs2.length (139647 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_311 : allNat 1 (fun k => pairOK rowT2 labs2.length (139648 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_312 : allNat 1 (fun k => pairOK rowT2 labs2.length (139649 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_313 : allNat 1 (fun k => pairOK rowT2 labs2.length (139650 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_314 : allNat 1 (fun k => pairOK rowT2 labs2.length (139651 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_315 : allNat 1 (fun k => pairOK rowT2 labs2.length (139652 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_316 : allNat 1 (fun k => pairOK rowT2 labs2.length (139653 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_317 : allNat 1 (fun k => pairOK rowT2 labs2.length (139654 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_318 : allNat 1 (fun k => pairOK rowT2 labs2.length (139655 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_319 : allNat 1 (fun k => pairOK rowT2 labs2.length (139656 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
