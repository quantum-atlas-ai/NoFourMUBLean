import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 300–309 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_300 : allNat 1 (fun k => pairOK rowT2 labs2.length (138882 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_301 : allNat 16 (fun k => pairOK rowT2 labs2.length (138883 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_302 : allNat 1 (fun k => pairOK rowT2 labs2.length (138899 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_303 : allNat 1 (fun k => pairOK rowT2 labs2.length (138900 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_304 : allNat 1 (fun k => pairOK rowT2 labs2.length (138901 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_305 : allNat 1 (fun k => pairOK rowT2 labs2.length (138902 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_306 : allNat 1 (fun k => pairOK rowT2 labs2.length (138903 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_307 : allNat 62 (fun k => pairOK rowT2 labs2.length (138904 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_308 : allNat 680 (fun k => pairOK rowT2 labs2.length (138966 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_309 : allNat 1 (fun k => pairOK rowT2 labs2.length (139646 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
