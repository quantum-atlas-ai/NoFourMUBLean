import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 330–339 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_330 : allNat 62 (fun k => pairOK rowT2 labs2.length (139687 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_331 : allNat 680 (fun k => pairOK rowT2 labs2.length (139749 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_332 : allNat 1 (fun k => pairOK rowT2 labs2.length (140429 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_333 : allNat 1 (fun k => pairOK rowT2 labs2.length (140430 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_334 : allNat 1 (fun k => pairOK rowT2 labs2.length (140431 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_335 : allNat 1 (fun k => pairOK rowT2 labs2.length (140432 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_336 : allNat 1 (fun k => pairOK rowT2 labs2.length (140433 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_337 : allNat 1 (fun k => pairOK rowT2 labs2.length (140434 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_338 : allNat 1 (fun k => pairOK rowT2 labs2.length (140435 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_339 : allNat 1 (fun k => pairOK rowT2 labs2.length (140436 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
