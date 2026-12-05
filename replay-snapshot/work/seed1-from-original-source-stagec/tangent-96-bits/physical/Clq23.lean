import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 230–239 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_230 : allNat 6 (fun k => pairOK rowT2 labs2.length (136527 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_231 : allNat 1 (fun k => pairOK rowT2 labs2.length (136533 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_232 : allNat 16 (fun k => pairOK rowT2 labs2.length (136534 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_233 : allNat 1 (fun k => pairOK rowT2 labs2.length (136550 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_234 : allNat 1 (fun k => pairOK rowT2 labs2.length (136551 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_235 : allNat 1 (fun k => pairOK rowT2 labs2.length (136552 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_236 : allNat 1 (fun k => pairOK rowT2 labs2.length (136553 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_237 : allNat 1 (fun k => pairOK rowT2 labs2.length (136554 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_238 : allNat 62 (fun k => pairOK rowT2 labs2.length (136555 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_239 : allNat 680 (fun k => pairOK rowT2 labs2.length (136617 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
