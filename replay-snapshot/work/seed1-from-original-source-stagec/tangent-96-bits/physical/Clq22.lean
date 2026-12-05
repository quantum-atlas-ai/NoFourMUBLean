import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 220–229 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_220 : allNat 1 (fun k => pairOK rowT2 labs2.length (136517 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_221 : allNat 1 (fun k => pairOK rowT2 labs2.length (136518 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_222 : allNat 1 (fun k => pairOK rowT2 labs2.length (136519 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_223 : allNat 1 (fun k => pairOK rowT2 labs2.length (136520 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_224 : allNat 1 (fun k => pairOK rowT2 labs2.length (136521 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_225 : allNat 1 (fun k => pairOK rowT2 labs2.length (136522 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_226 : allNat 1 (fun k => pairOK rowT2 labs2.length (136523 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_227 : allNat 1 (fun k => pairOK rowT2 labs2.length (136524 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_228 : allNat 1 (fun k => pairOK rowT2 labs2.length (136525 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_229 : allNat 1 (fun k => pairOK rowT2 labs2.length (136526 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
