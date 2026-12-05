import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 260–269 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_260 : allNat 1 (fun k => pairOK rowT2 labs2.length (137337 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_261 : allNat 62 (fun k => pairOK rowT2 labs2.length (137338 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_262 : allNat 680 (fun k => pairOK rowT2 labs2.length (137400 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_263 : allNat 1 (fun k => pairOK rowT2 labs2.length (138080 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_264 : allNat 1 (fun k => pairOK rowT2 labs2.length (138081 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_265 : allNat 1 (fun k => pairOK rowT2 labs2.length (138082 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_266 : allNat 1 (fun k => pairOK rowT2 labs2.length (138083 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_267 : allNat 1 (fun k => pairOK rowT2 labs2.length (138084 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_268 : allNat 1 (fun k => pairOK rowT2 labs2.length (138085 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_269 : allNat 1 (fun k => pairOK rowT2 labs2.length (138086 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
