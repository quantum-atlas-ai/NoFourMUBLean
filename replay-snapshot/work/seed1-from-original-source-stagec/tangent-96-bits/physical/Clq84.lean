import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 840–849 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_840 : allNat 3 (fun k => pairOK rowT2 labs2.length (203908 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_841 : allNat 5 (fun k => pairOK rowT2 labs2.length (203911 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_842 : allNat 740 (fun k => pairOK rowT2 labs2.length (203916 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_843 : allNat 1 (fun k => pairOK rowT2 labs2.length (204656 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_844 : allNat 4 (fun k => pairOK rowT2 labs2.length (204657 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_845 : allNat 1 (fun k => pairOK rowT2 labs2.length (204661 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_846 : allNat 1 (fun k => pairOK rowT2 labs2.length (204662 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_847 : allNat 1 (fun k => pairOK rowT2 labs2.length (204663 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_848 : allNat 1 (fun k => pairOK rowT2 labs2.length (204664 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_849 : allNat 1 (fun k => pairOK rowT2 labs2.length (204665 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
