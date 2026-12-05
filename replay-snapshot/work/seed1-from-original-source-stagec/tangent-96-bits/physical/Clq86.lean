import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 860–869 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_860 : allNat 9 (fun k => pairOK rowT2 labs2.length (205439 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_861 : allNat 12 (fun k => pairOK rowT2 labs2.length (205448 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_862 : allNat 762 (fun k => pairOK rowT2 labs2.length (205460 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_863 : allNat 1 (fun k => pairOK rowT2 labs2.length (206222 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_864 : allNat 4 (fun k => pairOK rowT2 labs2.length (206223 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_865 : allNat 1 (fun k => pairOK rowT2 labs2.length (206227 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_866 : allNat 1 (fun k => pairOK rowT2 labs2.length (206228 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_867 : allNat 1 (fun k => pairOK rowT2 labs2.length (206229 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_868 : allNat 1 (fun k => pairOK rowT2 labs2.length (206230 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_869 : allNat 1 (fun k => pairOK rowT2 labs2.length (206231 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
