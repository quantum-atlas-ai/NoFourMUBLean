import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 720–729 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_720 : allNat 1 (fun k => pairOK rowT2 labs2.length (199180 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_721 : allNat 1 (fun k => pairOK rowT2 labs2.length (199181 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_722 : allNat 1 (fun k => pairOK rowT2 labs2.length (199182 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_723 : allNat 1 (fun k => pairOK rowT2 labs2.length (199183 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_724 : allNat 1 (fun k => pairOK rowT2 labs2.length (199184 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_725 : allNat 2 (fun k => pairOK rowT2 labs2.length (199185 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_726 : allNat 1 (fun k => pairOK rowT2 labs2.length (199187 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_727 : allNat 1 (fun k => pairOK rowT2 labs2.length (199188 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_728 : allNat 10 (fun k => pairOK rowT2 labs2.length (199189 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_729 : allNat 2 (fun k => pairOK rowT2 labs2.length (199199 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
