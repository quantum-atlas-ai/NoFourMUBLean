import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 890–899 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_890 : allNat 577 (fun k => pairOK rowT2 labs2.length (217472 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_891 : allNat 764 (fun k => pairOK rowT2 labs2.length (218049 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_892 : allNat 775 (fun k => pairOK rowT2 labs2.length (218813 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_893 : allNat 93 (fun k => pairOK rowT2 labs2.length (219588 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_894 : allNat 1480 (fun k => pairOK rowT2 labs2.length (219681 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_895 : allNat 735 (fun k => pairOK rowT2 labs2.length (221161 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_896 : allNat 134 (fun k => pairOK rowT2 labs2.length (221896 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_897 : allNat 701 (fun k => pairOK rowT2 labs2.length (222030 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_898 : allNat 5470 (fun k => pairOK rowT2 labs2.length (222731 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_899 : allNat 94 (fun k => pairOK rowT2 labs2.length (228201 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
