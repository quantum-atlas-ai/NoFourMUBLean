import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 700–709 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_700 : allNat 1 (fun k => pairOK rowT2 labs2.length (198392 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_701 : allNat 4 (fun k => pairOK rowT2 labs2.length (198393 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_702 : allNat 1 (fun k => pairOK rowT2 labs2.length (198397 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_703 : allNat 1 (fun k => pairOK rowT2 labs2.length (198398 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_704 : allNat 1 (fun k => pairOK rowT2 labs2.length (198399 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_705 : allNat 1 (fun k => pairOK rowT2 labs2.length (198400 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_706 : allNat 1 (fun k => pairOK rowT2 labs2.length (198401 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_707 : allNat 2 (fun k => pairOK rowT2 labs2.length (198402 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_708 : allNat 1 (fun k => pairOK rowT2 labs2.length (198404 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_709 : allNat 1 (fun k => pairOK rowT2 labs2.length (198405 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
