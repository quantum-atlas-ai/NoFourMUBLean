import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 390–399 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_390 : allNat 1 (fun k => pairOK rowT2 labs2.length (142007 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_391 : allNat 6 (fun k => pairOK rowT2 labs2.length (142008 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_392 : allNat 1 (fun k => pairOK rowT2 labs2.length (142014 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_393 : allNat 16 (fun k => pairOK rowT2 labs2.length (142015 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_394 : allNat 1 (fun k => pairOK rowT2 labs2.length (142031 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_395 : allNat 1 (fun k => pairOK rowT2 labs2.length (142032 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_396 : allNat 1 (fun k => pairOK rowT2 labs2.length (142033 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_397 : allNat 1 (fun k => pairOK rowT2 labs2.length (142034 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_398 : allNat 1 (fun k => pairOK rowT2 labs2.length (142035 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_399 : allNat 128 (fun k => pairOK rowT2 labs2.length (142036 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
