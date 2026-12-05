import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 380–389 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_380 : allNat 1 (fun k => pairOK rowT2 labs2.length (141997 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_381 : allNat 1 (fun k => pairOK rowT2 labs2.length (141998 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_382 : allNat 1 (fun k => pairOK rowT2 labs2.length (141999 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_383 : allNat 1 (fun k => pairOK rowT2 labs2.length (142000 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_384 : allNat 1 (fun k => pairOK rowT2 labs2.length (142001 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_385 : allNat 1 (fun k => pairOK rowT2 labs2.length (142002 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_386 : allNat 1 (fun k => pairOK rowT2 labs2.length (142003 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_387 : allNat 1 (fun k => pairOK rowT2 labs2.length (142004 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_388 : allNat 1 (fun k => pairOK rowT2 labs2.length (142005 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_389 : allNat 1 (fun k => pairOK rowT2 labs2.length (142006 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
