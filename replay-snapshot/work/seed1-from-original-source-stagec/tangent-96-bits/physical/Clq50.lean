import KernelAtlas.Seed1Check.Rows2

/-! the published seed 1 graph on the original label centers: clique decisions 500–509 of the bitset search (generated). -/

namespace NoFourMUBs.KernelAtlas.Seed1Check

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem cq_500 : allNat 1 (fun k => pairOK rowT2 labs2.length (145917 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_501 : allNat 1 (fun k => pairOK rowT2 labs2.length (145918 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_502 : allNat 1 (fun k => pairOK rowT2 labs2.length (145919 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_503 : allNat 1 (fun k => pairOK rowT2 labs2.length (145920 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_504 : allNat 1 (fun k => pairOK rowT2 labs2.length (145921 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_505 : allNat 1 (fun k => pairOK rowT2 labs2.length (145922 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_506 : allNat 6 (fun k => pairOK rowT2 labs2.length (145923 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_507 : allNat 1 (fun k => pairOK rowT2 labs2.length (145929 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_508 : allNat 16 (fun k => pairOK rowT2 labs2.length (145930 + k)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cq_509 : allNat 1 (fun k => pairOK rowT2 labs2.length (145946 + k)) = true := by decide +kernel


end NoFourMUBs.KernelAtlas.Seed1Check
