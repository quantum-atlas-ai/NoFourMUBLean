import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row053
private def orth (j : Nat) : Nat := (if j < 397 then (if j = 84 then 0xa1027d8ae680908401aec1f444c2887f401 else 0) else (if j = 397 then 0xbd201592c38e133ffc6f96232b0b5704d4a else 0))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 385 then (if j = 375 then 0x803ffbdc323e7f465655dee3377af93c48a else 0) else (if j = 385 then 0x8038400602cf8eb8abaa821f3bc90c482e8 else 0)) else (if j < 404 then (if j = 392 then 0x80001d65a0311515cb7f91a794b93e9fa56 else 0) else (if j = 404 then 0x803a6dc1854d001e6a3cfc2156311c49e2c else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 53 orth unbiased (53 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 3 (fun d => checkPair 53 orth unbiased (53 + (352 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 53 pass both released edge tests. -/
theorem checked : Rows 53 54 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
  · exact window160
  · exact window176
  · exact window192
  · exact window208
  · exact window224
  · exact window240
  · exact window256
  · exact window272
  · exact window288
  · exact window304
  · exact window320
  · exact window336
  · exact window352
end Row053

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
