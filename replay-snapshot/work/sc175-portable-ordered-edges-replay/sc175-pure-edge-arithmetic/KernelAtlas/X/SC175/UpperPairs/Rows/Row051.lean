import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row051
private def orth (j : Nat) : Nat := (if j < 278 then (if j < 89 then (if j = 85 then 0x35c6d340b470f94e958077a590dbffe4c01 else 0) else (if j = 89 then 0x6fbcbe239e7a8ca4251ee6bfd22e3669801 else 0)) else (if j < 347 then (if j = 278 then 0x43c733290258f59e7dd87d22e267b2e4801 else 0) else (if j = 347 then 0x61bfde3fa76d0dd2dd81eaff50b24b79c01 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 397 then (if j < 370 then (if j = 147 then 0x8000154ad960143a4681622b2885d887dae else 0) else (if j = 370 then 0x803ffdd0d33fb6b7e158d09f566b51490ba else 0)) else (if j < 398 then (if j = 397 then 0x800016c6b99418eb9cd17edc681daa776b1 else 0) else (if j = 398 then 0x80063a4e8b942199dc018621e962ca60128 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 51 orth unbiased (51 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 5 (fun d => checkPair 51 orth unbiased (51 + (352 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 51 pass both released edge tests. -/
theorem checked : Rows 51 52 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 5)] (by decide +kernel)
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
end Row051

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
