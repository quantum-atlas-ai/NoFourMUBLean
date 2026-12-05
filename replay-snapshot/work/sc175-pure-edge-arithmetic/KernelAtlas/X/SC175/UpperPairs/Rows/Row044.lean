import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row044
private def orth (j : Nat) : Nat := (if j = 60 then 0x2131de431e6711134dd1d8b8e3ba5c71001 else 0)
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 331 then (if j = 327 then 0x80047e42f7a38ed005fdabea6a2cda35671 else 0) else (if j < 345 then (if j = 331 then 0x803ffc90f52ef4f99d76d761283f31288af else 0) else (if j = 345 then 0x80001a1ba0a1550275689af8199d7d33d61 else 0))) else (if j < 398 then (if j = 379 then 0x803f27d7b40055ffb10b503455519dcb95c else 0) else (if j < 401 then (if j = 398 then 0x800016922d88ea2c0c67a423182e1166589 else 0) else (if j = 401 then 0x803630052488223b0bd5b8e54591553ab26 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 44 orth unbiased (44 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 12 (fun d => checkPair 44 orth unbiased (44 + (352 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 44 pass both released edge tests. -/
theorem checked : Rows 44 45 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 12)] (by decide +kernel)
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
end Row044

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
