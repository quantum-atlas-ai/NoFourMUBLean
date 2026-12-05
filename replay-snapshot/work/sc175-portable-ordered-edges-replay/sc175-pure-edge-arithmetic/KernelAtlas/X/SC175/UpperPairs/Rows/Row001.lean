import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row001
private def orth (j : Nat) : Nat := (if j = 18 then 0x50c0ee9a07378d447784ffc8ba3d8007f47 else 0)
private def unbiased (j : Nat) : Nat := (if j < 405 then (if j < 400 then (if j = 391 then 0x803f5cc533007fe6f9dfd46007f6f941cb2 else 0) else (if j = 400 then 0x803ff9b91e2f7ed9ad5fe8a2b806d433092 else 0)) else (if j < 407 then (if j = 405 then 0x800016857db0d7e42b978c20b7e26675d90 else 0) else (if j = 407 then 0x80001a676ec0cb388822a5a4a8b8f24c2d0 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 1 orth unbiased (1 + (384 + d))) = true :=
  by decide +kernel

private theorem window400 : allNat 7 (fun d => checkPair 1 orth unbiased (1 + (400 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 1 pass both released edge tests. -/
theorem checked : Rows 1 2 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 7)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window368
  · exact window384
  · exact window400
end Row001

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
