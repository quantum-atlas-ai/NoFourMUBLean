import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row005
private def orth (j : Nat) : Nat := (if j < 147 then (if j = 83 then 0xa17a4488c268f79cd1cb9e5b60075ddf4f6 else 0) else (if j < 287 then (if j = 147 then 0xbacd1b8376651274d1bbe27390059c8b973 else 0) else (if j = 287 then 0x31787728fc3f571e7b2e37a3073001d23dc else 0)))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j = 199 then 0x80001a12f18092f4be2aa2e3b51528832c1 else 0) else (if j < 392 then (if j = 385 then 0x803ef00656f082172bfc5d184cc1375175c else 0) else (if j = 392 then 0x80001e6dfd054dd733a9b06872189eaf6d7 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 5 orth unbiased (5 + (384 + d))) = true :=
  by decide +kernel

private theorem window400 : allNat 3 (fun d => checkPair 5 orth unbiased (5 + (400 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 5 pass both released edge tests. -/
theorem checked : Rows 5 6 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 3)] (by decide +kernel)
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
end Row005

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
