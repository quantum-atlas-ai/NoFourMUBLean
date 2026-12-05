import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row026
private def orth (j : Nat) : Nat := (if j < 247 then (if j = 178 then 0x4bcb46313339da4e3b27456245e001e13c9 else 0) else (if j = 247 then 0x627947a72ade99c2fd1741781c10017629d else 0))
private def unbiased (j : Nat) : Nat := (if j < 342 then (if j < 326 then (if j = 305 then 0x80001b0fd89256e1d13bb7f7d884f338dae else 0) else (if j = 326 then 0x80023ffeaa54c734da5cfa28d59c5a59665 else 0)) else (if j < 382 then (if j = 342 then 0x800017ba59c1e234e156b72417294564244 else 0) else (if j < 392 then (if j = 382 then 0x803fab51654afff3fd9feb959596f15bd34 else 0) else (if j = 392 then 0x80001c712254ddf5e717a0e485854c87a6a else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 26 orth unbiased (26 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 14 (fun d => checkPair 26 orth unbiased (26 + (368 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 26 pass both released edge tests. -/
theorem checked : Rows 26 27 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row026

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
