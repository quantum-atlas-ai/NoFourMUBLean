import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row017
private def orth (j : Nat) : Nat := (if j < 132 then (if j < 74 then (if j = 29 then 0xd374fcf5384b4b17dbb6dcc9a82612007d7 else 0) else (if j = 74 then 0xe874638992e33b6690a88482af43d200621 else 0)) else (if j < 269 then (if j = 132 then 0xe7b0ee15ab344ae677b4f043b8a207007d3 else 0) else (if j = 269 then 0xdd359e41a13acd96477aed4018720e1cbaf else 0)))
private def unbiased (j : Nat) : Nat := (if j < 398 then (if j = 397 then 0x80001702ee9d52bbd0be8b9c88317f6aad5 else 0) else (if j < 400 then (if j = 398 then 0x8004ca667d90205a9001835f0966cb5f164 else 0) else (if j = 400 then 0x803ff12590dadb595eb167945cd57f3e372 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 17 orth unbiased (17 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 7 (fun d => checkPair 17 orth unbiased (17 + (384 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 17 pass both released edge tests. -/
theorem checked : Rows 17 18 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 7)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row017

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
