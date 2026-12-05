import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row019
private def orth (j : Nat) : Nat := (if j = 60 then 0x29b93dd77d538e733a0bff33f005d49848e else 0)
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 331 then (if j = 327 then 0x80057e3eefa2cf8005ffa9eb2a3cce38e67 else 0) else (if j < 332 then (if j = 331 then 0x803ffc156a4775e8290cead534e70359561 else 0) else (if j = 332 then 0x803ff2f72889dffbf8f88e35d1eca3d49fb else 0))) else (if j < 401 then (if j < 398 then (if j = 379 then 0x803ff553dc1da07fec578371b2c4e7c961a else 0) else (if j = 398 then 0x80001771a762ae3dd09eb8da35661e821fb else 0)) else (if j < 406 then (if j = 401 then 0x8037403540866239e3ffc01fe515394a35c else 0) else (if j = 406 then 0x803ffc69c493879f18957152d5b911d7b30 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 19 orth unbiased (19 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 5 (fun d => checkPair 19 orth unbiased (19 + (384 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 19 pass both released edge tests. -/
theorem checked : Rows 19 20 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 5)] (by decide +kernel)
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
end Row019

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
