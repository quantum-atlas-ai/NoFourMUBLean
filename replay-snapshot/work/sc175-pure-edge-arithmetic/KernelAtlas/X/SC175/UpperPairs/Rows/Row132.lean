import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row132
private def orth (j : Nat) : Nat := (if j < 241 then (if j < 148 then (if j < 140 then (if j < 137 then (if j = 133 then 0x96c0147bca3757df08fc3b3e8508f4e7d57 else 0) else (if j = 137 then 0x984013ebe75b50be710a4b3bc34547f4130 else 0)) else (if j < 143 then (if j = 140 then 0x80c0158bc14d7b23b10a387b8343a667155 else 0) else (if j < 146 then (if j = 143 then 0xb9c4bf18b65b5d0db0dbddd3c5e0d0ffd06 else 0) else (if j = 146 then 0xa1001e48f869d91d9cd8d558d54cd4ebd49 else 0)))) else (if j < 216 then (if j < 153 then (if j = 148 then 0xb9422497eb51d42deced3d36c51d3bffd20 else 0) else (if j < 198 then (if j = 153 then 0x12f0b463b056145273ff373c03c51b5dbe2 else 0) else (if j = 198 then 0x273633979a35d6c4ffff54b6f0e16493357 else 0))) else (if j < 219 then (if j = 216 then 0xe8fff57cbee751dfb53c35d7ef9cd8f1527 else 0) else (if j < 227 then (if j = 219 then 0x98801ea0a16658fe68f5ecd993810fe8126 else 0) else (if j = 227 then 0x8f001417925b7834c14b4075936b7b7f953 else 0))))) else (if j < 317 then (if j < 246 then (if j < 242 then (if j = 241 then 0xb7c01f248b581f3e88b7fb0fa43111fc90b else 0) else (if j = 242 then 0x71401743bb3bf96440df3afb047fb547574 else 0)) else (if j < 249 then (if j = 246 then 0x95401f68d964558e60ccd55f253878f2d28 else 0) else (if j < 277 then (if j = 249 then 0xa883a383de5015cd914359f3a4b12affd0a else 0) else (if j = 277 then 0x12ae4ea8f0a69ac0071fcf9f93d8cd5ff88 else 0)))) else (if j < 360 then (if j < 334 then (if j = 317 then 0xeb783470a1f3134f31784a90affcb3fc928 else 0) else (if j < 347 then (if j = 334 then 0x16aa62d77c729684179853fff2796b58b47 else 0) else (if j = 347 then 0x146b13b790669542e7dc423ff3153f5bb87 else 0))) else (if j < 363 then (if j = 360 then 0x7f60303f4525462fbff453bd310df63bfe else 0) else (if j < 378 then (if j = 363 then 0x7ec063a7954e555f1d2d4d3ff3dd28d6157 else 0) else (if j = 378 then 0x1e3293eba046d523e7ff417cc19d6781f5a else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 363 then (if j < 360 then (if j = 255 then 0x800013e6576c2e56da657063c7a2655be46 else 0) else (if j = 360 then 0x80001895207369a9021394dca78e0a84de3 else 0)) else (if j < 365 then (if j = 363 then 0x8000173a218ae364f275955b8789d572274 else 0) else (if j < 402 then (if j = 365 then 0x803ff3ea0a37aa77cb8647e5eafc36aded7 else 0) else (if j = 402 then 0x800013232b8a896d85ed7260b8ce2d815c8 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 132 orth unbiased (132 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 132 orth unbiased (132 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 132 orth unbiased (132 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 132 orth unbiased (132 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 132 orth unbiased (132 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 132 orth unbiased (132 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 132 orth unbiased (132 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 132 orth unbiased (132 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 132 orth unbiased (132 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 132 orth unbiased (132 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 132 orth unbiased (132 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 132 orth unbiased (132 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 132 orth unbiased (132 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 132 orth unbiased (132 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 132 orth unbiased (132 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 132 orth unbiased (132 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 132 orth unbiased (132 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 4 (fun d => checkPair 132 orth unbiased (132 + (272 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 132 pass both released edge tests. -/
theorem checked : Rows 132 133 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row132

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
