import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row369

private def orth (j : Nat) : Nat := (if j < 137 then (if j < 74 then (if j < 48 then (if j < 20 then (if j = 15 then 0xe13775c1154b7603bfff3d9274a3cc50fac else 0) else (if j = 20 then 0x86fffec54edf60959018fa8c8f692e47529 else 0)) else (if j < 50 then (if j = 48 then 0xd5f573396ed9155433ff524f4e71494abb5 else 0) else (if j < 73 then (if j = 50 then 0x7afff5e5ded8d22e987e52cfaf54d5e6578 else 0) else (if j = 73 then 0x6bbff6216dda97aef06c49923dc4aff01d6 else 0)))) else (if j < 98 then (if j < 87 then (if j = 74 then 0x8e8013cf884d54748be7507a360516353b0 else 0) else (if j = 87 then 0xea3305fd1646f8f30bff2c51f54fc04c3ef else 0)) else (if j < 129 then (if j = 98 then 0xbef724cd3ec598b3bfff4ed55f3ce95e340 else 0) else (if j < 133 then (if j = 129 then 0xd5b424ad32ca9494c7ff53144f212345771 else 0) else (if j = 133 then 0xa201a3abc74d12f3bbff473c27bcf624fa9 else 0))))) else (if j < 257 then (if j < 148 then (if j < 138 then (if j = 137 then 0x9800134fbe468fb5b3ee44bd250151287ea else 0) else (if j = 138 then 0xf3f193c13949b9746bff325026b7bd433bf else 0)) else (if j < 173 then (if j = 148 then 0xc1c3a36bfc590fa33bff40b8a7e15f0bfee else 0) else (if j < 216 then (if j = 173 then 0xe7b294a0c35f7bd373ff1058d72f8f4b3ab else 0) else (if j = 216 then 0xc8b564c549c11554bfff4a123f35405a340 else 0)))) else (if j < 362 then (if j < 317 then (if j = 257 then 0xcb3923f948df17233bff44531e5904537d7 else 0) else (if j = 317 then 0xc9f2e43d6cbcd6b49fff6110bfc535552f8 else 0)) else (if j < 363 then (if j = 362 then 0xeaafa585114237c447f943cfa5afff48f69 else 0) else (if j < 372 then (if j = 363 then 0x7e40139b993b14557ff2483d8524df407e0 else 0) else (if j = 372 then 0xd079b4ad05dfd5a3e3ff40d76ea4ed4b3c5 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 348 then (if j < 346 then (if j = 333 then 0x803ffe4945b517d6e12044de9516de6d72c else 0) else (if j = 346 then 0x800019a6189795787daa91a43695a582624 else 0)) else (if j < 376 then (if j = 348 then 0x803ff58a1820f5687e8fb59ee9513257a57 else 0) else (if j = 376 then 0x803ff57e0a975d9ce927336a06a10a9e768 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 369 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 369 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 369 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 369 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 369 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 369 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 369 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 369 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 369 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 369 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 369 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 369 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 369 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 369 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 369 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 369 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 369 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 369 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 369 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 369 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 369 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 369 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 369 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 369 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 369 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 369 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 369. -/
theorem checked : Rows 369 370 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row369

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
