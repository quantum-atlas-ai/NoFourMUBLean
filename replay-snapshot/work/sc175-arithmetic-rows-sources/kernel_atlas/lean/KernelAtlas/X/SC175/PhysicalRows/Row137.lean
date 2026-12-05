import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row137

private def orth (j : Nat) : Nat := (if j < 196 then (if j < 130 then (if j < 79 then (if j < 33 then (if j < 29 then (if j = 11 then 0x960094f8a0ffd3de9d404ddb7f2499ed4fb else 0) else (if j = 29 then 0x814013cbd14413ae795554b895551bf7cd6 else 0)) else (if j < 42 then (if j = 33 then 0xeefd4fe85e52932fb93effdc2400cdfa887 else 0) else (if j = 42 then 0x9140150bb339d7eeb0f94abab5a0a7ecd69 else 0))) else (if j < 113 then (if j < 85 then (if j = 79 then 0x7a00147b9e3d1a63ffab44b91401007cb6b else 0) else (if j = 85 then 0x7fc175bd0fffd51dccbf5ce6fd50b1d44c9 else 0)) else (if j < 116 then (if j = 113 then 0xa71d71bda41b801f15d51fff42bda394f2 else 0) else (if j < 126 then (if j = 116 then 0x14bd448fff2fb934b1611b7b758f5a76944 else 0) else (if j = 126 then 0xf4f10d1cd854e25ebcbae0506528faffd36 else 0))))) else (if j < 139 then (if j < 132 then (if j < 131 then (if j = 130 then 0xf9bc3f30d23c9aafb4d8ffd6156093eb907 else 0) else (if j = 131 then 0x880014e39121d9648bf739b533013c9b75e else 0)) else (if j < 134 then (if j = 132 then 0x67c014b3bc34547f41303ebe75b50be710a else 0) else (if j < 135 then (if j = 134 then 0x7b80146f804853ef493352ff047d0cd4947 else 0) else (if j = 135 then 0x9a00148cccf10f0ea9b34bd5ff84e5eb100 else 0)))) else (if j < 161 then (if j < 156 then (if j = 139 then 0x66811383c250d323abff3bfde281626c780 else 0) else (if j = 156 then 0x5f556a3f324bc5458f811bff5136a571b1 else 0)) else (if j < 183 then (if j = 161 then 0x1339c4afff463a72857638fe63abc06c0dd else 0) else (if j < 189 then (if j = 183 then 0xf4362e10ff4e1e4ebcb2d3d4a69887ffd3c else 0) else (if j = 189 then 0x6d4012cfc261146413be4cfac33d395e3a2 else 0)))))) else (if j < 278 then (if j < 240 then (if j < 215 then (if j < 209 then (if j = 196 then 0x704155877e35d72f5d013dfff5a8dfd0980 else 0) else (if j = 209 then 0x57906ffff2338847d0e297b55dfad47566 else 0)) else (if j < 217 then (if j = 215 then 0x8340164ceee895edd50a44606e10ded7529 else 0) else (if j = 217 then 0xfff25f7cbb33200f68bff852662c7ffecf4 else 0))) else (if j < 253 then (if j < 248 then (if j = 240 then 0xf0374dd8944e9d4f3d1affd2e3c53dea4fd else 0) else (if j = 248 then 0x9a0014a0faf70baea59f5f5a1dc50af5891 else 0)) else (if j < 264 then (if j = 253 then 0x83001393993f17d503cb51f642796486739 else 0) else (if j < 269 then (if j = 264 then 0x938294afcf3ed7ad952b52737640dcffd15 else 0) else (if j = 269 then 0x798015bfb931590e4cf1383856e8ccf0553 else 0))))) else (if j < 328 then (if j < 282 then (if j < 280 then (if j = 278 then 0x8ec0e50515ffd12e211268225d04d6e508f else 0) else (if j = 280 then 0x91c014cbe24d925e84f04ff95460fefa52c else 0)) else (if j < 307 then (if j = 282 then 0xbef782f9e37f723592f467ff4bf8b2b980 else 0) else (if j < 313 then (if j = 307 then 0x8700153121ecd0fdd55b5d9dbde514d30d7 else 0) else (if j = 313 then 0xf86eee908340a2dea102ffcbd51d32f88e8 else 0)))) else (if j < 369 then (if j < 335 then (if j = 328 then 0xe8b06ea4544a5d6e8563ffd2f49d4ce60c7 else 0) else (if j = 335 then 0xf397517ff3c3e6391021d3c43a3cd6c961 else 0)) else (if j < 377 then (if j = 369 then 0x6800144bd250151287ea34fbe468fb5b3ee else 0) else (if j < 387 then (if j = 377 then 0x12b1f653c54079f30d443a7ff3df8b50156 else 0) else (if j = 387 then 0x19b7460fca4ff7e2dd4053b813dfff4e502 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 396 then (if j = 355 then 0x80001915f45e594b09f98159d9418698627 else 0) else (if j = 396 then 0x80001acdb6b99a4868f4815cfa91e7709df else 0))

private theorem window0 : allNat 16 (fun d => checkPair 137 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 137 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 137 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 137 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 137 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 137 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 137 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 137 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 137 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 137 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 137 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 137 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 137 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 137 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 137 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 137 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 137 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 137 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 137 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 137 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 137 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 137 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 137 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 137 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 137 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 137 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 137. -/
theorem checked : Rows 137 138 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row137

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
