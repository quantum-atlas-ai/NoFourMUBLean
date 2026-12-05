import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row085

private def orth (j : Nat) : Nat := (if j < 148 then (if j < 87 then (if j < 37 then (if j < 15 then (if j < 10 then (if j = 8 then 0x13f5e365b8f14ce443cd60ce1e6d4e2d3ff else 0) else (if j = 10 then 0x8afff4e35d36cf5817954b7da335674ef8b else 0)) else (if j < 32 then (if j = 15 then 0xa6f2ffd32e5cdb53910d64a1db0d558a63 else 0) else (if j = 32 then 0xb1c638edde00778dd0fa488d46ff90c35ae else 0))) else (if j < 61 then (if j < 51 then (if j = 37 then 0x8c7ff5d72647520713644e79e48d7856336 else 0) else (if j = 51 then 0xca46d77a590dbffe4c01340b470f94e9580 else 0)) else (if j < 74 then (if j = 61 then 0x7efff4219333bf646b863a8ec76faf46787 else 0) else (if j < 81 then (if j = 74 then 0x6bc1d61601d6d04e1495584f4ffd15da92c else 0) else (if j = 81 then 0x85c015ea01e3110e80493f537f2d16f3d1c else 0))))) else (if j < 121 then (if j < 106 then (if j < 89 then (if j = 87 then 0xd782ffd33dfd284ccf4ec49ae60ea60db0 else 0) else (if j = 89 then 0x2673f4c996db0d04c3cc540e6ffd564cf42 else 0)) else (if j < 108 then (if j = 106 then 0x1fb3e45d9ce088c583df65cfbffd5630359 else 0) else (if j < 112 then (if j = 108 then 0x887c452951457ff3976c1658d7db454bbb1 else 0) else (if j = 112 then 0xb90ca8e17d00773e813845cf663773cb9c5 else 0)))) else (if j < 137 then (if j < 133 then (if j = 121 then 0x85bff50f514d9017675c4df604f9c53df6f else 0) else (if j = 133 then 0x7280159608d1ce8d94ff634ebe5159dd526 else 0)) else (if j < 143 then (if j = 137 then 0x804175ce6fd50b1d44c95bd0fffd51dccbf else 0) else (if j < 146 then (if j = 143 then 0x7b3d34998634bff4277a2c1287cf7743fb0 else 0) else (if j = 146 then 0x80fef661832e7d735781424f44cfb0487ff else 0)))))) else (if j < 300 then (if j < 241 then (if j < 173 then (if j < 153 then (if j = 148 then 0x9d4016266cdb0d4c98a54257dfb54ee849e else 0) else (if j = 153 then 0x2b7755615fea4ce4bfa242d24d717a3f3ff else 0)) else (if j < 198 then (if j = 173 then 0x6349f713df010e574bcffcc1df52d35dbf else 0) else (if j < 219 then (if j = 198 then 0x2c7a254546e3d0d373f24391fffd1750b7b else 0) else (if j = 219 then 0x8d3e76e15a39fe82fb612b9704df8a48bff else 0)))) else (if j < 249 then (if j < 246 then (if j = 241 then 0x86ffa551753b7ff2ff8c219327278c4f3b6 else 0) else (if j = 246 then 0x847ca5e9552cfff4536c3b54e51b9d3b3f6 else 0)) else (if j < 255 then (if j = 249 then 0x9f02255275d152edf0484f1aaffcfaf3c52 else 0) else (if j < 285 then (if j = 255 then 0x7d7f35bd4f1f7ff45faf454f45ffd438bc3 else 0) else (if j = 285 then 0x7abff40b004e12a8977760763385864bf87 else 0))))) else (if j < 347 then (if j < 334 then (if j < 320 then (if j = 300 then 0x7afff4bf7755d0d5639d4e35a84d8629b2f else 0) else (if j = 320 then 0x7b3fc4cb2d389308a7674a3552c9a54b3ff else 0)) else (if j < 343 then (if j = 334 then 0xff54369d9e78994dfdf6a09effd6834782 else 0) else (if j < 346 then (if j = 343 then 0xaf8ffd95e3098604c7f0073d552345240 else 0) else (if j = 346 then 0x6f08ffd59e8d3050c93f5888fc1134bd70 else 0)))) else (if j < 363 then (if j < 360 then (if j = 347 then 0x1236d3e9a2f58a647bca51cabea58039bff else 0) else (if j = 360 then 0x2539a49939ec8ff40bee4c545e891a33bff else 0)) else (if j < 378 then (if j = 363 then 0x6381e58a3ecc4d7da4f073cd0ffd35cf4f1 else 0) else (if j < 399 then (if j = 378 then 0x1ffbd4a961efcd23d3f0398e1ffd3a50fbd else 0) else (if j = 399 then 0x843ff58f713e119623933e3a55b95e44386 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 376 then (if j < 346 then (if j < 331 then (if j = 327 then 0x803ffbfa7a95aeb3f04b606d20eb516aa78 else 0) else (if j = 331 then 0x80001661ee97dc0a51c8985e274a3074de9 else 0)) else (if j < 360 then (if j = 346 then 0x800017ee078fdb16fe4f75dcf6669d8620c else 0) else (if j = 360 then 0x800018cd5162ed7891f7885806a6b5959ab else 0))) else (if j < 402 then (if j < 391 then (if j = 376 then 0x800019355c8f28eb2cc18cd3d7be7c96dc9 else 0) else (if j = 391 then 0x8000167da94276f75e69599219568e93e47 else 0)) else (if j < 406 then (if j = 402 then 0x800014b2c3a803ca22ad92a3d861b467e0f else 0) else (if j = 406 then 0x803a3f6df17c04e91dafffd894da2d44e02 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 85 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 85 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 85 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 85 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 85 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 85 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 85 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 85 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 85 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 85 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 85 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 85 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 85 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 85 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 85 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 85 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 85 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 85 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 85 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 85 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 85 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 85 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 85 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 85 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 85 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 85 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 85. -/
theorem checked : Rows 85 86 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row085

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
