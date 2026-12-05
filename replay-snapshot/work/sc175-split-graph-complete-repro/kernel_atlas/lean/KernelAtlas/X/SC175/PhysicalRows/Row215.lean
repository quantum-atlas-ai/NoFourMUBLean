import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row215

private def orth (j : Nat) : Nat := (if j < 173 then (if j < 89 then (if j < 37 then (if j < 15 then (if j < 10 then (if j = 8 then 0x18b542b967f9d2658f7b5e10fd9d3138bff else 0) else (if j = 10 then 0x88bff39b9f1f147903774b7d1289454f3df else 0)) else (if j < 34 then (if j = 15 then 0x176ceffcefde146564fbd510bf04955b1e0 else 0) else (if j = 34 then 0x7dbff4c76e3899f5fb62533686a52b44f65 else 0))) else (if j < 74 then (if j < 61 then (if j = 37 then 0x8afff4736330565857454e39d375605439f else 0) else (if j = 61 then 0x7a7ff36993423aa63f52501258878c3cefb else 0)) else (if j < 81 then (if j = 74 then 0x6640149585e212ee510b61cd9e8109dbd88 else 0) else (if j < 87 then (if j = 81 then 0x818014b982e6d4de30dc4e51dd6913f2176 else 0) else (if j = 87 then 0x1a74affce2d959050ce8e80fbf90bc61141 else 0))))) else (if j < 138 then (if j < 121 then (if j < 106 then (if j = 89 then 0x2174f3f53be991658baa574e4ffd3f4bf53 else 0) else (if j = 106 then 0x1af5236141eccdc637cb64903ffd392ef77 else 0)) else (if j < 137 then (if j = 121 then 0x84bff3d38836554883374b3653a5bc39fe3 else 0) else (if j = 137 then 0x7cc0144606e10ded752964ceee895edd50a else 0))) else (if j < 146 then (if j < 143 then (if j = 138 then 0x16b1cffd0bd68f364517d4116e609d58205 else 0) else (if j = 143 then 0x76fff365783ebed543773c54691f7034741 else 0)) else (if j < 148 then (if j = 146 then 0x7bfff5d97438f9a4bf6a4ed3355391437a1 else 0) else (if j < 153 then (if j = 148 then 0x9980151de3df928c751452d5ddd95ce34f9 else 0) else (if j = 153 then 0x2bb7c4a100f59205b77544932d215c46bff else 0)))))) else (if j < 300 then (if j < 241 then (if j < 198 then (if j < 176 then (if j = 173 then 0xf729ffccfec1765a4a4fa113f350336d5a else 0) else (if j = 176 then 0x5d39fd8b8f3e65270801dff3e714fa3f986 else 0)) else (if j < 219 then (if j = 198 then 0x2cbaa484e1ef95f4abb849122ffcf157b6b else 0) else (if j = 219 then 0x897ff65949453bb4174c3ada35bb6144f90 else 0))) else (if j < 249 then (if j < 246 then (if j = 241 then 0x83bff499704c3bd477603956288b5b48b1a else 0) else (if j = 246 then 0x7ffff52935303f953f7843975563a92e3c4 else 0)) else (if j < 255 then (if j = 249 then 0x9cc013fa10dc559e04a75d96af24f8f8c7c else 0) else (if j < 285 then (if j = 255 then 0x79fff4d93930bce5939d4c516693de32f6c else 0) else (if j = 285 then 0x793ff2bb37391779c3515a36c2656e4c3f5 else 0))))) else (if j < 346 then (if j < 320 then (if j < 319 then (if j = 300 then 0x7abff38bb43955d6ab7e4fb5a6c58421fac else 0) else (if j = 319 then 0x65fbbfffa40158690c8fe2b8d548e43b5c5 else 0)) else (if j < 334 then (if j = 320 then 0x79bb2433393198f9331a4ff302e99151bff else 0) else (if j < 343 then (if j = 334 then 0x337a1cd7bfecdf5b3cd64c97ffd4d307c8 else 0) else (if j = 343 then 0x106ceffd2fdd1175fcc7e60efe60eb49dcf else 0)))) else (if j < 360 then (if j < 347 then (if j = 346 then 0x176ddfc51ddb99457891e7ce1ffd134ed34 else 0) else (if j = 347 then 0x15b6730958fc10d59b83520c9dc57642bff else 0)) else (if j < 378 then (if j = 360 then 0x26f953f8fdf95345379f4ad57e20f440bff else 0) else (if j < 399 then (if j = 378 then 0x1c7d045508ffd2b437ad3a4c3fbd3458bcf else 0) else (if j = 399 then 0x83bff46bae209607737a3d79548d4d44bf4 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 398 then (if j < 378 then (if j = 376 then 0x800018ed799b277a20e29ad928c2418597b else 0) else (if j < 391 then (if j = 378 then 0x80001b32726a6216296faa640686366b593 else 0) else (if j = 391 then 0x8000174dd049b1f706577018a86e728ae00 else 0))) else (if j < 402 then (if j < 399 then (if j = 398 then 0x8000199e02815d9b1cf39e22b67db38ade0 else 0) else (if j = 399 then 0x800019f1e47ae35651eca41a58ce4578572 else 0)) else (if j < 406 then (if j = 402 then 0x8002851ae2a90019e2bb96a5993d705ae23 else 0) else (if j = 406 then 0x803f4ffdba8244e9e178f69ed42e133d227 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 215 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 215 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 215 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 215 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 215 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 215 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 215 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 215 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 215 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 215 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 215 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 215 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 215 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 215 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 215 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 215 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 215 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 215 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 215 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 215 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 215 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 215 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 215 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 215 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 215 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 215 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 215. -/
theorem checked : Rows 215 216 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row215

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
