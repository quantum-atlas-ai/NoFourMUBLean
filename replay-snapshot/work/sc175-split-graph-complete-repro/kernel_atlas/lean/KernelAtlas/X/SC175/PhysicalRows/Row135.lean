import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row135

private def orth (j : Nat) : Nat := (if j < 153 then (if j < 89 then (if j < 37 then (if j < 15 then (if j < 10 then (if j = 8 then 0x29b5f40d0fffd5a4b3684b552dccf6477fb else 0) else (if j = 10 then 0x87bff423da1596c6abb234bf85c8cf453e1 else 0)) else (if j < 34 then (if j = 15 then 0x1ab2ce0ce9f19b4508d9e1d15ffc9254d80 else 0) else (if j = 34 then 0x7f7ff59fa82cdd63c7773cb71958cc45369 else 0))) else (if j < 74 then (if j < 61 then (if j = 37 then 0x8afff53ba1259945c776347bf6bcef4d39f else 0) else (if j = 61 then 0x71bff7096c2c310643825f91157fb542754 else 0)) else (if j < 81 then (if j = 74 then 0x4d801510cefa52afa0f348cb1f4899e5e2a else 0) else (if j < 87 then (if j = 81 then 0x6a80157ce6f8155f04c53590adf8b7f5216 else 0) else (if j = 87 then 0x28795d70d5ea22346cebeb924ffcd3608d9 else 0))))) else (if j < 137 then (if j < 108 then (if j < 106 then (if j = 89 then 0x2b75f4e4e7f1948487b043922ffcf558b7a else 0) else (if j = 106 then 0x26364478d6fa112553bf52137ffcef3e39b else 0)) else (if j < 121 then (if j = 108 then 0x7ebff6dd413ff5d4a781301a26f74444b8d else 0) else (if j < 133 then (if j = 121 then 0x85bff463cf2b17a60f702ff906a55633be3 else 0) else (if j = 133 then 0x5740154ccdeb946ec13c4e8cfce8eae3646 else 0)))) else (if j < 143 then (if j < 138 then (if j = 137 then 0x660014bd5ff84e5eb10048cccf10f0ea9b3 else 0) else (if j = 138 then 0x17f97dece2fad7356ce9e6122ffc924c584 else 0)) else (if j < 146 then (if j = 143 then 0x703ff6816827b575ab99479326679e39793 else 0) else (if j < 148 then (if j = 146 then 0x733ff97d612baeb4ab7d5f9392ef9c45fdc else 0) else (if j = 148 then 0x814015dd22f054cd84fa3653fe18f9eadbe else 0)))))) else (if j < 320 then (if j < 241 then (if j < 198 then (if j < 173 then (if j = 153 then 0x3a37c5a0c4f9d504c76c31d79d5922527ff else 0) else (if j = 173 then 0x1bb79d84b7ff5fd500aeffd38fa11c358ef else 0)) else (if j < 219 then (if j = 198 then 0x387b45748ff8d853c7bb34d64ffca864392 else 0) else (if j = 219 then 0x82fff9993b3cb0c43755481a838b644b3c6 else 0))) else (if j < 249 then (if j < 246 then (if j = 241 then 0x7d7ff771564071c4ab86441585ef7650767 else 0) else (if j = 246 then 0x77bff88d251ab675af7c5297331fc12fffb else 0)) else (if j < 285 then (if j = 249 then 0x830014ad53f0964ea4b446539efca4fe950 else 0) else (if j < 300 then (if j = 285 then 0x797ff37f8a2a59673b8a40ba25c0f1423f4 else 0) else (if j = 300 then 0x7dbff417ef2ad8d4d3a137b6e9212624fb2 else 0))))) else (if j < 360 then (if j < 343 then (if j < 334 then (if j = 320 then 0x78fb649f8729da16df5239f615c53145fff else 0) else (if j = 334 then 0x1b77237d19ffd384afa64ecfbf8d07477c4 else 0)) else (if j < 346 then (if j = 343 then 0xab4ae8512fe9935147bffce3ff0ea3a94d else 0) else (if j < 347 then (if j = 346 then 0x21b27dad22e760c52083ef4f4ffd414d0dc else 0) else (if j = 347 then 0x2736d4450dfe14c477813b121e012e51bff else 0)))) else (if j < 363 then (if j < 362 then (if j = 360 then 0x37795514afffd5f497883dd8de04d34bff9 else 0) else (if j = 362 then 0x1e799ea89cffd9d3c12ee8d4eefc25611a7 else 0)) else (if j < 378 then (if j = 363 then 0x454014290cf7502f95265f881f18c1df9fc else 0) else (if j < 399 then (if j = 378 then 0x2efbe54ccdffd5d36fa92a125f4cff63fd3 else 0) else (if j = 399 then 0x843ff4e3e01a98a54fa12b7a3745043bfec else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 376 then (if j < 346 then (if j = 255 then 0x8000156e588526c8bd9e77253a354c9c188 else 0) else (if j = 346 then 0x800018e9d19014a7469a69e7679d7f8c64b else 0)) else (if j < 391 then (if j = 376 then 0x80001869759ee4ba91078adbe8f1ef95996 else 0) else (if j = 391 then 0x8000171dbb5173b6fe3f5dd7891a4793e36 else 0))) else (if j < 398 then (if j < 394 then (if j = 392 then 0x803ffcf0f95124f86a2068f1f8e4ea6fa5d else 0) else (if j = 394 then 0x803ffb4b0ca00f186c975858d87eb26a697 else 0)) else (if j < 406 then (if j = 398 then 0x800018de4692dcbb449d88e548ad5c96da8 else 0) else (if j = 406 then 0x803effe1978906ea913bffe0e4e17d43e2f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 135 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 135 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 135 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 135 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 135 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 135 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 135 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 135 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 135 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 135 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 135 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 135 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 135 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 135 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 135 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 135 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 135 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 135 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 135 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 135 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 135 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 135 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 135 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 135 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 135 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 135 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 135. -/
theorem checked : Rows 135 136 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row135

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
