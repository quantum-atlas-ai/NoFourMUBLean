import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row335

private def orth (j : Nat) : Nat := (if j < 186 then (if j < 89 then (if j < 52 then (if j < 28 then (if j < 8 then (if j = 3 then 0xa00013b162503a945bb37493f3cfa735f7e else 0) else (if j = 8 then 0x7d3ffe2108f44f45a942e6d0fe3dcd530ad else 0)) else (if j < 50 then (if j = 28 then 0x878013c57d4e36b6036f6dd2e54f4f35ba2 else 0) else (if j = 50 then 0x80bffec97e4891dd2947cf8fc501b5ead26 else 0))) else (if j < 73 then (if j < 61 then (if j = 52 then 0xa78013455a357ab597f083d4141377203b5 else 0) else (if j = 61 then 0xc4b9ff7d3d2978767d19d7cba51fff4159d else 0)) else (if j < 74 then (if j = 73 then 0x783ffea1fb3dcfed4117e351c58d0bf0927 else 0) else (if j < 81 then (if j = 74 then 0xe17321ff9945378749894ef883cbff41d45 else 0) else (if j = 81 then 0xd9b8536baa2af8e7f54649f7948fff2819f else 0))))) else (if j < 137 then (if j < 108 then (if j < 106 then (if j = 89 then 0x763f0ee514ffc885395ef2cd8f699b424df else 0) else (if j = 106 then 0x7dbfff1cf7f30c05c944e1921f41d4328eb else 0)) else (if j < 133 then (if j = 108 then 0xcc771e392d39fc65793affd0664b59448fe else 0) else (if j = 133 then 0xdd37c24f7c24bb88c57639fcc4f3ff498ec else 0))) else (if j < 146 then (if j < 143 then (if j = 137 then 0xf13971d3c43a3cd6c961517ff3c3e639102 else 0) else (if j = 143 then 0xcabb9fe938237a35b930e80e55bbff39129 else 0)) else (if j < 148 then (if j = 146 then 0xd2f83fb1093cb7c51557da8f045bff51d49 else 0) else (if j < 153 then (if j = 148 then 0xd1bdb38b5524fa38358540b7a53fff3d940 else 0) else (if j = 153 then 0x8b7f8ed4b5ffcd652179fed17df1d05604b else 0)))))) else (if j < 262 then (if j < 241 then (if j < 219 then (if j < 198 then (if j = 186 then 0x8038b4a3a1d6001626566ef34dc9a0408fd else 0) else (if j = 198 then 0x837d5e34f3f20ae525c2ffcfbec93c49cf1 else 0)) else (if j < 232 then (if j = 219 then 0xe236bf74cb443da4e933ffcfb47fb74d0fb else 0) else (if j = 232 then 0x77fffe5dbf45d4acf10ed78d763984d6d5e else 0))) else (if j < 246 then (if j < 244 then (if j = 241 then 0xd4fabfbd242a3db5311effca4527d845128 else 0) else (if j = 244 then 0x7f3ffe31be410eede14cf34fb68536e08de else 0)) else (if j < 249 then (if j = 246 then 0xdbf66fbcd743b9757d37df950493ff41d07 else 0) else (if j < 255 then (if j = 249 then 0xe53a735bb8227dc625846c3784d7ff1b138 else 0) else (if j = 255 then 0xc774cf85383cb455e936c21394efff47169 else 0))))) else (if j < 360 then (if j < 334 then (if j < 293 then (if j = 262 then 0x8d3ffeb1a14b49ad9986efd5c4d518f44c6 else 0) else (if j = 293 then 0x873ffe613d49905e117cdacf75bdd4e5cc3 else 0)) else (if j < 347 then (if j = 334 then 0x79bffe2d49fc4d5638d9e3cdde6a09464d7 else 0) else (if j < 356 then (if j = 347 then 0x7efe7e2518ffcf459507eb4e9dae175a07f else 0) else (if j = 356 then 0xb940145dbc147845bfe9aa1323d35327343 else 0)))) else (if j < 365 then (if j < 363 then (if j = 360 then 0x873ffe84afec0df545cff9932e61584f0bb else 0) else (if j = 363 then 0xeaf32053a248bb77619948fe63a3ff568b7 else 0)) else (if j < 378 then (if j = 365 then 0x87401239624efbf56bbc5c1034d7e82a3c8 else 0) else (if j < 398 then (if j = 378 then 0x81fcee2d20facab53971ffcd5ddd9556cc5 else 0) else (if j = 398 then 0xc6baae552049fff594c0f28ad583993dd98 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 393 then (if j = 360 then 0x8000173d9361ac8822486d22580a4273615 else 0) else (if j = 393 then 0x803ffc9d2885f3f451477c1666fe6c62af5 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 335 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 335 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 335 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 335 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 335 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 335 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 335 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 335 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 335 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 335 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 335 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 335 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 335 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 335 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 335 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 335 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 335 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 335 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 335 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 335 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 335 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 335 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 335 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 335 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 335 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 335 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 335. -/
theorem checked : Rows 335 336 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row335

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
