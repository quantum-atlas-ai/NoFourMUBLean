import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row222

private def orth (j : Nat) : Nat := (if j < 204 then (if j < 97 then (if j < 35 then (if j < 16 then (if j = 14 then 0x807ff4f123f9519f40d24a1bbec8ffebcbe else 0) else (if j < 25 then (if j = 16 then 0x26f425a7444ed21ffcf842fd652d28df130 else 0) else (if j = 25 then 0x9fc0190b5255f610f179607ad3f3de35921 else 0))) else (if j < 58 then (if j < 43 then (if j = 35 then 0x11ee152f585b5ad113ff24bfd4892b64b92 else 0) else (if j = 43 then 0x1d71a6934547145ffcb6427d0540b4dddac else 0)) else (if j < 77 then (if j = 58 then 0x86be943d51ffcfbef8e7625e9d9516efc55 else 0) else (if j = 77 then 0x79bffddd0446961fa91ff516745ce2e5936 else 0)))) else (if j < 169 then (if j < 149 then (if j < 109 then (if j = 97 then 0x65fffdc556395ddf709bda52169453f9d97 else 0) else (if j = 109 then 0x2c3075f70f46156fdd0f49fff528f2c518a else 0)) else (if j < 155 then (if j = 149 then 0x102d559b2b355f32a7ff2737e4495395f2a else 0) else (if j = 155 then 0x78fffe313f3459af48f8e9d526447cec948 else 0))) else (if j < 190 then (if j < 177 then (if j = 169 then 0x79bdc4810bffd24ef4f5559abe3cd7fbcab else 0) else (if j = 177 then 0x777ffd49613e98ff8ce2ec952554b2d699b else 0)) else (if j < 191 then (if j = 190 then 0x2372d62b2738972ffcfb3e3d8624e0d9961 else 0) else (if j = 191 then 0x7c3ffe60de359eff6ceafbca556cfff8132 else 0))))) else (if j < 289 then (if j < 231 then (if j < 210 then (if j = 204 then 0x83fff4d531f1cd9f113653d70e0d3ff849d else 0) else (if j < 230 then (if j = 210 then 0xd7255f359595b9123c62af835b4bd6abff else 0) else (if j = 230 then 0xcf7d4c7394cdc4283ff29b883fd3f7e39d else 0))) else (if j < 245 then (if j < 235 then (if j = 231 then 0x847e840cfafa0edf116a5593feb50affcb6 else 0) else (if j = 235 then 0x843e45858dffd2ae704c56699d4923cf85b else 0)) else (if j < 279 then (if j = 245 then 0x8000d8676451385061a24e3ff38f8e47d39 else 0) else (if j = 279 then 0x76bffdf57b480ffef52bdedec5c46bd5965 else 0)))) else (if j < 337 then (if j < 299 then (if j < 290 then (if j = 289 then 0x243685238d51d07fe8e34ab855110affd04 else 0) else (if j = 290 then 0x1935d44b3b6c9a522fd12c3ff4415259f87 else 0)) else (if j < 325 then (if j = 299 then 0x18b4258f953895fffcc8403ab5f4aefd934 else 0) else (if j = 325 then 0x2cb505473052d2bffd0a53fcf494ecdad67 else 0))) else (if j < 371 then (if j < 358 then (if j = 337 then 0x677ffe11793d165fb8bdd81cb63808e5da7 else 0) else (if j = 358 then 0x70bdce19023d1dcea101e00e5660d6ffd2f else 0)) else (if j < 384 then (if j = 371 then 0x3632e5d6e856130fcd284d3ff4b96ab655d else 0) else (if j = 384 then 0x7abff5c14cff122f48543ce5ee6d16d6ca4 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 390 then (if j < 333 then (if j = 199 then 0x8000177683a1d416763a7316faa92aa924c else 0) else (if j = 333 then 0x80001bf0fea012d8fa1c9113e9b953a2e32 else 0)) else (if j < 398 then (if j = 390 then 0x800019e1bfc61df868b887560aa9cd8c5db else 0) else (if j = 398 then 0x803cb7b20e8e76b98001b0d6a88129a69f1 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 222 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 222 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 222 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 222 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 222 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 222 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 222 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 222 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 222 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 222 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 222 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 222 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 222 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 222 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 222 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 222 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 222 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 222 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 222 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 222 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 222 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 222 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 222 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 222 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 222 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 222 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 222. -/
theorem checked : Rows 222 223 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row222

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
