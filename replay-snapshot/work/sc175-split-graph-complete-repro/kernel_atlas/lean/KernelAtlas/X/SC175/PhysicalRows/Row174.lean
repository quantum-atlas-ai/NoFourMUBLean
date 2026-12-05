import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row174

private def orth (j : Nat) : Nat := (if j < 198 then (if j < 87 then (if j < 37 then (if j < 15 then (if j < 10 then (if j = 8 then 0x694012e9526779f38bd559d40327cc4a79b else 0) else (if j = 10 then 0xdc345d5d4757d2cffcd9d94796a1ecd493c else 0)) else (if j < 34 then (if j = 15 then 0x80401e2d236139f41928e114235faa59952 else 0) else (if j = 34 then 0xe92e1cf9c55dcf7f3cc0ffcea6410bd452b else 0))) else (if j < 48 then (if j < 47 then (if j = 37 then 0xeeb23e0d805fcf4ffc8bfa89b56979d9542 else 0) else (if j = 47 then 0xdc2f03ea276d801dffa95d52e385b3e9f21 else 0)) else (if j < 50 then (if j = 48 then 0x7a801d2150eb15d4d928bc523d5e066dcd8 else 0) else (if j < 73 then (if j = 50 then 0x2a3a5493ff50f7d39d36837ac2f73937176 else 0) else (if j = 73 then 0x1cb474d7ff38f9955cfb6ff6741f8f269a9 else 0))))) else (if j < 121 then (if j < 98 then (if j < 89 then (if j = 87 then 0x6b801ed92e5a38d2b979de160403c85bcf1 else 0) else (if j = 89 then 0x704015292d6f78726bab5a5bd19b8867b4d else 0)) else (if j < 106 then (if j = 98 then 0xa8801d890dda4e54562df0540e38a467d2e else 0) else (if j = 106 then 0x760014ed105638c383f2775c61076b53365 else 0))) else (if j < 138 then (if j < 129 then (if j = 121 then 0xe3f1dddd4e630c1ffceff00de49daee090a else 0) else (if j = 129 then 0x7b801dc917d254356593ccd74d598e59510 else 0)) else (if j < 153 then (if j = 138 then 0x68801e75535537648924d75404d3b74c148 else 0) else (if j < 173 then (if j = 153 then 0x478012351b8d38a37fbb1c14c4fbf4477f5 else 0) else (if j = 173 then 0x74007df4fd60bce44d24ffd6e48340510f0 else 0)))))) else (if j < 323 then (if j < 257 then (if j < 232 then (if j < 216 then (if j = 198 then 0x4f0324712e8df6921b8f37dce25bff5ff40 else 0) else (if j = 216 then 0x93401e1135ebcd14dd90ec4fedfd5b5d501 else 0)) else (if j < 244 then (if j = 232 then 0x1e74c34fff50b964a92d5e3c72dba544554 else 0) else (if j = 244 then 0xc7903ebff2dbcc4f5485b79142bfd2f140 else 0))) else (if j < 293 then (if j < 285 then (if j = 257 then 0x94801d610be5948401bfd7d4fcfd677a8c1 else 0) else (if j = 285 then 0xe337dd7535630e8ffcfae48de511a3e6d0e else 0)) else (if j < 300 then (if j = 293 then 0x247ff477f94a3a32b97187baf39f5837d15 else 0) else (if j < 320 then (if j = 300 then 0xe3adfd6580554b7ffd1cf39085c543e48e4 else 0) else (if j = 320 then 0xceb73cbcd96e50dffd34df4c75b61dcdcfc else 0))))) else (if j < 347 then (if j < 343 then (if j < 334 then (if j = 323 then 0xe337a0c9f68d001feba9560f5269ccf038e else 0) else (if j = 334 then 0x7cc014d17a5038038fae7a169233785bb3d else 0)) else (if j < 346 then (if j = 343 then 0x84401db95654bc045516f811c4cb4e53936 else 0) else (if j = 346 then 0x8c401d8d1361fd234961fd5573af4363cf8 else 0))) else (if j < 362 then (if j < 360 then (if j = 347 then 0x6b0013bd6a71388393774d52d4579758f8e else 0) else (if j = 360 then 0x4d83a295127ff833b7da3a1853b7ff4339a else 0)) else (if j < 376 then (if j = 362 then 0x66039f013852b6945d3dcad3b45fff4b159 else 0) else (if j < 399 then (if j = 376 then 0xf570be89ab574bbffc9cf95054591ff3114 else 0) else (if j = 399 then 0xdf718d515c594faffcf2f549c6a5aecd503 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 399 then (if j < 391 then (if j < 360 then (if j = 346 then 0x8000186a0aa01367e22d5b63c7a5ca98245 else 0) else (if j = 360 then 0x800019ad8f69243832128564270199a39c3 else 0)) else (if j < 392 then (if j = 391 then 0x80001a32552d3905bd6b81a62851e17a1bb else 0) else (if j = 392 then 0x803ff8323e6cdd63b73f909c0459eeca1d1 else 0))) else (if j < 401 then (if j < 400 then (if j = 399 then 0x8000183e5f6aa3d4ba7d5be9570df485630 else 0) else (if j = 400 then 0x8000158a417aeeaa01078b2787f59f855aa else 0)) else (if j < 403 then (if j = 401 then 0x803ff26844b16a87c3c5b15edac1866e55f else 0) else (if j = 403 then 0x803f85931099d2006feb8b9285cceb937ff else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 174 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 174 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 174 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 174 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 174 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 174 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 174 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 174 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 174 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 174 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 174 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 174 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 174 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 174 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 174 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 174 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 174 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 174 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 174 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 174 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 174 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 174 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 174 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 174 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 174 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 174 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 174. -/
theorem checked : Rows 174 175 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row174

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
