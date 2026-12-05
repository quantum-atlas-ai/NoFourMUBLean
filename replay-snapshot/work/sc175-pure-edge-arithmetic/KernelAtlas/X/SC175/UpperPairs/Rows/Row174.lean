import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row174
private def orth (j : Nat) : Nat := (if j < 323 then (if j < 257 then (if j < 232 then (if j < 216 then (if j = 198 then 0x4f0324712e8df6921b8f37dce25bff5ff40 else 0) else (if j = 216 then 0x93401e1135ebcd14dd90ec4fedfd5b5d501 else 0)) else (if j < 244 then (if j = 232 then 0x1e74c34fff50b964a92d5e3c72dba544554 else 0) else (if j = 244 then 0xc7903ebff2dbcc4f5485b79142bfd2f140 else 0))) else (if j < 293 then (if j < 285 then (if j = 257 then 0x94801d610be5948401bfd7d4fcfd677a8c1 else 0) else (if j = 285 then 0xe337dd7535630e8ffcfae48de511a3e6d0e else 0)) else (if j < 300 then (if j = 293 then 0x247ff477f94a3a32b97187baf39f5837d15 else 0) else (if j < 320 then (if j = 300 then 0xe3adfd6580554b7ffd1cf39085c543e48e4 else 0) else (if j = 320 then 0xceb73cbcd96e50dffd34df4c75b61dcdcfc else 0))))) else (if j < 347 then (if j < 343 then (if j < 334 then (if j = 323 then 0xe337a0c9f68d001feba9560f5269ccf038e else 0) else (if j = 334 then 0x7cc014d17a5038038fae7a169233785bb3d else 0)) else (if j < 346 then (if j = 343 then 0x84401db95654bc045516f811c4cb4e53936 else 0) else (if j = 346 then 0x8c401d8d1361fd234961fd5573af4363cf8 else 0))) else (if j < 362 then (if j < 360 then (if j = 347 then 0x6b0013bd6a71388393774d52d4579758f8e else 0) else (if j = 360 then 0x4d83a295127ff833b7da3a1853b7ff4339a else 0)) else (if j < 376 then (if j = 362 then 0x66039f013852b6945d3dcad3b45fff4b159 else 0) else (if j < 399 then (if j = 376 then 0xf570be89ab574bbffc9cf95054591ff3114 else 0) else (if j = 399 then 0xdf718d515c594faffcf2f549c6a5aecd503 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 399 then (if j < 391 then (if j < 360 then (if j = 346 then 0x8000186a0aa01367e22d5b63c7a5ca98245 else 0) else (if j = 360 then 0x800019ad8f69243832128564270199a39c3 else 0)) else (if j < 392 then (if j = 391 then 0x80001a32552d3905bd6b81a62851e17a1bb else 0) else (if j = 392 then 0x803ff8323e6cdd63b73f909c0459eeca1d1 else 0))) else (if j < 401 then (if j < 400 then (if j = 399 then 0x8000183e5f6aa3d4ba7d5be9570df485630 else 0) else (if j = 400 then 0x8000158a417aeeaa01078b2787f59f855aa else 0)) else (if j < 403 then (if j = 401 then 0x803ff26844b16a87c3c5b15edac1866e55f else 0) else (if j = 403 then 0x803f85931099d2006feb8b9285cceb937ff else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 174 orth unbiased (174 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 174 orth unbiased (174 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 174 orth unbiased (174 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 174 orth unbiased (174 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 174 orth unbiased (174 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 174 orth unbiased (174 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 174 orth unbiased (174 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 174 orth unbiased (174 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 174 orth unbiased (174 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 174 orth unbiased (174 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 174 orth unbiased (174 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 174 orth unbiased (174 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 174 orth unbiased (174 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 174 orth unbiased (174 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 10 (fun d => checkPair 174 orth unbiased (174 + (224 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 174 pass both released edge tests. -/
theorem checked : Rows 174 175 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row174

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
