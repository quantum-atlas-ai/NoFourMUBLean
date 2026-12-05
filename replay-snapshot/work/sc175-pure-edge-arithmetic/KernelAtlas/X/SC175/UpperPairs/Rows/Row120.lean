import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row120
private def orth (j : Nat) : Nat := (if j < 293 then (if j < 216 then (if j < 153 then (if j < 129 then (if j = 121 then 0xf4b0effd54548cef18c8fd4a33bd98f111d else 0) else (if j < 138 then (if j = 129 then 0x66401f9902de54556101d9141df5fc424d9 else 0) else (if j = 138 then 0x5e017ffd5449f58538dfda109507ef3b572 else 0))) else (if j < 173 then (if j = 153 then 0x430411795f80f7a4bf97458e85b3d4313ff else 0) else (if j < 198 then (if j = 173 then 0x6b40af6505537c04fcd5ffd2e4d78a40d11 else 0) else (if j = 198 then 0x4544d34167857702f78854d6e323ff44b66 else 0)))) else (if j < 257 then (if j < 232 then (if j = 216 then 0x7d401f7d22eed014cd10ef8dde55d34c0cd else 0) else (if j < 244 then (if j = 232 then 0x1875512fba5a3a96b53d4c7ff21fe350d22 else 0) else (if j = 244 then 0x137702ff4b3a7b47a56f4fb833f7ff4612b else 0))) else (if j < 262 then (if j = 257 then 0x80401f3d02ebd543c939e151bda5cf66490 else 0) else (if j < 285 then (if j = 262 then 0x157f333fb63afbb5bd666c760337ff2a979 else 0) else (if j = 285 then 0xf1368ffd3c51900ec0cff00a743188f2d3a else 0))))) else (if j < 346 then (if j < 320 then (if j < 300 then (if j = 293 then 0x20fff2c36751fc9591746bfd234f9c4c8dd else 0) else (if j < 317 then (if j = 300 then 0xf46cbf3d9344cb5f68fcffcd552d26f5ce4 else 0) else (if j = 317 then 0x72c01f2d61e410e534ead50ddf39d640d28 else 0))) else (if j < 334 then (if j = 320 then 0xeb3a3ffcb15a4fcff0effdc5345209e84f8 else 0) else (if j < 343 then (if j = 334 then 0x6f80132dc04b37a487ad8b91237b8b41354 else 0) else (if j = 343 then 0x79401f55544bfa44f4c6f64e55139944555 else 0)))) else (if j < 362 then (if j < 347 then (if j = 346 then 0x82001f2d1958bb33fd09f752e3f38e56d12 else 0) else (if j < 360 then (if j = 347 then 0x5ec012219f6ab9348f78660bd52baf3d7bd else 0) else (if j = 360 then 0x45c521a14474b95453da5453940bff2efba else 0))) else (if j < 376 then (if j = 362 then 0x5ec6ef9d494e73853d10c4936497ff4597e else 0) else (if j < 399 then (if j = 376 then 0xf92d6ffdaf4e8daeac93f25053e117f953d else 0) else (if j = 399 then 0xeff0bf69574a102f5cceffc5e5dd9cdf113 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 327 then (if j < 317 then (if j = 173 then 0x80001849997f19a9ca4d805bf771bc92e5e else 0) else (if j = 317 then 0x800015ca72915d19f98881201645df91247 else 0)) else (if j < 372 then (if j = 327 then 0x803ffb8625b598b2b1ecb005eb521a50ab1 else 0) else (if j = 372 then 0x800016e9f1326978b2c9755f16b5fb88671 else 0))) else (if j < 399 then (if j < 392 then (if j = 391 then 0x80001ad6592b7b7559378f6408ca136a993 else 0) else (if j = 392 then 0x803ff7f281675e63a7179b99d5e9b9d0182 else 0)) else (if j < 401 then (if j = 399 then 0x800018163a6de325927379222809f572a3a else 0) else (if j < 403 then (if j = 401 then 0x803ff1b067acac27dfc2c2192b6d8061d83 else 0) else (if j = 403 then 0x803f05bf3b93128033d5950cc6e502897ff else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 120 orth unbiased (120 + (272 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 120 pass both released edge tests. -/
theorem checked : Rows 120 121 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16)] (by decide +kernel)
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
end Row120

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
