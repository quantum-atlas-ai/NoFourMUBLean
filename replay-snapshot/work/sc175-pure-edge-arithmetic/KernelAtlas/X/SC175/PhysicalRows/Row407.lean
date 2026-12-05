import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row407

private def orth (j : Nat) : Nat := (if j < 273 then (if j < 93 then (if j < 38 then (if j = 27 then 0xa05e7841f2abb133357075eacb15bebe401 else 0) else (if j = 38 then 0xa05f181a1eacb0b359496b2c8b75a0c3801 else 0)) else (if j < 170 then (if j = 93 then 0xa3e3f7b1c2a3b45429746cb03ab9b6b9801 else 0) else (if j < 195 then (if j = 170 then 0xa22027f239acafb3813e65ac2b85b0c5801 else 0) else (if j = 195 then 0xac61f8d1d0a1b6735d38722d4ae1c6b9401 else 0)))) else (if j < 316 then (if j < 274 then (if j = 273 then 0xa01df84634b3ae635d2f6d2a9b79b2c4401 else 0) else (if j < 310 then (if j = 274 then 0xab6148c5ffa37453d50a6bed2b25c4bc401 else 0) else (if j = 310 then 0xa9e4184187a3b9a2d58d71f00aa1b1b7c01 else 0))) else (if j < 382 then (if j = 316 then 0xa09b385a52b2f091f1486b6a6b719ccd401 else 0) else (if j < 393 then (if j = 382 then 0x9da19751fcb0742329646a6e9b798ac1401 else 0) else (if j = 393 then 0xcf9676cc01837f3d64f32651ba6f44fe873 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 200 then (if j < 109 then (if j < 49 then (if j < 28 then (if j < 8 then (if j < 7 then (if j = 1 then 0x80001a5a4a8b8f24c2d0a676ec0cb388822 else 0) else (if j = 7 then 0x80394669be511ede89d55de7e891a3ffc45 else 0)) else (if j < 15 then (if j = 8 then 0x8032f682b33baa569a7487ea899a7896801 else 0) else (if j < 25 then (if j = 15 then 0x800016063aa85e4839b37566db65ccb4847 else 0) else (if j = 25 then 0x803ff9f1b9bb2263e5bf5bb1283215b2097 else 0)))) else (if j < 41 then (if j < 40 then (if j = 28 then 0x80340a85ab87d9fad940a4699725fac4001 else 0) else (if j = 40 then 0x8000160d589ba1c8827b6ba09b1e64c4c0a else 0)) else (if j < 43 then (if j = 41 then 0x8000a821df949b275e3d8e693a01e8b2c01 else 0) else (if j < 46 then (if j = 43 then 0x8033276a48699f3712818360cc6a10af001 else 0) else (if j = 46 then 0x803a15095d5e612f4e0470a838bd6dffc20 else 0))))) else (if j < 81 then (if j < 59 then (if j < 52 then (if j = 49 then 0x80037779a17bdbf886b374ab6b41cab7801 else 0) else (if j = 52 then 0x803459ad9f869b3b91459e6c4735d7c7c01 else 0)) else (if j < 67 then (if j = 59 then 0x803b49293868e34702e87a692bcd91bfc01 else 0) else (if j < 75 then (if j = 67 then 0x803ff5c1b6c918d9f1ac8aad8ac5e78bc37 else 0) else (if j = 75 then 0x803d8751b758a91666e983abfd0d1cb4c01 else 0)))) else (if j < 88 then (if j < 82 then (if j = 81 then 0x800019415689e21a1d8c92dbf99251ba059 else 0) else (if j = 82 then 0x803ff375464cdb8d17ada32be7725b57d20 else 0)) else (if j < 102 then (if j = 88 then 0x800014f4eca7e609a66f4adc4b5aa8d4c40 else 0) else (if j < 105 then (if j = 102 then 0x800699be088411b612d996f2ec3cfd9a801 else 0) else (if j = 105 then 0x803a1e621e491e2519fdf45d0945ed88001 else 0)))))) else (if j < 160 then (if j < 124 then (if j < 115 then (if j < 114 then (if j = 109 then 0x803526a2925f5f46d6a086dbfce625b1801 else 0) else (if j = 114 then 0x80398c1699728f221f1e0dabe86214ffce1 else 0)) else (if j < 117 then (if j = 115 then 0x800014292ba96449d26f52dc6b5297d4c31 else 0) else (if j < 119 then (if j = 117 then 0x803bc8392e6467f71aef7beaac6547c1801 else 0) else (if j = 119 then 0x80001865d48457a73abb83ef5b6579a6012 else 0)))) else (if j < 141 then (if j < 138 then (if j = 124 then 0x803ce6498266f0365ab992ec9c28e5bf001 else 0) else (if j = 138 then 0x800016ba2fa39c6879b180281ab1b9b1c53 else 0)) else (if j < 142 then (if j = 141 then 0x803a13f9c44ae19fd2067127996967ffc02 else 0) else (if j < 150 then (if j = 142 then 0x803ffc09e2680f4313c61f7127b5bbebd19 else 0) else (if j = 150 then 0x803ffae9b5bbdb75e5734ceb38ca4bb04db else 0))))) else (if j < 178 then (if j < 167 then (if j < 163 then (if j = 160 then 0x803c55c1bdb3dbb981e9872dba9a1194401 else 0) else (if j = 163 then 0x803ffbaddcb35b63d5c14cf1183664b1c83 else 0)) else (if j < 173 then (if j = 167 then 0x800366f96f76a0c9b2826c683a8618c4801 else 0) else (if j < 175 then (if j = 173 then 0x800018521896d8591dad96e91a358baac51 else 0) else (if j = 175 then 0x803dd52d9244966ab7ff806827168677157 else 0)))) else (if j < 190 then (if j < 183 then (if j = 178 then 0x803aa53dc544a28e5a1c69aa09756dfb801 else 0) else (if j < 188 then (if j = 183 then 0x8007a89e1c785bd6e666916a7905c2c4001 else 0) else (if j = 188 then 0x800019fe148e90d546d596b35bd4e18c869 else 0))) else (if j < 192 then (if j = 190 then 0x8033e7de31585ea79ea685211cc60ba7c01 else 0) else (if j < 199 then (if j = 192 then 0x80001835ea935be726348eea19bdebb000a else 0) else (if j = 199 then 0x8029c98a3a611ca6de5f81707a75b1a9401 else 0))))))) else (if j < 318 then (if j < 245 then (if j < 223 then (if j < 211 then (if j < 202 then (if j = 200 then 0x803ba7750a71ed26aad7862c1bcd13c8001 else 0) else (if j = 202 then 0x8000173d517c62395e756be7ba3230c2810 else 0)) else (if j < 212 then (if j = 211 then 0x803abf763e429fe425d4f69b2991d68e401 else 0) else (if j < 220 then (if j = 212 then 0x800015dd66a8e1c8664b63248aba49cac09 else 0) else (if j = 220 then 0x800013d0d2a3a89a7a853f15bb52ddd3caa else 0)))) else (if j < 236 then (if j < 226 then (if j = 223 then 0x803e8dfa2f6c8ca18b75006e57ce0bfc929 else 0) else (if j = 226 then 0x8008279d9c785c78aea9776abb3dc5b8c01 else 0)) else (if j < 237 then (if j = 236 then 0x8039356a1437606f51dc5e67f94587ffc30 else 0) else (if j < 242 then (if j = 237 then 0x803ff69191ccdf48658c8f29ab09c59245b else 0) else (if j = 242 then 0x800015f67f546859b1c356a8680295b34be else 0))))) else (if j < 281 then (if j < 252 then (if j < 247 then (if j = 245 then 0x803ff939e9ce1ef309e05931d881cfb58ba else 0) else (if j = 247 then 0x803ce821985d6d15eaa091ab2bdd1fbc001 else 0)) else (if j < 266 then (if j = 252 then 0x80001972098550a61ef58f743c68f09a00f else 0) else (if j < 267 then (if j = 266 then 0x803ff3fa07ce5c8839eb8ba75aba3a98015 else 0) else (if j = 267 then 0x803bb5798b54df0ee61b64a7188d85ffc55 else 0)))) else (if j < 299 then (if j < 295 then (if j = 281 then 0x803e3c16535811d1f7ad0d2eb7e1dbffd0f else 0) else (if j < 296 then (if j = 295 then 0x803c95a6b0e89916b907b7514fc2217f401 else 0) else (if j = 296 then 0x800019a9f6711a765e9c912937398bba0e7 else 0))) else (if j < 301 then (if j = 299 then 0x803ff76df84c1bc8b71486dffd9a0e98012 else 0) else (if j < 303 then (if j = 301 then 0x8033a5bd44c1ac9739b16e34cd08b7c0c01 else 0) else (if j = 303 then 0x8035776a9abe1726cd6fa4d50dba738f001 else 0)))))) else (if j < 358 then (if j < 347 then (if j < 325 then (if j < 321 then (if j = 318 then 0x8000185e229ad8e71a08922db941bdafc11 else 0) else (if j = 321 then 0x803cc54e09401e9f05f959a728858bffc7c else 0)) else (if j < 326 then (if j = 325 then 0x803766c6806b5a877a9c945d8c3612ae001 else 0) else (if j < 343 then (if j = 326 then 0x8000197a2f8e58a672149febb891ad9b089 else 0) else (if j = 343 then 0x8000181e3a96195909918de9aa458eacc5d else 0)))) else (if j < 354 then (if j < 350 then (if j = 347 then 0x803446c6d13568f6c26a84aac9967b98801 else 0) else (if j = 350 then 0x80001308c8a52a2ae68736d1eb1efbcd111 else 0)) else (if j < 356 then (if j = 354 then 0x803db49d6a4d611ffe2a6a6498395cf44d2 else 0) else (if j < 357 then (if j = 356 then 0x803ab9bded8d5a3c8caaa5eaf67de1ce801 else 0) else (if j = 357 then 0x8037856638e85c570548b6173f71f179c01 else 0))))) else (if j < 389 then (if j < 368 then (if j < 367 then (if j = 358 then 0x8015b87e2c6220091de7726b7b21ceba801 else 0) else (if j = 367 then 0x8039969160dbaaf659495e708ea4cbc2801 else 0)) else (if j < 371 then (if j = 368 then 0x803ff60cbad52e48357f69b8fd1036b547d else 0) else (if j < 374 then (if j = 371 then 0x803ff736e85f17e57af397128d1a2fa1482 else 0) else (if j = 374 then 0x803e98c3ff789426112958ffd74194924f2 else 0)))) else (if j < 400 then (if j < 391 then (if j = 389 then 0x803ffb2d8863963377de2a27c5d5b7a6717 else 0) else (if j < 394 then (if j = 391 then 0x8009c849a020ea087f0c41aafd5618b7801 else 0) else (if j = 394 then 0x80001a6e286e62570d9b6fe4bb75c792d08 else 0))) else (if j < 404 then (if j = 400 then 0x800015e9f85ee1a8b6cb4bad7ca6459ec12 else 0) else (if j < 405 then (if j = 404 then 0x8000197a565d11094677abe1464d3b8d63a else 0) else (if j = 405 then 0x800016adcacb2196a19e6b68aad64f9e44c else 0))))))))

private theorem window0 : allNat 16 (fun d => checkPair 407 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 407 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 407 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 407 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 407 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 407 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 407 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 407 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 407 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 407 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 407 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 407 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 407 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 407 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 407 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 407 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 407 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 407 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 407 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 407 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 407 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 407 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 407 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 407 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 407 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 407 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 407. -/
theorem checked : Rows 407 408 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row407

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
