import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row378

private def orth (j : Nat) : Nat := (if j < 156 then (if j < 116 then (if j < 85 then (if j < 29 then (if j = 11 then 0xd0ba935518e81335cbce59d19ffd1a3c377 else 0) else (if j = 29 then 0xcaf563537a3298a8ff1e4f73d415973afff else 0)) else (if j < 86 then (if j = 85 then 0xe07bd398e1ffd3a50fbd4a961efcd23d3f0 else 0) else (if j = 86 then 0x9300154d32373c8593734895b65bd52e75d else 0))) else (if j < 135 then (if j < 132 then (if j = 116 then 0x7e3eff50ebdbdb55c8abed121ffd18470f8 else 0) else (if j = 132 then 0xe2329417cc19d6781f5a3eba046d523e7ff else 0)) else (if j < 152 then (if j = 135 then 0xd17be2a125f4cff63fd354ccdffd5d36fa9 else 0) else (if j = 152 then 0x7afff425cce6142da4e754142db929f78f9 else 0)))) else (if j < 215 then (if j < 196 then (if j < 161 then (if j = 156 then 0x767e6ffd01e3d3e5dcbcecd16ec4dd40da7 else 0) else (if j = 161 then 0x81bc8f98e8ce5985d4ecd5921ffcb565141 else 0)) else (if j < 209 then (if j = 196 then 0xebf6c46fc2091688238f3abff3a4e3577ee else 0) else (if j = 209 then 0x7e7fff40bce79905c4d5ef951ed4f03cd59 else 0))) else (if j < 278 then (if j < 248 then (if j = 215 then 0xe3fd03a4c3fbd3458bcf45508ffd2b437ad else 0) else (if j = 248 then 0xc9fb52e129fb0fb6e38054909d958b2dfff else 0)) else (if j < 307 then (if j = 278 then 0xca39d38d28fa53961f4d53d52ccd413b3ff else 0) else (if j < 335 then (if j = 307 then 0xd3f9236920fc9365877c4ad09db957423ff else 0) else (if j = 335 then 0x7e7ceffcd5ddd9556cc5e2d20facab53971 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 280 then (if j < 196 then (if j < 134 then (if j < 42 then (if j = 29 then 0x800018157aa49cf8121baadf29521c70930 else 0) else (if j < 86 then (if j = 42 then 0x800018c1a79aa7076974b21da94a4265535 else 0) else (if j = 86 then 0x8000189e0985dcd8adc1afa56805b471173 else 0))) else (if j < 161 then (if j < 152 then (if j = 134 then 0x800016da18b96244760db5de8a762f53927 else 0) else (if j = 152 then 0x80001921d36d1fb85223a824d6da444c5e7 else 0)) else (if j < 181 then (if j = 161 then 0x800015ea35851fe6969a9265a63a6b62dd9 else 0) else (if j = 181 then 0x80001831e2779ef70e82a2e636722b52203 else 0)))) else (if j < 221 then (if j < 209 then (if j = 196 then 0x8000189a1994e61595a8b39dc95a3d5dd4e else 0) else (if j < 215 then (if j = 209 then 0x800017a9d66b5fe902558d2646da2f6e1cb else 0) else (if j = 215 then 0x80001aa640686366b593b32726a6216296f else 0))) else (if j < 269 then (if j < 256 then (if j = 221 then 0x8000191e9562ea45599faeab376e3147969 else 0) else (if j = 256 then 0x800017f27c6d2565fe00a62aa7221a4e9a3 else 0)) else (if j < 278 then (if j = 269 then 0x80001a556f7d26584193aa9dd836327a152 else 0) else (if j = 278 then 0x800018522853a5588202a7e5c7621c7114d else 0))))) else (if j < 374 then (if j < 341 then (if j < 297 then (if j = 280 then 0x80001841c4a9e13715aea55c89ee216ed4c else 0) else (if j < 307 then (if j = 297 then 0x803ff59f056a1ef6067d9316da89cc99174 else 0) else (if j = 307 then 0x800019e2636160a63e05a9a7872a066c560 else 0))) else (if j < 349 then (if j < 342 then (if j = 341 then 0x80001986315fa72751a99fe5f7664153db9 else 0) else (if j = 342 then 0x8000155dc5bfa0f73e07755f87d22985a00 else 0)) else (if j < 359 then (if j = 349 then 0x800019627d5a2325ce1f9fe7f7022453dcf else 0) else (if j = 359 then 0x803ff8e1b551de1902ab885c7bb1f37a152 else 0)))) else (if j < 391 then (if j < 375 then (if j = 374 then 0x803ffc3d35ba57a7cd666199c7a28e69ac2 else 0) else (if j < 380 then (if j = 375 then 0x803ff511bbff612549a0c252be8a542e11e else 0) else (if j = 380 then 0x800018b26b8099f9297f9ee5d7c1a380594 else 0))) else (if j < 400 then (if j < 392 then (if j = 391 then 0x800018ba277e1f05f24793e4e86d8a6821e else 0) else (if j = 392 then 0x803e5ffd2846a026821de8a07575f342dfc else 0)) else (if j < 406 then (if j = 400 then 0x80001662359d9e9821cb98e3577df861e0c else 0) else (if j = 406 then 0x803ff831d991137d6d467bb28789a24ba38 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 378 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 378 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 378 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 378 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 378 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 378 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 378 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 378 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 378 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 378 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 378 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 378 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 378 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 378 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 378 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 378 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 378 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 378 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 378 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 378 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 378 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 378 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 378 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 378 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 378 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 378 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 378. -/
theorem checked : Rows 378 379 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row378

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
