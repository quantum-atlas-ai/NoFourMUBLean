import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row255

private def orth (j : Nat) : Nat := (if j < 248 then (if j < 156 then (if j < 113 then (if j < 85 then (if j = 24 then 0x743ff4c7cf3a7f34c4f35ffce3e7e924d3e else 0) else (if j = 85 then 0x82ff3454f45ffd438bc35bd4f1f7ff45faf else 0)) else (if j < 116 then (if j = 113 then 0x2537fe593a3d7ff3bd4dec11441bd84a534 else 0) else (if j = 116 then 0x42336b115a517ff44d8bf394f536ed61d21 else 0))) else (if j < 209 then (if j < 161 then (if j = 156 then 0x37f12b296d4cfff4d960f9126546f45954c else 0) else (if j = 161 then 0x35b7cd113c467ff3ad7dec93e3c77e63116 else 0)) else (if j < 215 then (if j = 209 then 0x3773ec01434fbff4915dfad3b517344c92e else 0) else (if j < 218 then (if j = 215 then 0x867ff4c516693de32f6c4d93930bce5939d else 0) else (if j = 218 then 0x777ff587bf467fa2852b777d33ebbc27cfb else 0))))) else (if j < 307 then (if j < 278 then (if j < 272 then (if j = 248 then 0x853f05911739bff44b8e70d132a7784d3d6 else 0) else (if j = 272 then 0x7abff403ae45ffc4c50e53ff43cbd23cd06 else 0)) else (if j < 282 then (if j = 278 then 0x7b7ff4490e4fbf2403b15f9102cfe0423d8 else 0) else (if j = 282 then 0x2af4dcc151487ff4e924f29195036e42566 else 0))) else (if j < 387 then (if j < 335 then (if j = 307 then 0x84feb4c11063bff37358528f93e38e57bda else 0) else (if j = 335 then 0x38f4cc21394efff47169f85383cb455e936 else 0)) else (if j < 389 then (if j = 387 then 0x3539ddd9054cfff4194ef7d4936fa74cd24 else 0) else (if j < 392 then (if j = 389 then 0x817ffc15a522de2a425957da24f6b4edd58 else 0) else (if j = 392 then 0x83a40ffc992e112693fa141fb5c38c822b0 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 265 then (if j < 134 then (if j < 80 then (if j < 42 then (if j < 30 then (if j = 29 then 0x80001685eb88e676c6394422471ae76be70 else 0) else (if j = 30 then 0x8000168a037b6b58fd793aa7e44f2c96dfe else 0)) else (if j < 60 then (if j = 42 then 0x80001715ab856d56f5e837dfd6db356ee7f else 0) else (if j = 60 then 0x80001732276266d7e21f41e544c2e89024c else 0))) else (if j < 125 then (if j < 96 then (if j = 80 then 0x803ff6b1e06726383e665c9ef807476dda0 else 0) else (if j = 96 then 0x8000163e106929b8fde436a714532e9621b else 0)) else (if j < 132 then (if j = 125 then 0x80001771d9726c47edc3392644af3a8ea1a else 0) else (if j = 132 then 0x800017063c7a2655be463e6576c2e56da65 else 0)))) else (if j < 199 then (if j < 159 then (if j < 135 then (if j = 134 then 0x80001606458c67a51a49356417170c68e77 else 0) else (if j = 135 then 0x8000177253a354c9c18856e588526c8bd9e else 0)) else (if j < 196 then (if j = 159 then 0x80001801499a16da5a4b575a367e5dab257 else 0) else (if j = 196 then 0x800017263d792a651e293324d6a31c6da6e else 0))) else (if j < 233 then (if j < 205 then (if j = 199 then 0x80001af6346e1f35bdf55223649ae696a1d else 0) else (if j = 205 then 0x800015f177a3982a8a5b4a1a364e7aafa6a else 0)) else (if j < 254 then (if j = 233 then 0x800018edce6065982e116ba206f2937b1f8 else 0) else (if j < 264 then (if j = 254 then 0x8000163a51646488f20d43e67476db9523d else 0) else (if j = 264 then 0x8000172d7b856d779de8411ef713126da80 else 0)))))) else (if j < 349 then (if j < 324 then (if j < 299 then (if j < 269 then (if j = 265 then 0x803ff7e17a5d2806d6e461de497adf79972 else 0) else (if j = 269 then 0x80001811be72ae566df43c61d6c70573e6d else 0)) else (if j < 322 then (if j = 299 then 0x803dc8b8b85ed309bfff3f9c150eaf5d3da else 0) else (if j = 322 then 0x803ff4f678816f3749817955f3b6e6b2620 else 0))) else (if j < 339 then (if j < 330 then (if j = 324 then 0x803ff5699357fb08e5cc2d573943e7356cc else 0) else (if j = 330 then 0x803ffb7dca83884af6084ea8a69373541d5 else 0)) else (if j < 342 then (if j = 339 then 0x803f18e7f28dcb8679474efff53a4876956 else 0) else (if j = 342 then 0x80001a1297a9287354e57a6848eaf647945 else 0)))) else (if j < 371 then (if j < 364 then (if j < 361 then (if j = 349 then 0x803ff99ed738e5a8ed4a5e5fb33fc3861e1 else 0) else (if j = 361 then 0x8000162a4e5764f8ae5254e535866d9024b else 0)) else (if j < 370 then (if j = 364 then 0x803ffab9c978540c196242e935eb914da21 else 0) else (if j = 370 then 0x80001b1d4f436688ba48821813bebaa1e47 else 0))) else (if j < 379 then (if j < 373 then (if j = 371 then 0x803cf6fd8e861066a3ed579475e22170fff else 0) else (if j = 373 then 0x803ffaf241a28ed7fd8d531d145f4f77a9f else 0)) else (if j < 382 then (if j = 379 then 0x80346d2702004f5bedc41825567f33a25f0 else 0) else (if j < 405 then (if j = 382 then 0x803ff4956aadfb254db63eac91b3c49d597 else 0) else (if j = 405 then 0x803e994220a240167b681f2eb5167e74f03 else 0)))))))

private theorem window0 : allNat 16 (fun d => checkPair 255 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 255 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 255 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 255 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 255 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 255 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 255 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 255 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 255 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 255 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 255 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 255 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 255 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 255 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 255 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 255 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 255 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 255 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 255 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 255 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 255 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 255 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 255 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 255 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 255 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 255 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 255. -/
theorem checked : Rows 255 256 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row255

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
