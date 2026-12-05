import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row374

private def orth (j : Nat) : Nat := (if j < 190 then (if j < 109 then (if j < 43 then (if j < 25 then (if j = 16 then 0x18715ffd1546d45eccd9ef05e499e6ead2f else 0) else (if j = 25 then 0xa286fffd24593125351acbd4c47fef4bd48 else 0)) else (if j < 84 then (if j = 43 then 0xd6d1ffd884a52ce14a0f38a846172e6d65 else 0) else (if j = 84 then 0x74c01fb0e8eb9083f978ff101eb97a4fc9c else 0))) else (if j < 150 then (if j < 128 then (if j = 109 then 0x17af3ffd513e15ce94b7e70505cda6e2d71 else 0) else (if j = 128 then 0x8b808ffccdefd623f117f1542d91e85a444 else 0)) else (if j < 163 then (if j = 150 then 0x8b00dffd1d52791504c9f14f54d7cb4253d else 0) else (if j = 163 then 0x91416ffd0458b6847d13e614d403c654d02 else 0)))) else (if j < 289 then (if j < 245 then (if j < 229 then (if j = 190 then 0x9ee8fe5633cd10f54cbffc6a5757aef504 else 0) else (if j = 229 then 0x82c01ffd16db5083e57de5906fd55446103 else 0)) else (if j < 287 then (if j = 245 then 0x8d844ffd4c53f224612cd390b4c3e353547 else 0) else (if j = 287 then 0x9d417ffd3b46b754b90af00ff563c448105 else 0))) else (if j < 302 then (if j < 299 then (if j = 289 then 0x18b13ffd294dd05e390ee7ce3361b4f7914 else 0) else (if j = 299 then 0x8ac0ffd8e3ecdbed4e8f38e846937ff8fb else 0)) else (if j < 333 then (if j = 302 then 0x97401ff53fe813a448d8dd4dbf71e6490ca else 0) else (if j < 336 then (if j = 333 then 0x81c01f41014bfe146904fdd11477b0504eb else 0) else (if j = 336 then 0x9dc53ffd584971b51d22d050657fe448955 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 235 then (if j < 136 then (if j < 58 then (if j < 14 then (if j = 0 then 0x800015525c655ff94a6a961cc659bd92e3f else 0) else (if j < 31 then (if j = 14 then 0x80001a3628825a885585bb9e0829469b176 else 0) else (if j = 31 then 0x800017b98f99d6996a5aab1328dd7394e25 else 0))) else (if j < 99 then (if j < 78 then (if j = 58 then 0x80001a0230635cc7f9f8b99f67915b9d96f else 0) else (if j = 78 then 0x800019e9cd885497fe50bd52b9495a87a16 else 0)) else (if j < 128 then (if j = 99 then 0x80001b01fb795cb58a33bf94d985577b211 else 0) else (if j = 128 then 0x800016e2594fa1585e86949bd6d1b38da54 else 0)))) else (if j < 169 then (if j < 144 then (if j = 136 then 0x800019a5609418194e13ba13b92545949fd else 0) else (if j < 147 then (if j = 144 then 0x80001b35e2751ea6f1d6c3d5c95d51819e7 else 0) else (if j = 147 then 0x800015aaa95856d996ba9c1a96897095281 else 0))) else (if j < 208 then (if j < 204 then (if j = 169 then 0x80001916118b9c097561acde68b16397d79 else 0) else (if j = 204 then 0x80001a666665d70849e7c060277146a055a else 0)) else (if j < 231 then (if j = 208 then 0x80001a815a80dbd939f9c315590531925e5 else 0) else (if j = 231 then 0x8000185e52959619a1789c6118d98094d74 else 0))))) else (if j < 378 then (if j < 366 then (if j < 317 then (if j = 235 then 0x80001b81db62a106e1f2c31d17554a9f189 else 0) else (if j < 344 then (if j = 317 then 0x803ffa3214c5950838eca312257e6770aca else 0) else (if j = 344 then 0x803ff9010c7f28a4c2fed9c9296e205024b else 0))) else (if j < 375 then (if j < 372 then (if j = 366 then 0x80001b0a346119a7b200b321374d5f9e576 else 0) else (if j = 372 then 0x803ff979d187de15966b9a54f689f36fef4 else 0)) else (if j < 376 then (if j = 375 then 0x80001911a182eda6699da0a2a8bdf075d5d else 0) else (if j = 376 then 0x803ff991a173988c3d97926d763a525cd8c else 0)))) else (if j < 394 then (if j < 384 then (if j = 378 then 0x803ff6199c7a28e69ac2c3d35ba57a7cd66 else 0) else (if j < 390 then (if j = 384 then 0x80001b4dca7b1e67e199c25c27f1419c188 else 0) else (if j = 390 then 0x803ffa5541c4248351ffc6c969863959e4d else 0))) else (if j < 399 then (if j < 397 then (if j = 394 then 0x803ff3e301b7156ab129a1d1ac1cbec1197 else 0) else (if j = 397 then 0x803f04c2356f595ffd4a67d7e4c1e6f55f8 else 0)) else (if j < 407 then (if j = 399 then 0x803ffbf20c4198c86e4aa468d702306b545 else 0) else (if j = 407 then 0x803e958ffd74194924f28c3ff7894261129 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 374 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 374 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 374 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 374 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 374 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 374 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 374 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 374 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 374 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 374 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 374 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 374 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 374 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 374 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 374 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 374 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 374 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 374 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 374 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 374 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 374 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 374 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 374 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 374 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 374 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 374 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 374. -/
theorem checked : Rows 374 375 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row374

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
