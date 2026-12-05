import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row216

private def orth (j : Nat) : Nat := (if j < 183 then (if j < 119 then (if j < 33 then (if j < 24 then (if j < 23 then (if j = 18 then 0x797ff493e42899557b623b3796c554363be else 0) else (if j = 23 then 0x6300affd01e3598450c7efce0fd0af5f542 else 0)) else (if j < 29 then (if j = 24 then 0x7cbff437902e1a06c35a4ab8d58d2447fa3 else 0) else (if j = 29 then 0x19fa1389eeeb110e80d45b120ffce5fdc9a else 0))) else (if j < 79 then (if j < 42 then (if j = 33 then 0x7bfff6d95c36fa04675a3d1ae4db383dff9 else 0) else (if j = 42 then 0x332b3f4eaf1153ffd0358cbfe5c9af1de6 else 0)) else (if j < 86 then (if j = 79 then 0x21b92418f5ffd5d4f76c4d13fe0ce34ebee else 0) else (if j = 86 then 0x5d001fac99ec5aa46d06e9d3df6c685c169 else 0)))) else (if j < 132 then (if j < 130 then (if j < 120 then (if j = 119 then 0xc4875d6f9830a976d001df74d820fd3515c else 0) else (if j = 120 then 0x82c01ef8dde55d34c0cdf7d22eed014cd10 else 0)) else (if j < 131 then (if j = 130 then 0x813ff711603bb6c433764bd464eb924d78b else 0) else (if j = 131 then 0x1a77750c9affd6c47f993852aef8ee5f3ce else 0))) else (if j < 139 then (if j < 134 then (if j = 132 then 0x177ff35d7ef9cd8f152757cbee751dfb53c else 0) else (if j = 134 then 0x13b9238969f14edf991d6a87fffcdfde181 else 0)) else (if j < 159 then (if j = 139 then 0x2cbb33891effd00583a14b4d1ec9464a3e3 else 0) else (if j < 174 then (if j = 159 then 0x7ffe239fa13619c7373747f2a551a0313ff else 0) else (if j = 174 then 0x6cc01ec4fedfd5b5d501e1135ebcd14dd90 else 0)))))) else (if j < 272 then (if j < 218 then (if j < 205 then (if j < 189 then (if j = 183 then 0x88bff521912d770673665e5175d39d3b372 else 0) else (if j = 189 then 0x2c39834118ffd0f5b79d58d0febd0e397ec else 0)) else (if j < 217 then (if j = 205 then 0x83be526f6f3719c8bf4f553543fd673cfff else 0) else (if j = 217 then 0x8afff4cd5d3ebab5477b4194b803953e323 else 0))) else (if j < 264 then (if j < 253 then (if j = 218 then 0x7bfd53b3762519988b504bf933191758bff else 0) else (if j = 253 then 0x26b73450e8f014e543a657126ffce14d76a else 0)) else (if j < 269 then (if j = 264 then 0x14f3045578e6d89e84ae4ed61e84baffd0a else 0) else (if j = 269 then 0x7a74d4b7f7d6af34fd3e4f9d90cdfe5e4 else 0)))) else (if j < 311 then (if j < 284 then (if j < 280 then (if j = 272 then 0x75bff4bbcd0e1906db873e7e2430d759bdc else 0) else (if j = 280 then 0x574f3797ffdceefdcc84e0adffccafc163 else 0)) else (if j < 296 then (if j = 284 then 0x8003aea50ed89db584aae510affd254f102 else 0) else (if j = 296 then 0x8cfff6712c283bf543894a15f42bc534fd7 else 0))) else (if j < 328 then (if j < 314 then (if j = 311 then 0x6a801fcd0eea53d52ccef390de20c1479be else 0) else (if j = 314 then 0x827f63c3d82055e78f763d7a24955e3a3ff else 0)) else (if j < 369 then (if j = 328 then 0x7efff611234d7b63f3722c1bb7af3148757 else 0) else (if j < 380 then (if j = 369 then 0x37b564a123f35405a3404c549c11554bfff else 0) else (if j = 380 then 0x4802affd00e2d214fd16dbd04ecc5e5fdfc else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j < 296 then (if j = 280 then 0x8000180e24892116f5e796e68775e66cdc7 else 0) else (if j < 397 then (if j = 296 then 0x80001611b09da338121f97a219798a8bd6a else 0) else (if j = 397 then 0x803ff97e8828dd0facbcc917d9d59fbb45e else 0))) else (if j < 404 then (if j = 403 then 0x803ffc63758dd4147cdc80b227491774222 else 0) else (if j < 406 then (if j = 404 then 0x800017ba2b790f9bce179e22c741a98bdb4 else 0) else (if j = 406 then 0x803a27deca93001a6e5772590a9de99e19f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 216 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 216 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 216 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 216 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 216 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 216 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 216 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 216 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 216 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 216 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 216 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 216 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 216 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 216 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 216 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 216 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 216 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 216 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 216 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 216 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 216 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 216 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 216 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 216 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 216 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 216 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 216. -/
theorem checked : Rows 216 217 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row216

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
