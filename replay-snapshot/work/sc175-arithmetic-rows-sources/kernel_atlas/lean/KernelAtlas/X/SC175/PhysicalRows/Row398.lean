import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row398

private def orth (j : Nat) : Nat := (if j < 264 then (if j < 142 then (if j < 107 then (if j = 91 then 0x455d6b059b8f971007f4af22b8355aea808 else 0) else (if j < 114 then (if j = 107 then 0x50192aa1f78d92b1879fb2e3e7bd55ecc01 else 0) else (if j = 114 then 0x4b9f8a4a4c9316417f15abe1782175ef001 else 0))) else (if j < 209 then (if j < 156 then (if j = 142 then 0x471d7b45d9969420df83b022284558ed401 else 0) else (if j = 156 then 0x223b2f3cc1497fe3816dffcdd517f64f4ac else 0)) else (if j < 223 then (if j = 209 then 0x2cb9ff90e35cfa839538f1cf94dbff4c8da else 0) else (if j = 223 then 0x541fbb922c8c1431a715b22397f94aed801 else 0)))) else (if j < 353 then (if j < 281 then (if j = 264 then 0x7040ee68f851cd3fe55bf58f24d18cffc78 else 0) else (if j < 335 then (if j = 281 then 0x4d5f2ab21f8d57212b43b221b7e562f0401 else 0) else (if j = 335 then 0x39baaf28ad583993dd98e552049fff594c0 else 0))) else (if j < 394 then (if j < 389 then (if j = 353 then 0x799188e5e23a98de39e093a0453df2ffc6d else 0) else (if j = 389 then 0x382f9b75528bdaa007f79b1d99c577e8034 else 0)) else (if j < 401 then (if j = 394 then 0x9b3d9eff4250011ac8fbe12f85f876e3801 else 0) else (if j = 401 then 0x62688b282e67bd45e61ecea782be41d7401 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 228 then (if j < 159 then (if j < 51 then (if j < 19 then (if j < 9 then (if j = 4 then 0x803df6457a6b6d8606efae5f49d9eebb801 else 0) else (if j < 17 then (if j = 9 then 0x80001a81a265e47795fb7e5a06e6a5ce4d0 else 0) else (if j = 17 then 0x8004c835f0966cb5f164a667d90205a9001 else 0))) else (if j < 33 then (if j < 32 then (if j = 19 then 0x80001b8da35661e821fb771a762ae3dd09e else 0) else (if j = 32 then 0x80001765a67a2cc849baaaa317d1b9c5463 else 0)) else (if j < 44 then (if j = 33 then 0x803b58fd3bcbc7caca2926e5caf6bbe4001 else 0) else (if j = 44 then 0x80001a423182e11665896922d88ea2c0c67 else 0)))) else (if j < 111 then (if j < 70 then (if j = 51 then 0x800638621e962ca60128a4e8b942199dc01 else 0) else (if j < 100 then (if j = 70 then 0x803ff5da8b5cb0d735b3c30ff85636d385d else 0) else (if j = 100 then 0x803f16a8dd7b6d972ee7a86039e9a5cf001 else 0))) else (if j < 135 then (if j < 112 then (if j = 111 then 0x803ff5d50f8f2ed7567face099719ccd416 else 0) else (if j = 112 then 0x800017e5947dab0815c8a3e227e9cebe08f else 0)) else (if j < 157 then (if j = 135 then 0x8000188e548ad5c96da88de4692dcbb449d else 0) else (if j = 157 then 0x803ffbb5fab91dd205d7516de4dea3c2cf8 else 0))))) else (if j < 201 then (if j < 170 then (if j < 164 then (if j = 159 then 0x800018e1399219fa7a0a8917292d9cc4d70 else 0) else (if j < 168 then (if j = 164 then 0x803cef72d05acba5fdb0ffcd4b5550ab05b else 0) else (if j = 168 then 0x803ffb95c6a99b033a30566b0566a8bfcf7 else 0))) else (if j < 186 then (if j < 172 then (if j = 170 then 0x803a85922eac3a43614160ea036743f0001 else 0) else (if j = 172 then 0x803ff676ec6531347db1ce8cb86617d786d else 0)) else (if j < 197 then (if j = 186 then 0x80001855f7926b5609759c2769261ba8016 else 0) else (if j = 197 then 0x803bda61b98d53286a2d85a058b71da6801 else 0)))) else (if j < 210 then (if j < 203 then (if j = 201 then 0x80001a1dc171a53705de7d9c27ae8bc7cb3 else 0) else (if j < 206 then (if j = 203 then 0x803ff5d1247c30f75694b8a0c90dacbe42a else 0) else (if j = 206 then 0x80077791df8eed76e173a9e5d8c9e7b8801 else 0))) else (if j < 222 then (if j < 215 then (if j = 210 then 0x8038d5697c51e2bdfa3b885f6725a4ffc7d else 0) else (if j = 215 then 0x800019e22b67db38ade099e02815d9b1cf3 else 0)) else (if j < 224 then (if j = 222 then 0x803cbb0d6a88129a69f17b20e8e76b98001 else 0) else (if j = 224 then 0x803ffbbdc6b116a4ede25d27e4f6dabb50a else 0)))))) else (if j < 333 then (if j < 292 then (if j < 260 then (if j < 230 then (if j = 228 then 0x8031db651556dad926c1a12d274dedba401 else 0) else (if j < 233 then (if j = 230 then 0x803845ed755ee21d761881df16b1b4ffca9 else 0) else (if j = 233 then 0x800017659f6fab78c9e0a261879994af527 else 0))) else (if j < 277 then (if j < 273 then (if j = 260 then 0x80332b5d1b529bd872eba72ba765e1bbc01 else 0) else (if j = 273 then 0x803f25e9f3d0794314f95f6bb23364f6001 else 0)) else (if j < 283 then (if j = 277 then 0x800648ba1f9ceb95712ca0e9297a2b98001 else 0) else (if j = 283 then 0x80001a75645ea5086a1b8857564686d1d0c else 0)))) else (if j < 303 then (if j < 295 then (if j = 292 then 0x803ff4c67d69f1b61e09d34f174241cf873 else 0) else (if j < 298 then (if j = 295 then 0x803ffd33498192b5bccbe3449ae13e92de9 else 0) else (if j = 298 then 0x800588da55a86c54090ea12c59fa3e7e801 else 0))) else (if j < 322 then (if j < 316 then (if j = 303 then 0x803d7ed2d05b4f45dda4ffcdcb812ba5484 else 0) else (if j = 316 then 0x803ff64625c6799199335e6c21eb1ee5498 else 0)) else (if j < 330 then (if j = 322 then 0x803ff4ea7a6fb1e709aecb4fb7e60eb3d02 else 0) else (if j = 330 then 0x803ffbb5d97a0f490a1d77df88bb2168d37 else 0))))) else (if j < 365 then (if j < 344 then (if j < 339 then (if j = 333 then 0x801c3d5977a7cf27e5a9ca9ba9013fe7001 else 0) else (if j < 342 then (if j = 339 then 0x803ff87bc98aced6456f55fda66a1d994b3 else 0) else (if j = 342 then 0x8000193256a4edc408eda26c3a4e3d71c1e else 0))) else (if j < 349 then (if j < 345 then (if j = 344 then 0x803e93edd54aa1eee62f85df063d77ffcf3 else 0) else (if j = 345 then 0x803c5ffda55fd1553e79fcdd654927c1cb7 else 0)) else (if j < 351 then (if j = 349 then 0x803ffa02ad3a2488917fa954890ef3abc2f else 0) else (if j = 351 then 0x8038ee5d2d4c97e6aae3d867465d6fc9001 else 0)))) else (if j < 379 then (if j < 370 then (if j = 365 then 0x800015a6159aeaa735a154e0699685a2934 else 0) else (if j < 375 then (if j = 370 then 0x80001abd605466189a1886d7258a6fa520e else 0) else (if j = 375 then 0x803dbe7caa4bda878efeca6e462d73bcc01 else 0))) else (if j < 391 then (if j < 382 then (if j = 379 then 0x803b3ab62e0a159da23d40a567524cffc88 else 0) else (if j = 382 then 0x803ff57d7ca3fd34b1974face42b9ea74af else 0)) else (if j < 400 then (if j = 391 then 0x8009061d5d32bff90612dd23847516d68c6 else 0) else (if j = 400 then 0x80303379517be82d99fab7dd95e518ffcb7 else 0)))))))

private theorem window0 : allNat 16 (fun d => checkPair 398 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 398 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 398 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 398 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 398 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 398 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 398 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 398 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 398 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 398 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 398 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 398 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 398 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 398 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 398 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 398 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 398 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 398 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 398 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 398 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 398 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 398 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 398 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 398 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 398 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 398 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 398. -/
theorem checked : Rows 398 399 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row398

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
