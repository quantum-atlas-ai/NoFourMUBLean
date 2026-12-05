import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row397

private def orth (j : Nat) : Nat := (if j < 357 then (if j < 164 then (if j < 89 then (if j = 53 then 0x4320196232b0b5704d4a592c38e133ffc6f else 0) else (if j = 89 then 0x2e7ad5a8eae856633bd7484fdffd0f54783 else 0)) else (if j < 295 then (if j = 164 then 0x505c48a25fad35e12d1b4cef999123ffc4d else 0) else (if j < 303 then (if j = 295 then 0x3a2a8985d2a8b85005a579a8779142f28a3 else 0) else (if j = 303 then 0x415eb96df4ad7c20053960af78e92af7c44 else 0)))) else (if j < 373 then (if j < 368 then (if j = 357 then 0x3a25b97593a47ff0097e6bab68398ae686b else 0) else (if j = 368 then 0x63406cd001c8ed3509937cac0a22f361c4b else 0)) else (if j < 401 then (if j = 373 then 0x8fa974c70ba5974b48e839774a5543f3801 else 0) else (if j < 403 then (if j = 401 then 0x6354f53c018b6e2d42512c97b7e64bf89ad else 0) else (if j = 403 then 0x3ade6c3188a22810066345555e19249429c else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 216 then (if j < 114 then (if j < 61 then (if j < 38 then (if j < 31 then (if j < 25 then (if j = 17 then 0x800018b9c88317f6aad5702ee9d52bbd0be else 0) else (if j = 25 then 0x803ff6f14d66ae95f6f786a82b30ecc5c95 else 0)) else (if j < 32 then (if j = 31 then 0x803ff38606c7db094df66924680a64b30e5 else 0) else (if j = 32 then 0x80001731a8751c7892ce5dead9b1abd0c82 else 0))) else (if j < 47 then (if j < 45 then (if j = 38 then 0x80398b55f565d1d3ab980070645968fee81 else 0) else (if j = 45 then 0x803d0ffe23486353dd92ebdc46ed8ba5cb0 else 0)) else (if j < 51 then (if j = 47 then 0x800017be0da3daf70e026caa46a99bcd530 else 0) else (if j = 51 then 0x800017edc681daa776b16c6b99418eb9cd1 else 0)))) else (if j < 78 then (if j < 73 then (if j < 64 then (if j = 61 then 0x800016a6549a9e68b98767e7595592c1500 else 0) else (if j = 64 then 0x8000166dcdb3df7746004a6976b5cae353c else 0)) else (if j < 77 then (if j = 73 then 0x8037b5ea0a9317ca721749e67a91c3ffc0d else 0) else (if j = 77 then 0x803ffcc5b3b119d469a12430f57e3acd593 else 0))) else (if j < 99 then (if j < 98 then (if j = 78 then 0x803ff63616b718b939a865a8a80205ba4f2 else 0) else (if j = 98 then 0x803f1d09459adeeb883e92ec124d82ffce0 else 0)) else (if j < 112 then (if j = 99 then 0x803ff5f633c020d679a461e3f7f1f1ce116 else 0) else (if j = 112 then 0x800018bded7d9536cee872b0fa111ac4c77 else 0))))) else (if j < 163 then (if j < 144 then (if j < 136 then (if j < 129 then (if j = 114 then 0x803f26f351e94ff5ace4870cced645c7801 else 0) else (if j = 129 then 0x803ffb516d9518dcf8a095ea432dd0f808a else 0)) else (if j < 138 then (if j = 136 then 0x803ff6b1acbd5c29f17568a987d5e6add34 else 0) else (if j = 138 then 0x8000160a5c6023b94e1455a7469646b856b else 0))) else (if j < 154 then (if j < 146 then (if j = 144 then 0x803ff7f604c19ef785296725f8018ec356a else 0) else (if j = 146 then 0x8000157634a72097edcf5e63aa0de4bccf3 else 0)) else (if j < 162 then (if j = 154 then 0x800015154dad23e8a6533b9ec86a39e4940 else 0) else (if j = 162 then 0x803ff5220dc9e027c192771d07d62288a1b else 0)))) else (if j < 177 then (if j < 172 then (if j < 170 then (if j = 163 then 0x803ff814de6e2c670edc8167ba0920d7c7f else 0) else (if j = 170 then 0x803a9c2df96192e3ab5d006e950585fd65b else 0)) else (if j < 176 then (if j = 172 then 0x803d2ffe774a1e91f9fcdf979815beb3479 else 0) else (if j = 176 then 0x8000153967ace3f8be2a3a5ff7d651e912f else 0))) else (if j < 191 then (if j < 186 then (if j = 177 then 0x803ffa8dccc45ff2e5c83732b565c0cc5af else 0) else (if j = 186 then 0x80001a563c864cf4e70e82f6ba9c76ac0be else 0)) else (if j < 206 then (if j = 191 then 0x803ffbf589b95706758821aa767621cdddd else 0) else (if j < 208 then (if j = 206 then 0x800016e1557862898e8855a5e8ee28d389b else 0) else (if j = 208 then 0x803ff88950b89c5a09666a6c685172ac15c else 0))))))) else (if j < 316 then (if j < 279 then (if j < 245 then (if j < 233 then (if j < 223 then (if j = 216 then 0x803ffc917d9d59fbb45e97e8828dd0facbc else 0) else (if j = 223 then 0x803ff8e765cac7d595547e497d46e6c9015 else 0)) else (if j < 237 then (if j = 233 then 0x8000162d7671e2fa02895b22c8ea51c00dd else 0) else (if j = 237 then 0x803ff6ca6f58df9686e34f9ecbdddded84c else 0))) else (if j < 270 then (if j < 250 then (if j = 245 then 0x803ff7bd9d57f085ee939466da4cf9c3ca8 else 0) else (if j = 250 then 0x803ff799ff55da777f3d60dd3c5e09b58b5 else 0)) else (if j < 277 then (if j = 270 then 0x803ce86fd5889544dd634dbff6397bb44f0 else 0) else (if j = 277 then 0x80001a6e458bceb482e68df5ca107ea18e5 else 0)))) else (if j < 300 then (if j < 297 then (if j < 287 then (if j = 279 then 0x803ffb45e5b91ff1e9ec38b58511f1cbd62 else 0) else (if j = 287 then 0x803ff8d52f58a5d75f076f67baed38d148f else 0)) else (if j < 298 then (if j = 297 then 0x803ff5d159847c97c5676e9b45b3f68491e else 0) else (if j = 298 then 0x8000198a138d54253ac6866f6998e99115e else 0))) else (if j < 305 then (if j < 304 then (if j = 300 then 0x800019c13674e27aeda4775a775260d20ff else 0) else (if j = 304 then 0x803cb837ac73d4f7e52f537ff63142b8106 else 0)) else (if j < 315 then (if j = 305 then 0x800018f24b971a2639ec842bf63587acd6a else 0) else (if j = 315 then 0x80001749c09f1f87263167e38795e9b6582 else 0))))) else (if j < 371 then (if j < 324 then (if j < 319 then (if j < 317 then (if j = 316 then 0x803a6bfa456895c2073f006a9551b5eee93 else 0) else (if j = 317 then 0x803ffb5dbb9f18ec9c3ca22362a201cfd5a else 0)) else (if j < 323 then (if j = 319 then 0x800014d91ca8e6a94e4e31db38aa87e8135 else 0) else (if j = 323 then 0x8000154d77b1a1f87a334120a7ce1edcd6f else 0))) else (if j < 348 then (if j < 336 then (if j = 324 then 0x803be67dadffe2b4b15f4ea14fd178b8c62 else 0) else (if j = 336 then 0x803ff7c19f4eaba682de85263b3d09b64d7 else 0)) else (if j < 355 then (if j = 348 then 0x800018e1e8293318ddd35fe74b3956bd8f3 else 0) else (if j = 355 then 0x8000167dc5ade47835915d6938c243ad8d0 else 0)))) else (if j < 380 then (if j < 377 then (if j < 374 then (if j = 371 then 0x80183576c49c96e562a9376c298d66ffc98 else 0) else (if j = 374 then 0x803f067d7e4c1e6f55f84c2356f595ffd4a else 0)) else (if j < 379 then (if j = 377 then 0x800014621cb66ae7b5583ce819e67bbd8a1 else 0) else (if j = 379 then 0x800019499e7c594b71af9c527811a9a9e14 else 0))) else (if j < 395 then (if j < 388 then (if j = 380 then 0x800018de256a596732998a6605c99cbed6e else 0) else (if j = 388 then 0x803ff68ec0575f253b005cd53c5df5bf531 else 0)) else (if j < 400 then (if j = 395 then 0x803de5714657a1ceb23859e6974d55ffd09 else 0) else (if j < 405 then (if j = 400 then 0x800014a53dab63a92e694a1398e287a4e4d else 0) else (if j = 405 then 0x800018ee065c9be70ecc91e24479b198267 else 0))))))))

private theorem window0 : allNat 16 (fun d => checkPair 397 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 397 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 397 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 397 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 397 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 397 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 397 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 397 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 397 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 397 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 397 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 397 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 397 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 397 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 397 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 397 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 397 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 397 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 397 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 397 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 397 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 397 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 397 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 397 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 397 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 397 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 397. -/
theorem checked : Rows 397 398 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row397

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
