import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row385

private def orth (j : Nat) : Nat := (if j < 214 then (if j < 161 then (if j < 119 then (if j = 65 then 0x899699ab039d948449c36cb509a4016bae6 else 0) else (if j = 119 then 0x9e69fb4200338fb947165bb0a7bc018eb5e else 0)) else (if j < 209 then (if j = 161 then 0x6515cc2673680c4cf8e28638263001a4e47 else 0) else (if j = 209 then 0x76920b9a476b125d1cbc77b8a660019ba91 else 0))) else (if j < 375 then (if j < 355 then (if j = 214 then 0x9158fa22d799561491b77074f9540168ef8 else 0) else (if j = 355 then 0x8a513bb6475f4e3e3cdd8677565c0189ab5 else 0)) else (if j < 377 then (if j = 375 then 0x762005f936752859e67b523658d40187301 else 0) else (if j < 379 then (if j = 377 then 0x6c953c2e796c8c3d30bb8df725f8019f65b else 0) else (if j = 379 then 0x90601c2e65005679fea8862ab7245e7c726 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 189 then (if j < 121 then (if j < 56 then (if j < 21 then (if j < 6 then (if j < 5 then (if j = 2 then 0x80001809de8264d865b11e76c9d88c9caa7 else 0) else (if j = 5 then 0x803ef5d184cc1375175c00656f082172bfc else 0)) else (if j < 18 then (if j = 6 then 0x800018924e9965d521835bf05a24fc6766a else 0) else (if j = 18 then 0x80372b557c4fa89b85073266781001e034b else 0))) else (if j < 45 then (if j < 27 then (if j = 21 then 0x803fa570f6d11b75bb4523a7be1c0160feb else 0) else (if j = 27 then 0x803a63c2e685a33c54cb56f9a51801c66ab else 0)) else (if j < 53 then (if j = 45 then 0x8003795e0c5f9869364d39f7382401a76ff else 0) else (if j = 53 then 0x80384821f3bc90c482e800602cf8eb8abaa else 0)))) else (if j < 77 then (if j < 71 then (if j < 67 then (if j = 56 then 0x803ff486f4769cfdb4d434ffe5880ec9a99 else 0) else (if j = 67 then 0x800016ee0e92239979580cf98aa477a4e83 else 0)) else (if j < 76 then (if j = 71 then 0x8002d8fe186615099e5b383997cc01a5efc else 0) else (if j = 76 then 0x803e54ad1ccf1876e33e2c27cd7c075bbff else 0))) else (if j < 93 then (if j < 83 then (if j = 77 then 0x80001801ac6762891a47556847dd128fae0 else 0) else (if j = 83 then 0x800017917f8965b891f80e6bbb206297386 else 0)) else (if j < 97 then (if j = 93 then 0x803907d6d34490ec85f8007d096cf2be9e8 else 0) else (if j = 97 then 0x800016d5ed5b251a0a1f5f69a7c0d88c6f0 else 0))))) else (if j < 164 then (if j < 155 then (if j < 139 then (if j < 126 then (if j = 121 then 0x803cc5dd19b14cceda29006769553af1634 else 0) else (if j = 126 then 0x803b83f2ef48b56a550800691b0a8563e98 else 0)) else (if j < 145 then (if j = 139 then 0x803a25aa1aeb8e3b192420673ffd076f649 else 0) else (if j = 145 then 0x800017ae5c9fa8c47d905ff2da24f55aa6d else 0))) else (if j < 159 then (if j < 157 then (if j = 155 then 0x800017cdbc56654976475ae827b4f78cafd else 0) else (if j = 157 then 0x8000188db681e7c771c923abba685f8f382 else 0)) else (if j < 160 then (if j = 159 then 0x8037ea652a6a28ec34fb3165085c01dbb64 else 0) else (if j = 160 then 0x80001801cd9321c7b5df277399cc949daac else 0)))) else (if j < 172 then (if j < 168 then (if j < 165 then (if j = 164 then 0x8037e8e221b28e7482d6005f2cd91990f7b else 0) else (if j = 165 then 0x803dd47508c65e06874035e88e28015b7a9 else 0)) else (if j < 170 then (if j = 168 then 0x800017758988a4f8261f0eeb9b58639178e else 0) else (if j = 170 then 0x803cd7770440d13c8de6007d8938c2cbde8 else 0))) else (if j < 182 then (if j < 180 then (if j = 172 then 0x8003293e45595718f6593477d7c001a971b else 0) else (if j = 180 then 0x800016e9a38521e9561c0babcbf86996755 else 0)) else (if j < 183 then (if j = 182 then 0x800016e1a68262f8ce370cabcbc4719176b else 0) else (if j = 183 then 0x803c631abd37f70a9d8800690ba24666aa7 else 0)))))) else (if j < 303 then (if j < 253 then (if j < 237 then (if j < 195 then (if j < 191 then (if j = 189 then 0x803c63e22bde106b79801fa8effcf46925c else 0) else (if j = 191 then 0x80001839c55b2409921c5ce727f8e4922f1 else 0)) else (if j < 224 then (if j = 195 then 0x803ec676f85117fd8148137ff79c60c9648 else 0) else (if j = 224 then 0x800017a5b982e1b8ca0618ebbb88738eb53 else 0))) else (if j < 250 then (if j < 243 then (if j = 237 then 0x8000179ddf88265945641039aa80809b29a else 0) else (if j = 243 then 0x803b8454a9c42337ff00526add14014c792 else 0)) else (if j < 251 then (if j = 250 then 0x800017d5d9886508ad96417009292d96e29 else 0) else (if j = 251 then 0x80001952528fd7257a4b586a5b687a65711 else 0)))) else (if j < 274 then (if j < 270 then (if j < 266 then (if j = 253 then 0x803f157a39ebce3abd2713a8effcd175a7d else 0) else (if j = 266 then 0x800016e61290e348c18f14369a409da3a8c else 0)) else (if j < 273 then (if j = 270 then 0x8000174a2aa1a5f559ca76eb49693865e48 else 0) else (if j = 273 then 0x803df4b715679ffd00e13c7c162001d1281 else 0))) else (if j < 285 then (if j < 279 then (if j = 274 then 0x803ce7e2de3e537ccdc7007dd914c7c5602 else 0) else (if j = 279 then 0x80001785c0696258c26350a9b80526876e0 else 0)) else (if j < 288 then (if j = 285 then 0x803ff2d943c011ee266001ed0960edef228 else 0) else (if j = 288 then 0x80051911f264d659ba633ef7f81c01a26f5 else 0))))) else (if j < 358 then (if j < 322 then (if j < 308 then (if j < 304 then (if j = 303 then 0x803f27b991cc5313ef250060be00c07d7bf else 0) else (if j = 304 then 0x800018166490e3d5e99c68ec895d7d62e36 else 0)) else (if j < 317 then (if j = 308 then 0x803ffbad04686a3df4503e9c77142efb75f else 0) else (if j = 317 then 0x803e42e6f15cd359435e751df79cd7643ff else 0))) else (if j < 349 then (if j < 339 then (if j = 322 then 0x800018ce205ed6f9626c4db4274865a66b8 else 0) else (if j = 339 then 0x800019ba89a88e03f28a78696b248a4c306 else 0)) else (if j < 356 then (if j = 349 then 0x803ff2ff519b9715e69987fb65809478655 else 0) else (if j = 356 then 0x803809e106d4a527a0f63af1fd800186e7b else 0)))) else (if j < 392 then (if j < 372 then (if j < 361 then (if j = 358 then 0x80001759d85b2499c22d84a0a7157c8a67a else 0) else (if j = 361 then 0x803ff89da038e923b3da1ca67789208cff1 else 0)) else (if j < 388 then (if j = 372 then 0x803ff2a2713aded9eb9594a036f5524b370 else 0) else (if j = 388 then 0x8000176dfb892488c98c416eb8f96695218 else 0))) else (if j < 403 then (if j < 393 then (if j = 392 then 0x803ff924517021a993275d7208d57f41ab1 else 0) else (if j = 393 then 0x800019b8bc96a3f7fe3e67d8c9914e9daac else 0)) else (if j < 406 then (if j = 403 then 0x8000196ef89d9676015063a2a9355daf5e1 else 0) else (if j = 406 then 0x8000196a5254ce3a1a97906bd4f11ea0626 else 0)))))))

private theorem window0 : allNat 16 (fun d => checkPair 385 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 385 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 385 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 385 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 385 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 385 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 385 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 385 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 385 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 385 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 385 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 385 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 385 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 385 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 385 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 385 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 385 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 385 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 385 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 385 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 385 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 385 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 385 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 385 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 385 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 385 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 385. -/
theorem checked : Rows 385 386 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row385

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
