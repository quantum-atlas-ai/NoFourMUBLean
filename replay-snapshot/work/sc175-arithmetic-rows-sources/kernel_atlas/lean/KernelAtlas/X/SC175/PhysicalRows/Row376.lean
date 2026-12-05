import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row376

private def orth (j : Nat) : Nat := (if j < 181 then (if j < 120 then (if j < 96 then (if j < 60 then (if j = 30 then 0x8b4014f08ee390fe9df245515f3cfcfe511 else 0) else (if j = 60 then 0x794014c121ddcb1fbd9842d81eb963e74c6 else 0)) else (if j < 103 then (if j = 96 then 0x5d40b4aceff44c9f25834f1a9e750bffc74 else 0) else (if j = 103 then 0x30b2a56ef74e506ffd70547ea49970bfd31 else 0))) else (if j < 130 then (if j < 125 then (if j = 120 then 0x72d6f25053e117f953dffdaf4e8daeac93 else 0) else (if j = 125 then 0x6080147525f2cd7fcd29485e8f2121e7c6e else 0)) else (if j < 152 then (if j = 130 then 0x723ff5a79a433e31c59d36fd038fb9720f0 else 0) else (if j < 174 then (if j = 152 then 0x213444c3c94bcd6eed474cf954f533ffcca else 0) else (if j = 174 then 0xaf0bf95054591ff3114e89ab574bbffc9c else 0))))) else (if j < 254 then (if j < 194 then (if j < 183 then (if j = 181 then 0x1633446b924ccbcffd6654fe04195deccb6 else 0) else (if j = 183 then 0x6fbe969f724f3c70f5a84bfff37fa0594ee else 0)) else (if j < 217 then (if j = 194 then 0x2a36551b613d520ffd4641be75ad27dfd01 else 0) else (if j < 221 then (if j = 217 then 0x813ff77785367b023d863efc844bb25c10a else 0) else (if j = 221 then 0x2af6252b5e41cf9ffd5950bf945127db51d else 0)))) else (if j < 311 then (if j < 256 then (if j = 254 then 0x87c014ece9d4cb9e563b50d01e614cf98f3 else 0) else (if j = 256 then 0x21f254c760500d1ff560543ff3d94fdccf9 else 0)) else (if j < 341 then (if j = 311 then 0xbb2defce13b97efb904ffd4d4b0eef6cbe else 0) else (if j < 349 then (if j = 341 then 0x253a3473de400f6ffd113ebe94f4ebfdcfe else 0) else (if j = 349 then 0x28b3d5474e4fce7ffd3c44bfb4a562d5d12 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 313 then (if j < 135 then (if j < 85 then (if j < 23 then (if j = 11 then 0x800018b96c92a4197d7c8b95d9b669b00df else 0) else (if j < 33 then (if j = 23 then 0x800016fa2d8f6285d63c62dd998e738cd94 else 0) else (if j = 33 then 0x800018b15d959809465085562a15c6a65a4 else 0))) else (if j < 86 then (if j = 85 then 0x800018cd3d7be7c96dc99355c8f28eb2cc1 else 0) else (if j < 126 then (if j = 86 then 0x800015d9cb8d69961e6a64da898abf8d170 else 0) else (if j = 126 then 0x80001745fb8799fae1bf875589e205ad558 else 0)))) else (if j < 215 then (if j < 157 then (if j = 135 then 0x800018adbe8f1ef95996869759ee4ba9107 else 0) else (if j < 168 then (if j = 157 then 0x803ff8ed6daa6069495767657705e9b09a0 else 0) else (if j = 168 then 0x803ff6d565991c0a7e237365b6e621a6d64 else 0))) else (if j < 248 then (if j < 240 then (if j = 215 then 0x800019ad928c2418597b8ed799b277a20e2 else 0) else (if j = 240 then 0x800019b1ac9b15689202951629bddd9fd80 else 0)) else (if j < 278 then (if j = 248 then 0x80001769ea639f8ae1ff89d5c8fe3bbbd15 else 0) else (if j = 278 then 0x80001799a75d653a760d909508a268bc4ed else 0))))) else (if j < 374 then (if j < 353 then (if j < 328 then (if j = 313 then 0x80001955d888d5f9edd69414f991f3aa562 else 0) else (if j < 333 then (if j = 328 then 0x80001a695c9414993a229714a9b9c5a9183 else 0) else (if j = 333 then 0x803e38513cffd8c4f1e9479ecfba0f66d5e else 0))) else (if j < 354 then (if j = 353 then 0x803ffb3d97791998f1e0532368470298d08 else 0) else (if j < 369 then (if j = 354 then 0x803ff8dd0f8219da4a825aa708c2df9dc9f else 0) else (if j = 369 then 0x803ff336a06a10a9e76857e0a975d9ce927 else 0)))) else (if j < 389 then (if j < 377 then (if j = 374 then 0x803ff926d763a525cd8c991a173988c3d97 else 0) else (if j < 387 then (if j = 377 then 0x803ff89ebd6ae4a8910386e236d272c2493 else 0) else (if j = 387 then 0x803ff6dde94e330889d583e3d74a74d102b else 0))) else (if j < 395 then (if j < 391 then (if j = 389 then 0x803ffd174921d4e556481aba6961a2526ac else 0) else (if j = 391 then 0x800015aa8e76654a1d545525f926689394e else 0)) else (if j < 400 then (if j = 395 then 0x803ff6528f632c15ce1d9cda77757cd7931 else 0) else (if j = 400 then 0x800012cab79c281b6ccb42a9a9c29da34c2 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 376 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 376 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 376 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 376 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 376 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 376 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 376 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 376 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 376 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 376 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 376 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 376 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 376 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 376 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 376 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 376 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 376 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 376 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 376 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 376 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 376 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 376 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 376 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 376 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 376 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 376 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 376. -/
theorem checked : Rows 376 377 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row376

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
