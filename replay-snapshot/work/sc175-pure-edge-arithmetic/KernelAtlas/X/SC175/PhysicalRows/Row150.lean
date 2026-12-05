import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row150

private def orth (j : Nat) : Nat := (if j < 193 then (if j < 122 then (if j < 83 then (if j < 62 then (if j < 57 then (if j = 22 then 0x8ac01f9cfa54f7834582ec14c46bbe630a0 else 0) else (if j = 57 then 0x6fcff8a8dd4e240203f8149fccf3464d9 else 0)) else (if j < 72 then (if j = 62 then 0xb73affcd4f311133983e912ff75995b44b else 0) else (if j = 72 then 0x72c01ed16749112ec8fcf10d755d78e68fb else 0))) else (if j < 104 then (if j < 94 then (if j = 83 then 0xe835f2b5736e39742b8758d74397ff3df4e else 0) else (if j = 94 then 0x85401ec50856cf4e9952e4d1d421c7ed0cd else 0)) else (if j < 105 then (if j = 104 then 0x92401f510040538fd0ffe605c5d63bde4e3 else 0) else (if j = 105 then 0xa8401363ab2ef84661a75f368463e63a534 else 0)))) else (if j < 168 then (if j < 157 then (if j < 151 then (if j = 122 then 0xa3863fa90e57b2844d6ec157344fff5a50d else 0) else (if j = 151 then 0x78401ef5273f0edfc142ed4d5591acf4095 else 0)) else (if j < 158 then (if j = 157 then 0xf2b213c97b9df8a27ef33297147bff5bf39 else 0) else (if j = 158 then 0x98c1cffd3942f564255dd91164fbf954cfb else 0))) else (if j < 182 then (if j < 180 then (if j = 168 then 0xfff5c209218d3d13338c2e52f43ffe437fe else 0) else (if j = 180 then 0xd9fff32d873cfb54a3dd87d472ef9b33b76 else 0)) else (if j < 184 then (if j = 182 then 0xe878016d686bfbf5178a4e8e853ba939fff else 0) else (if j = 184 then 0x96c0122bcb45798505be75f9b383c9450d2 else 0))))) else (if j < 275 then (if j < 261 then (if j < 211 then (if j < 197 then (if j = 193 then 0xeaa6e58f1de4eb3fe16ffd23e3cf862ccc else 0) else (if j = 197 then 0x90c01307de5c7432f1f091b5e2c37b4551c else 0)) else (if j < 259 then (if j = 211 then 0xb2c2a1dfde3fb9464d8652fc5337ff48503 else 0) else (if j = 259 then 0x94001f9d154efac3f121f80f8473b8594ef else 0))) else (if j < 268 then (if j < 263 then (if j = 261 then 0x10f95ffcebe490b4ad4fec541ee99b48c97 else 0) else (if j = 263 then 0x9acaf450cecca9395e3f20f8ffd1150ced else 0)) else (if j < 271 then (if j = 268 then 0x93401df0a25912ff457fd1ce654243e58aa else 0) else (if j = 271 then 0x84801ee53e3c551f94e2e54586c1edd5521 else 0)))) else (if j < 364 then (if j < 312 then (if j < 291 then (if j = 275 then 0x77401f81114bf6c4b547ea54e593ab4dcc3 else 0) else (if j = 291 then 0x4f0effc89e95263bdbdff96ce0d6d61421 else 0)) else (if j < 359 then (if j = 312 then 0x153aaffd1efc4e9470eee88e4fa9f347080 else 0) else (if j = 359 then 0x6a810f356746ccff7d03ffced4b955ef0d4 else 0))) else (if j < 381 then (if j < 374 then (if j = 364 then 0x9e8012cbfb3afa458d6171f92327d12b560 else 0) else (if j = 374 then 0x7500df14f54d7cb4253dffd1d52791504c9 else 0)) else (if j < 395 then (if j = 381 then 0xb71af910df98c238d84ffcccf257c57c92 else 0) else (if j = 395 then 0x81c01ffca35739046558e657d44bea4fcaf else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 373 then (if j < 330 then (if j = 297 then 0x8000147e8ba26614a64374e8a881ea769c0 else 0) else (if j = 330 then 0x800019edb5964cb90e68915b18fd87981e5 else 0)) else (if j < 407 then (if j = 373 then 0x800018a2dc7a933a295694e66879829a53e else 0) else (if j = 407 then 0x803ff4ceb38ca4bb04dbae9b5bbdb75e573 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 150 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 150 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 150 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 150 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 150 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 150 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 150 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 150 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 150 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 150 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 150 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 150 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 150 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 150 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 150 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 150 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 150 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 150 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 150 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 150 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 150 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 150 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 150 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 150 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 150 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 150 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 150. -/
theorem checked : Rows 150 151 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row150

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
