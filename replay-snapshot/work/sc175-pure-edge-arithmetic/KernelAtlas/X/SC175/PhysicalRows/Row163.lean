import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row163

private def orth (j : Nat) : Nat := (if j < 193 then (if j < 122 then (if j < 83 then (if j < 62 then (if j < 57 then (if j = 22 then 0x81801ee55646f7a48d39e850c5479b52d1c else 0) else (if j = 57 then 0x12749f18c5ffcfa50d39e8920f099045cd4 else 0)) else (if j < 72 then (if j = 62 then 0x29750e2905ffd464d8f7cb518dbe2c6149b else 0) else (if j = 72 then 0x5e001e2a144711adacc1f30e9674cddcd6f else 0))) else (if j < 104 then (if j < 94 then (if j = 83 then 0xd6b433ed7e46762437ff7ad8832bad3c724 else 0) else (if j = 94 then 0x70001e3db8520ecd8124e4d3450922e653c else 0)) else (if j < 105 then (if j = 104 then 0x7f401ea5873ed45ec0e0e285c6b5bad7156 else 0) else (if j = 105 then 0xa6001487512af6a8795c3d331623b93b1ae else 0)))) else (if j < 168 then (if j < 157 then (if j < 151 then (if j = 122 then 0x9b44af4d53497305612cbe53050fff4ad6b else 0) else (if j = 151 then 0x62c01e55c73b4d2f0922ef0e96510af00fc else 0)) else (if j < 158 then (if j = 157 then 0xeef353a97e6a386263d15215635bff4b760 else 0) else (if j = 158 then 0x8fc01f9d8c31b625650cd84c85dfee43565 else 0))) else (if j < 182 then (if j < 180 then (if j = 168 then 0xe973f32d565bf94373ff5cd3f3c7a73efbb else 0) else (if j = 180 then 0xbe38c511b025b30523ffa698d34b0c3cf07 else 0)) else (if j < 184 then (if j = 182 then 0xd776c301923ef824cbff7b50f4775838fac else 0) else (if j = 184 then 0x964012f77a44b8570173533874bba746d3c else 0))))) else (if j < 271 then (if j < 259 then (if j < 211 then (if j < 197 then (if j = 193 then 0x17af3e24f2ffcfc48d66f90fedd56460cc2 else 0) else (if j = 197 then 0x900013b79159f41511957235b40b5645d6e else 0)) else (if j < 224 then (if j = 211 then 0xb6412227a83cf8189137277ae45fff4ad74 else 0) else (if j = 224 then 0xdaba54597f44b663cfff7d16f3274b45775 else 0))) else (if j < 263 then (if j < 261 then (if j = 259 then 0x8c001ef56f427a1574cdf44b756f8b4956c else 0) else (if j = 261 then 0x30ba7db92affd4a6488eccd20d4656524bb else 0)) else (if j < 268 then (if j = 263 then 0x1cf07e7115ffce54b53ee00ecedd9a540f3 else 0) else (if j = 268 then 0x7f401d914c50d2fe3152ce0eb605b2dfd2b else 0)))) else (if j < 359 then (if j < 291 then (if j < 275 then (if j = 271 then 0x73001e35c93b96ee68b4e2c527dd67c9d9e else 0) else (if j = 275 then 0x6e401e857d3c77c5d500e75096a3823a946 else 0)) else (if j < 312 then (if j = 291 then 0x20733e60bdffd474fd27e2d4fcb9fd6406b else 0) else (if j = 312 then 0x3cf87d3160ffd576506bc00f5d1e8f588d3 else 0))) else (if j < 374 then (if j < 364 then (if j = 359 then 0x55833e3a0b49cb2e5cf6ffd35594ade5d22 else 0) else (if j = 364 then 0x9cc013a3be3bf897411355787467ad2d5a9 else 0)) else (if j < 381 then (if j = 374 then 0x6ec16e614d403c654d02ffd0458b6847d13 else 0) else (if j < 395 then (if j = 381 then 0x2af2ddd931ffd244f4f8dfcebd2209630ba else 0) else (if j = 395 then 0x78401f250049b9b5651ee51504f7cd41d0b else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 373 then (if j = 330 then 0x800019edc199cb486a8f951619c17485253 else 0) else (if j < 381 then (if j = 373 then 0x800017eebd8ed60a1d2678608a1d96869e0 else 0) else (if j = 381 then 0x80001856946b5b77761777dcf8899a7c6a5 else 0))) else (if j < 397 then (if j = 386 then 0x803ff301c1b73028d56cac55368198b0a02 else 0) else (if j < 407 then (if j = 397 then 0x803ff8167ba0920d7c7f814de6e2c670edc else 0) else (if j = 407 then 0x803ff4cf1183664b1c83baddcb35b63d5c1 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 163 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 163 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 163 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 163 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 163 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 163 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 163 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 163 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 163 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 163 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 163 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 163 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 163 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 163 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 163 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 163 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 163 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 163 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 163 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 163 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 163 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 163 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 163 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 163 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 163 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 163 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 163. -/
theorem checked : Rows 163 164 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row163

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
