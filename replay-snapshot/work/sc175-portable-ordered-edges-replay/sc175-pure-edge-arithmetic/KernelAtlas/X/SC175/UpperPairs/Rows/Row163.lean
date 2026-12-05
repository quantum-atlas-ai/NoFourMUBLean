import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row163
private def orth (j : Nat) : Nat := (if j < 263 then (if j < 197 then (if j < 182 then (if j < 180 then (if j = 168 then 0xe973f32d565bf94373ff5cd3f3c7a73efbb else 0) else (if j = 180 then 0xbe38c511b025b30523ffa698d34b0c3cf07 else 0)) else (if j < 184 then (if j = 182 then 0xd776c301923ef824cbff7b50f4775838fac else 0) else (if j < 193 then (if j = 184 then 0x964012f77a44b8570173533874bba746d3c else 0) else (if j = 193 then 0x17af3e24f2ffcfc48d66f90fedd56460cc2 else 0)))) else (if j < 224 then (if j < 211 then (if j = 197 then 0x900013b79159f41511957235b40b5645d6e else 0) else (if j = 211 then 0xb6412227a83cf8189137277ae45fff4ad74 else 0)) else (if j < 259 then (if j = 224 then 0xdaba54597f44b663cfff7d16f3274b45775 else 0) else (if j < 261 then (if j = 259 then 0x8c001ef56f427a1574cdf44b756f8b4956c else 0) else (if j = 261 then 0x30ba7db92affd4a6488eccd20d4656524bb else 0))))) else (if j < 312 then (if j < 271 then (if j < 268 then (if j = 263 then 0x1cf07e7115ffce54b53ee00ecedd9a540f3 else 0) else (if j = 268 then 0x7f401d914c50d2fe3152ce0eb605b2dfd2b else 0)) else (if j < 275 then (if j = 271 then 0x73001e35c93b96ee68b4e2c527dd67c9d9e else 0) else (if j < 291 then (if j = 275 then 0x6e401e857d3c77c5d500e75096a3823a946 else 0) else (if j = 291 then 0x20733e60bdffd474fd27e2d4fcb9fd6406b else 0)))) else (if j < 374 then (if j < 359 then (if j = 312 then 0x3cf87d3160ffd576506bc00f5d1e8f588d3 else 0) else (if j < 364 then (if j = 359 then 0x55833e3a0b49cb2e5cf6ffd35594ade5d22 else 0) else (if j = 364 then 0x9cc013a3be3bf897411355787467ad2d5a9 else 0))) else (if j < 381 then (if j = 374 then 0x6ec16e614d403c654d02ffd0458b6847d13 else 0) else (if j < 395 then (if j = 381 then 0x2af2ddd931ffd244f4f8dfcebd2209630ba else 0) else (if j = 395 then 0x78401f250049b9b5651ee51504f7cd41d0b else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 373 then (if j = 330 then 0x800019edc199cb486a8f951619c17485253 else 0) else (if j < 381 then (if j = 373 then 0x800017eebd8ed60a1d2678608a1d96869e0 else 0) else (if j = 381 then 0x80001856946b5b77761777dcf8899a7c6a5 else 0))) else (if j < 397 then (if j = 386 then 0x803ff301c1b73028d56cac55368198b0a02 else 0) else (if j < 407 then (if j = 397 then 0x803ff8167ba0920d7c7f814de6e2c670edc else 0) else (if j = 407 then 0x803ff4cf1183664b1c83baddcb35b63d5c1 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 163 orth unbiased (163 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 163 orth unbiased (163 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 163 orth unbiased (163 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 163 orth unbiased (163 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 163 orth unbiased (163 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 163 orth unbiased (163 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 163 orth unbiased (163 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 163 orth unbiased (163 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 163 orth unbiased (163 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 163 orth unbiased (163 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 163 orth unbiased (163 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 163 orth unbiased (163 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 163 orth unbiased (163 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 163 orth unbiased (163 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 163 orth unbiased (163 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 5 (fun d => checkPair 163 orth unbiased (163 + (240 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 163 pass both released edge tests. -/
theorem checked : Rows 163 164 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 5)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
  · exact window160
  · exact window176
  · exact window192
  · exact window208
  · exact window224
  · exact window240
end Row163

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
