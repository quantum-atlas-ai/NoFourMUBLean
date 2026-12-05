import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row011
private def orth (j : Nat) : Nat := (if j < 153 then (if j < 106 then (if j < 61 then (if j < 37 then (if j < 34 then (if j = 15 then 0xa728f48f1ffd1c3d92ce44eaf3474551f0 else 0) else (if j = 34 then 0x83bff6bf603a1bd4034c3cf5c8fd1354b0d else 0)) else (if j < 51 then (if j = 37 then 0x8ffff6475d31d7763b4637fa26014459755 else 0) else (if j = 51 then 0xc0095722452c3d4db80142cce76f6ae3555 else 0))) else (if j < 81 then (if j < 74 then (if j = 61 then 0x763ff6cd9920b7c53768560eb5fbbb41f7d else 0) else (if j = 74 then 0x53c205193cf14e5f7cf45047dffd05e31b1 else 0)) else (if j < 87 then (if j = 81 then 0x6d8015493cf88f4f74bf394c9eed11f5dae else 0) else (if j < 89 then (if j = 87 then 0x11bb8f34deffd7a31518f88f3f9c9b5ed2f else 0) else (if j = 89 then 0x26b685412df7cf04579f470f5ffd2353f7d else 0))))) else (if j < 137 then (if j < 121 then (if j < 108 then (if j = 106 then 0x223634d12ffe8ac54ba557d10ffd193bb8a else 0) else (if j = 108 then 0x81bff6d17130bc63bb66241936df56407cf else 0)) else (if j < 133 then (if j = 121 then 0x89fff5478d3895f67f4335b656359f42791 else 0) else (if j = 133 then 0x5a0014ed26f04dbf2d3855c71e394ce71c3 else 0))) else (if j < 143 then (if j < 138 then (if j = 137 then 0x6a0094ddb7f2499ed4fb4f8a0ffd3de9d40 else 0) else (if j = 138 then 0x7b91f5110ffca74cd42e40f9e887f4da20 else 0)) else (if j < 146 then (if j = 143 then 0x73bff665951a7c14a7803d5176b39e397c5 else 0) else (if j < 148 then (if j = 146 then 0x78bfd8f18d20f5c3c767578fa393b743bff else 0) else (if j = 148 then 0x850015b984f0cdfdecf13a513f2545ec945 else 0)))))) else (if j < 320 then (if j < 241 then (if j < 198 then (if j < 173 then (if j = 153 then 0x37f7261511fd1044a7483a952cdd5b4cbff else 0) else (if j = 173 then 0x15759e10f1ffd6748106fc928e450b3c959 else 0)) else (if j < 219 then (if j = 198 then 0x33fbf5d4deffd3235fa436d43fc0df5c3a3 else 0) else (if j = 219 then 0x86ffe9396e2ff743533d3f1803bf84447ff else 0))) else (if j < 249 then (if j < 246 then (if j = 241 then 0x803ff77189313823b7683a942603834b3a5 else 0) else (if j = 246 then 0x7cfe17f95e17bb34ef594d5483f3b634bff else 0)) else (if j < 285 then (if j = 249 then 0x878014adb1ed114f089a48d30fd0e2fc8e4 else 0) else (if j < 300 then (if j = 285 then 0x7dbff46b3d389797bb6047f705094d4dbab else 0) else (if j = 300 then 0x807ff4fbb13c5704df7a39f4d919653534c else 0))))) else (if j < 347 then (if j < 343 then (if j < 334 then (if j = 320 then 0x7cfe7517692ad7e75b53377574bd714b7ff else 0) else (if j = 334 then 0x1a76043975ffcdf4b3735b4d0f3140443a6 else 0)) else (if j < 346 then (if j = 343 then 0x1b29f3d41ffce1488eefbcc5e88d7419cd else 0) else (if j = 346 then 0xeb2dee524f7d85408bdfb0cdffcfd4d915 else 0))) else (if j < 363 then (if j < 360 then (if j = 347 then 0x2675750557ffd0247b49490f7d6d6d4cbec else 0) else (if j = 360 then 0x34391560f3ffd2645f7944973db0fd44fff else 0)) else (if j < 378 then (if j = 363 then 0x4c41e45975edcc1f692368053ffd20dd978 else 0) else (if j < 399 then (if j = 378 then 0x2fba959d19ffd1a3c37735518e81335cbce else 0) else (if j = 399 then 0x87bff5c7a728d6a567822cf986cd3d473a8 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 399 then (if j < 376 then (if j = 360 then 0x80001845805dab18ce157d5cb8425e9916e else 0) else (if j = 376 then 0x800018b95d9b669b00df8b96c92a4197d7c else 0)) else (if j < 402 then (if j = 399 then 0x800019ddc778e2672dee8b98197e3894968 else 0) else (if j = 402 then 0x800014b2d3a7c02a1ed88da609397666a0c else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 11 orth unbiased (11 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 13 (fun d => checkPair 11 orth unbiased (11 + (384 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 11 pass both released edge tests. -/
theorem checked : Rows 11 12 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window256
  · exact window272
  · exact window288
  · exact window304
  · exact window320
  · exact window336
  · exact window352
  · exact window368
  · exact window384
end Row011

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
