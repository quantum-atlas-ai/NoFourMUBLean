import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row389

private def orth (j : Nat) : Nat := (if j < 398 then (if j = 255 then 0x7efff57da24f6b4edd58c15a522de2a4259 else 0) else (if j = 398 then 0xc82f99b1d99c577e8034b75528bdaa007f7 else 0))
private def unbiased (j : Nat) : Nat := (if j < 301 then (if j < 171 then (if j < 82 then (if j < 68 then (if j < 55 then (if j = 35 then 0x800017f9ed81e0c8b5d6ae9346297973743 else 0) else (if j = 55 then 0x803ff35f6a7b9ecd2c9aa5ac509c68d9ab0 else 0)) else (if j < 69 then (if j = 68 then 0x803e53b0ecdc1df786f896574a78ba373ff else 0) else (if j = 69 then 0x803dfba178497756cd53ffcd83d2875ae42 else 0))) else (if j < 123 then (if j < 90 then (if j = 82 then 0x803ff20c98d32248d740a45a2b586026ffc else 0) else (if j = 90 then 0x803d7c3d0f44b486f9cbffd013baac50a24 else 0)) else (if j < 127 then (if j = 123 then 0x803ffd55d76b345458cdf648a23efc6be63 else 0) else (if j = 127 then 0x803ff5873651194db922992ab18cb3d069a else 0)))) else (if j < 228 then (if j < 185 then (if j < 175 then (if j = 171 then 0x803ffc05f97db7d278f5fe05e1f2ec7a659 else 0) else (if j = 175 then 0x803ff3e151d09686836e90d08b34e143bfa else 0)) else (if j < 213 then (if j = 185 then 0x803e6b99cd6b7943e912ffc832aec871247 else 0) else (if j = 213 then 0x803ff137598e600d18dcab2ec08c68d2295 else 0))) else (if j < 286 then (if j < 234 then (if j = 228 then 0x803ff3072075da2e610ea36e60dca8c6695 else 0) else (if j = 234 then 0x803d055161e3d6c616cc84d1f9f1234bfff else 0)) else (if j < 294 then (if j = 286 then 0x803ffdbd0f4d3365f19cf9cef31edf54e32 else 0) else (if j < 296 then (if j = 294 then 0x803ff51f8955585c653c9b2831cca8daa8d else 0) else (if j = 296 then 0x803ff3d531b8f64233077a53624347b323e else 0)))))) else (if j < 364 then (if j < 341 then (if j < 324 then (if j < 317 then (if j = 301 then 0x803c4b54e44bb5e719f6ffd1c4068753a0f else 0) else (if j = 317 then 0x803ff52297f78c8bc48a798dee5e33705b1 else 0)) else (if j < 337 then (if j = 324 then 0x803ff885fad151d1f307564b7b9db66eb99 else 0) else (if j = 337 then 0x800015d61d9eea255df9d69a3571be57a8b else 0))) else (if j < 358 then (if j < 344 then (if j = 341 then 0x803f25c116a3d1cffdd0828d152dc4f723a else 0) else (if j = 344 then 0x800015f98a8da4898a17815347e1e8816e2 else 0)) else (if j < 362 then (if j = 358 then 0x800017565d7f5ec7e1edad5816160d7366a else 0) else (if j = 362 then 0x803ff3eeeb21bd09b5586d17e85b904eded else 0)))) else (if j < 390 then (if j < 371 then (if j < 367 then (if j = 364 then 0x8000168e1a906458f1818f1fa601aa95e49 else 0) else (if j = 367 then 0x803ffca56c6276652134ef0ee3aef0621f3 else 0)) else (if j < 376 then (if j = 371 then 0x800019f6944d12b82289a8e4129503a7ed5 else 0) else (if j = 376 then 0x803ff1aba6961a2526acd174921d4e55648 else 0))) else (if j < 394 then (if j < 392 then (if j = 390 then 0x800017cd9f9a247861a787158801c97a6da else 0) else (if j = 392 then 0x80001a490d2da69966ea816bc635a667a6e else 0)) else (if j < 396 then (if j = 394 then 0x8000185e618c214685a39d9ea7e64d669c0 else 0) else (if j < 407 then (if j = 396 then 0x803e24d2a86453184353ae53052583533ff else 0) else (if j = 407 then 0x803ff2a27c5d5b7a6717b2d8863963377de else 0)))))))

private theorem window0 : allNat 16 (fun d => checkPair 389 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 389 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 389 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 389 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 389 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 389 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 389 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 389 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 389 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 389 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 389 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 389 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 389 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 389 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 389 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 389 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 389 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 389 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 389 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 389 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 389 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 389 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 389 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 389 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 389 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 389 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 389. -/
theorem checked : Rows 389 390 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row389

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
