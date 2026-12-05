import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row072

private def orth (j : Nat) : Nat := (if j < 162 then (if j < 99 then (if j < 59 then (if j < 31 then (if j < 25 then (if j = 0 then 0x77bff413718b12840b3657f944997a39389 else 0) else (if j = 25 then 0xbfc1affd284d515e80efdee225d8a0da8e3 else 0)) else (if j < 35 then (if j = 31 then 0xc8fff2bff352472fc1b2667e72295ff9cb0 else 0) else (if j = 35 then 0xc9be1528fcd1083e266a5d4a1df973ffcfa else 0))) else (if j < 78 then (if j < 75 then (if j = 59 then 0x817ef56b5436bff449671f3ba47f39705b0 else 0) else (if j = 75 then 0x7f7e56af6d377ee31558383ff417894c163 else 0)) else (if j < 84 then (if j = 78 then 0xcebe642be850c79fd55e467ff35574f78c1 else 0) else (if j = 84 then 0x7cbff5735d4654f4ffa1443223559884751 else 0)))) else (if j < 136 then (if j < 124 then (if j < 117 then (if j = 99 then 0xc639f4f3594c0faf2179527ff3dd6ec7535 else 0) else (if j = 117 then 0x7bfff59f743b7c23d1823bb864db9067928 else 0)) else (if j < 128 then (if j = 124 then 0x717dd49f71517ff29d7d437be33f9d65136 else 0) else (if j = 128 then 0x84fff5f3796813f2c37c3cf87545574afb4 else 0))) else (if j < 147 then (if j < 144 then (if j = 136 then 0xc97b94a7e2530bbe196856b683c94bffd02 else 0) else (if j = 144 then 0xdc78d54fc83f0f9f79123d3ff42123e7944 else 0)) else (if j < 149 then (if j = 147 then 0x787ff457768dcff2d38c46bfe42da42bb8c else 0) else (if j < 150 then (if j = 149 then 0xe7bf658493e04dcf41e03b4ebf8d26ffd21 else 0) else (if j = 150 then 0x8d401f10d755d78e68fbed16749112ec8fc else 0)))))) else (if j < 247 then (if j < 210 then (if j < 200 then (if j < 163 then (if j = 162 then 0xcefcb3cbbe4c4d7f4d755dbff27d1ee6136 else 0) else (if j = 163 then 0xa2001f30e9674cddcd6fe2a144711adacc1 else 0)) else (if j < 208 then (if j = 200 then 0x6dbff3bf66527f1381903b3513cba481528 else 0) else (if j = 208 then 0xda76c4dbd53f524e49424635d58d21ffd08 else 0))) else (if j < 230 then (if j < 229 then (if j = 210 then 0xec38742904ffc9ff5d7e625bfe5d33ef431 else 0) else (if j = 229 then 0x727ff3ef756a53455f5c60b3230d9a69b49 else 0)) else (if j < 245 then (if j = 230 then 0xf2f694fc5bfb0def5dc64392afd8f9ffcdb else 0) else (if j = 245 then 0x97801e712b59d5dd1531dd9935f118d4911 else 0)))) else (if j < 333 then (if j < 290 then (if j < 287 then (if j = 247 then 0x7cbd45837e3ebff30d662c3c93e76d72958 else 0) else (if j = 287 then 0xa0818ffcbd52122e0559ea18459d0ef2497 else 0)) else (if j < 302 then (if j = 290 then 0xd2368590b6d74d6da64a570c9de143ffd20 else 0) else (if j = 302 then 0x74fff35b818351c4636957fb82ddad4f748 else 0))) else (if j < 339 then (if j < 336 then (if j = 333 then 0x88001f10b150d59e7952ff19241136dccc5 else 0) else (if j = 336 then 0xa9c01fe0ff4955edf10ae2976690cef04cd else 0)) else (if j < 344 then (if j = 339 then 0x76fff4bf966acea3afbc3d793311925ffa3 else 0) else (if j < 348 then (if j = 344 then 0xda75e4a4deeb4d8dfdf46a937d5d1dffcac else 0) else (if j = 348 then 0x727ff6c3b032bed2954545bce403d94d90d else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 339 then (if j < 162 then (if j = 78 then 0x800018f200821a96c663911a485a6b6e1df else 0) else (if j < 327 then (if j = 162 then 0x80001705dd99a9463dd98498f9626e72dcf else 0) else (if j = 327 then 0x803ffc7a3575a830d22057daebce06a795c else 0))) else (if j < 379 then (if j < 365 then (if j = 339 then 0x80001a25e38f5cd6f9cc8edb891a557dd7b else 0) else (if j = 365 then 0x803ff74a440feb848fd2685d5c3dd49b539 else 0)) else (if j < 390 then (if j = 379 then 0x8037c77bff41dba9291892b354e6be59d23 else 0) else (if j = 390 then 0x8000198e9ba1dd56511292e6e62a88629ab else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 72 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 72 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 72 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 72 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 72 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 72 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 72 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 72 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 72 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 72 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 72 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 72 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 72 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 72 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 72 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 72 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 72 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 72 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 72 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 72 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 72 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 72 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 72 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 72 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 72 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 72 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 72. -/
theorem checked : Rows 72 73 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row072

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
