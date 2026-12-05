import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row086

private def orth (j : Nat) : Nat := (if j < 216 then (if j < 89 then (if j < 37 then (if j < 15 then (if j < 10 then (if j = 8 then 0x84c013c157447e73d7cc7a9032b7bb4339e else 0) else (if j = 10 then 0xf3fbcf5d814b4b6ffcc7f306b595baf38db else 0)) else (if j < 34 then (if j = 15 then 0x91c01e45384a7ec48cffee8fb3efc34d15a else 0) else (if j = 34 then 0xec304d8a3359cd5d64d7ffd155e506d9509 else 0))) else (if j < 50 then (if j < 48 then (if j = 37 then 0xf4756ef9e45b4bce2caaffcce4bd5de4916 else 0) else (if j = 48 then 0x8bc01d795ef14f35ed12ce8c1dd62b5ccf3 else 0)) else (if j < 73 then (if j = 50 then 0x1677844bc1423ff46d0b72fd33df9725d3c else 0) else (if j < 87 then (if j = 73 then 0xc30e4a7c42cbff610df62b924cbdb1657f else 0) else (if j = 87 then 0x7d801eb9443f3dd3655ceb51e48fd050d00 else 0))))) else (if j < 129 then (if j < 106 then (if j < 98 then (if j = 89 then 0x898015452f4bbe52d3b97996616b875c761 else 0) else (if j = 98 then 0xb8c0ae5116e5887505f8ffcb8f81124a12f else 0)) else (if j < 121 then (if j = 106 then 0x900015611533fe23cfef939790e3724876d else 0) else (if j = 121 then 0xf0f62f29a55d446f1510ffd053797ef9cb9 else 0))) else (if j < 153 then (if j < 138 then (if j = 129 then 0x8c401e292dd90d96397edd90ae11cc42128 else 0) else (if j = 138 then 0x7b801e51603cbc64fd15e30fe557c53fd5d else 0)) else (if j < 173 then (if j = 153 then 0x670013392a627d840fa44a10f45fc73eff0 else 0) else (if j < 198 then (if j = 173 then 0x8782dd5d244b7f94e526ffd2c5634e47d10 else 0) else (if j = 198 then 0x66c0449d13687e0247b45897f18fff54b6b else 0)))))) else (if j < 320 then (if j < 262 then (if j < 244 then (if j < 232 then (if j = 216 then 0xa3001e9d3df6c685c169fac99ec5aa46d06 else 0) else (if j = 232 then 0xa7172afce44ffd5a90e4fbff333ef3b51b else 0)) else (if j < 257 then (if j = 244 then 0xb31f4536f293ff64d4652386547f930527 else 0) else (if j = 257 then 0xa6001df912efce04e598eb0d1df5a5660c9 else 0))) else (if j < 293 then (if j < 285 then (if j = 262 then 0x13b7b503b32f7ff4892f71f4a52be013179 else 0) else (if j = 285 then 0xef7d4ee9a658480eb112f39153d967ffcc2 else 0)) else (if j < 300 then (if j = 293 then 0x1c3904a76f3f7ff4495a7439d51f87348f3 else 0) else (if j < 317 then (if j = 300 then 0xee710e45db4d849f5542ffd2b50517fa895 else 0) else (if j = 317 then 0x98401e417de808b5c957dfca4f999b3c969 else 0))))) else (if j < 347 then (if j < 343 then (if j < 334 then (if j = 320 then 0xe5bffedd166845dfe93bff4df409e6f2073 else 0) else (if j = 334 then 0x9780153585287d23e7c09911a1df7f51b45 else 0)) else (if j < 346 then (if j = 343 then 0x96419d856a3ffff4d103fdcdd5776449146 else 0) else (if j = 346 then 0x9c02cd453b4f3fe3ed3fffd20483425d90a else 0))) else (if j < 362 then (if j < 360 then (if j = 347 then 0x86c0144174487da40b80718e33d78b4fb99 else 0) else (if j = 360 then 0x66401340ff5cbef393ed5a54b293fb3a7c4 else 0)) else (if j < 378 then (if j = 362 then 0x74823f35493c3b049d22d8d17483ff4315c else 0) else (if j < 399 then (if j = 378 then 0x6d0014895b65bd52e75d54d32373c859373 else 0) else (if j = 399 then 0xe7b52e5d9c550abf2d03ffcc25dd87e00c0 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 378 then (if j < 327 then (if j < 317 then (if j = 15 then 0x80001646629ddd87cdcb6820c88a1080a20 else 0) else (if j = 317 then 0x800015be519322aa114661a425f6708e611 else 0)) else (if j < 372 then (if j = 327 then 0x803ffb65fbb15d6335c4914b2b42963b2b7 else 0) else (if j < 376 then (if j = 372 then 0x800016e5d234ed98c6985722f6928483a3e else 0) else (if j = 376 then 0x8000164da898abf8d1705d9cb8d69961e6a else 0)))) else (if j < 392 then (if j < 391 then (if j = 378 then 0x80001afa56805b47117389e0985dcd8adc1 else 0) else (if j = 391 then 0x80001b02652cbb54d93e8ca418f63963d88 else 0)) else (if j < 401 then (if j = 392 then 0x803ff892506d5bf4071687d915b21ccd194 else 0) else (if j < 403 then (if j = 401 then 0x803ff2606cad67c7f3cfaa9bcba9f053d72 else 0) else (if j = 403 then 0x803e468f0e8e8fa0c7ea878de6f9487ffff else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 86 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 86 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 86 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 86 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 86 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 86 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 86 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 86 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 86 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 86 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 86 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 86 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 86 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 86 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 86 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 86 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 86 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 86 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 86 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 86 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 86 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 86 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 86 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 86 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 86 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 86 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 86. -/
theorem checked : Rows 86 87 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row086

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
