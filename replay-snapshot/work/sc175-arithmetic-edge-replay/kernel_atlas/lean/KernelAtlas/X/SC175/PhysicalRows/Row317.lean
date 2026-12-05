import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row317

private def orth (j : Nat) : Nat := (if j < 139 then (if j < 86 then (if j < 29 then (if j < 23 then (if j = 18 then 0x74bf95a3ff2d59d4233e2837389d663d36b else 0) else (if j = 23 then 0x6dc01e4d01edda33cd1eeb51ff10c262d24 else 0)) else (if j < 42 then (if j = 29 then 0x14f3a4c574f08e7f24e94acf9ffd06f6100 else 0) else (if j < 79 then (if j = 42 then 0xaab44fca5ef50effd524e88eeb4f3e220f else 0) else (if j = 79 then 0x257525e0f2ffd4949b2941178d8114517cb else 0)))) else (if j < 131 then (if j < 120 then (if j = 86 then 0x67c01dfca4f999b3c969e417de808b5c957 else 0) else (if j = 120 then 0x8d401d50ddf39d640d28f2d61e410e534ea else 0)) else (if j < 132 then (if j = 131 then 0x1f34764cb2ffd4f4475c2d176e35135c7c5 else 0) else (if j < 134 then (if j = 132 then 0x14f834a90affcb3fc928470a1f3134f3178 else 0) else (if j = 134 then 0x187154b90bee0d1ffd405b479fed11d8dab else 0))))) else (if j < 280 then (if j < 253 then (if j < 189 then (if j = 139 then 0x2e385558feffd124cb693d91fe69524cbce else 0) else (if j = 189 then 0x2bb62544ffffd0a5335a4b13fe5d2c413cf else 0)) else (if j < 264 then (if j = 253 then 0x1ef615a4caf912b4939b4394fffcee4eb7b else 0) else (if j < 272 then (if j = 264 then 0x62e74fd01f892afacc93bd0cf70d7ffd54 else 0) else (if j = 272 then 0x733ff633d51118b5936c2c3d3634fb553a1 else 0)))) else (if j < 311 then (if j < 284 then (if j = 280 then 0xb2e84c53ef7ccbfe4ef444a5ffcfbee199 else 0) else (if j = 284 then 0x8bc11d60ffe71fc4dcdae6934ffd26554b7 else 0)) else (if j < 314 then (if j = 311 then 0x74401e090bf793646945f1141d8ccc495a7 else 0) else (if j < 369 then (if j = 314 then 0x7f7ff4bffb2215c62b682c7a667167367cd else 0) else (if j = 369 then 0x3672e6110bfc535552f843d6cbcd6b49fff else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 332 then (if j < 272 then (if j < 86 then (if j < 42 then (if j = 23 then 0x8000173e526f1fc7f22b5f65f926059c166 else 0) else (if j = 42 then 0x800018ba4e6e29065da57aebf98dc489908 else 0)) else (if j < 120 then (if j = 86 then 0x8000161a425f6708e6115be519322aa1146 else 0) else (if j < 269 then (if j = 120 then 0x8000181201645df912475ca72915d19f988 else 0) else (if j = 269 then 0x800019e23e56675651e78269295de482920 else 0)))) else (if j < 308 then (if j < 296 then (if j = 272 then 0x800017ea199c2335d9d4899ebb35e5954e6 else 0) else (if j = 296 then 0x800015adf7ade077c5f072e30b9d8ca2908 else 0)) else (if j < 311 then (if j = 308 then 0x8000196d338e229ad95b85db990a09a7947 else 0) else (if j < 330 then (if j = 311 then 0x80001792795921b9e1ac5c2609760da3539 else 0) else (if j = 330 then 0x803ff819d9a1932b259f706ea9b954675f5 else 0))))) else (if j < 385 then (if j < 348 then (if j < 333 then (if j = 332 then 0x8000164145b3a366e26f565b2972279be03 else 0) else (if j = 333 then 0x803d38653e551a2f9dcb3a21b611b3ffdc7 else 0)) else (if j < 374 then (if j = 348 then 0x803d167fe34422f71d7977bff940f0800e2 else 0) else (if j < 380 then (if j = 374 then 0x803ffa312257e6770acaa3214c5950838ec else 0) else (if j = 380 then 0x8000158a9f5ba6f985c2626388566498165 else 0)))) else (if j < 389 then (if j < 386 then (if j = 385 then 0x803e4751df79cd7643ff2e6f15cd359435e else 0) else (if j = 386 then 0x803ff59584aae19bc96145686c34e2b8197 else 0)) else (if j < 397 then (if j = 389 then 0x803ff798dee5e33705b152297f78c8bc48a else 0) else (if j < 406 then (if j = 397 then 0x803ffa22362a201cfd5ab5dbb9f18ec9c3c else 0) else (if j = 406 then 0x803ff782cd6ed1e8de43545aeb6df2b3169 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 317 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 317 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 317 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 317 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 317 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 317 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 317 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 317 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 317 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 317 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 317 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 317 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 317 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 317 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 317 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 317 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 317 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 317 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 317 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 317 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 317 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 317 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 317 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 317 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 317 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 317 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 317. -/
theorem checked : Rows 317 318 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row317

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
