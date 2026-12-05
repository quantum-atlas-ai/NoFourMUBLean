import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row371

private def orth (j : Nat) : Nat := (if j < 211 then (if j < 118 then (if j < 105 then (if j = 62 then 0x827f62ffe1485104c3ff4cfbd23d34623c5 else 0) else (if j < 111 then (if j = 105 then 0xc537d4f7ff3cd9fc392341f3069105f913c else 0) else (if j = 111 then 0x8340168c24fa1a1cc97e48168f5081ee16a else 0))) else (if j < 184 then (if j < 145 then (if j = 118 then 0x757ff683cb38f5b515123df885f3aa44949 else 0) else (if j = 145 then 0x7e7ff5f3c844bb43f0fa373d8443c746d5a else 0)) else (if j < 197 then (if j = 184 then 0xdb38540bff34d75dd143507b34e8f8ef11e else 0) else (if j = 197 then 0xd4f694b3ff4a935c8d536135a40538ef92c else 0)))) else (if j < 291 then (if j < 225 then (if j < 222 then (if j = 211 then 0xccbbc50fff31d7fe00f83b7ca548deefd5a else 0) else (if j = 222 then 0xca32e4d3ff4b96ab655d5d6e856130fcd28 else 0)) else (if j < 261 then (if j = 225 then 0x6c7ff71faa2d37b56d0529bbc65361405a8 else 0) else (if j = 261 then 0x8dfff33fbd5294246fcd54be633d2e4bf9d else 0))) else (if j < 312 then (if j < 304 then (if j = 291 then 0x7bfff457d12cd434d3f144b923311f6bbc3 else 0) else (if j = 304 then 0x78bff773b42df894591b327f459f803c969 else 0)) else (if j < 364 then (if j = 312 then 0x8f7e0317a756123483f9503ff2356954b79 else 0) else (if j = 364 then 0xcb36d4dbf84117dcc1205274c4d4f4ffd43 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 355 then (if j < 255 then (if j < 118 then (if j < 111 then (if j = 6 then 0x800019ed93a25746ee3a9ae43949713fe90 else 0) else (if j = 111 then 0x8000184e8b7da0b77984812ca78a282da71 else 0)) else (if j < 203 then (if j = 118 then 0x8000173d8e889f48ca5c7e2479b17652a94 else 0) else (if j < 225 then (if j = 203 then 0x8000175a586223c7e6167da817ce173ae96 else 0) else (if j = 225 then 0x80001889bd8c18996a0f8aa2f9558a55673 else 0)))) else (if j < 270 then (if j < 265 then (if j = 255 then 0x803cf579475e22170fff6fd8e861066a3ed else 0) else (if j = 265 then 0x80001966755f21b5f21f86e9d7263538669 else 0)) else (if j < 327 then (if j = 270 then 0x800018056ea41d56ca798ae4199d6e4a697 else 0) else (if j < 345 then (if j = 327 then 0x803e2f85657be364fd56ffe165099a43601 else 0) else (if j = 345 then 0x8000173e5e8a1ef89d94672559ce166a9db else 0))))) else (if j < 395 then (if j < 377 then (if j < 375 then (if j = 355 then 0x803ffd1d99265a7c8dbe407188e6892e66b else 0) else (if j = 375 then 0x80001541f07d268a91c152e85a3a2d649e3 else 0)) else (if j < 387 then (if j = 377 then 0x803ffb75a069dc89bda654ed77cab43b244 else 0) else (if j < 389 then (if j = 387 then 0x803ff8a8ce72e6fb26055e33a84e6e2c61c else 0) else (if j = 389 then 0x80001a8e4129503a7ed59f6944d12b82289 else 0)))) else (if j < 397 then (if j < 396 then (if j = 395 then 0x8000161e058d6356ae5f60a789521e45e7d else 0) else (if j = 396 then 0x803ff980f7cd1b19e14c6cb2561d7f4daed else 0)) else (if j < 400 then (if j = 397 then 0x80183376c298d66ffc98576c49c96e562a9 else 0) else (if j < 407 then (if j = 400 then 0x803ff27b75b85dd72567b13702a6a02e9c9 else 0) else (if j = 407 then 0x803ff97128d1a2fa1482736e85f17e57af3 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 371 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 371 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 371 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 371 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 371 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 371 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 371 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 371 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 371 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 371 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 371 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 371 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 371 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 371 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 371 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 371 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 371 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 371 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 371 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 371 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 371 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 371 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 371 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 371 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 371 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 371 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 371. -/
theorem checked : Rows 371 372 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row371

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
