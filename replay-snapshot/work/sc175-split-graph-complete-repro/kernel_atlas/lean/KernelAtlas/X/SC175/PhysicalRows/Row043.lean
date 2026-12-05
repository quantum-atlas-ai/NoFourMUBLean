import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row043

private def orth (j : Nat) : Nat := (if j < 211 then (if j < 111 then (if j < 62 then (if j < 12 then (if j < 6 then (if j = 4 then 0x89c0147cf4e18c3e1a1e6113de5548ed8ac else 0) else (if j = 6 then 0x82fef4cf8e357ff3b17f21fd344f5c7795b else 0)) else (if j < 22 then (if j = 12 then 0x807ff4376d3dfd0445af2e76d5076d8052b else 0) else (if j = 22 then 0xfff25fe0b4544e5e1997fe5e24cd21dfc52 else 0))) else (if j < 100 then (if j < 80 then (if j = 62 then 0x83fff41f987712640b5d533844016e4bf92 else 0) else (if j = 80 then 0x6180d558acc98ecd7e8d4fca9e852bffd4c else 0)) else (if j < 105 then (if j = 100 then 0x89801558b2e9130dfda651995ea105e48e6 else 0) else (if j = 105 then 0xe5b90457e4384f9f6553477c956d13ffcae else 0)))) else (if j < 184 then (if j < 145 then (if j < 118 then (if j = 111 then 0x650014d826ec556dee22498c9fe8c4fc961 else 0) else (if j = 118 then 0x853ff5878f393c53259e42fce48fa25b0f5 else 0)) else (if j < 158 then (if j = 145 then 0x8cbd24e78c477ff24d8d40fe63979860518 else 0) else (if j = 158 then 0xf2b65ffce54295ae1d32f3d8a630deec88b else 0))) else (if j < 197 then (if j < 193 then (if j = 184 then 0xec7333a795414eff81ad643ff3f134dd8cb else 0) else (if j = 193 then 0x88bff56f773c5875336a4c71e3cd558c339 else 0)) else (if j < 203 then (if j = 197 then 0xff36133bff5303cfa5c273bf31e143fa89a else 0) else (if j = 203 then 0x8c4144a47ef091ede6015d134e78dfffcdc else 0))))) else (if j < 275 then (if j < 261 then (if j < 225 then (if j < 222 then (if j = 211 then 0xda3614fb933d10ef395f523ff47921d6522 else 0) else (if j = 222 then 0xe2f1a427d0540b4dddac6934547145ffcb6 else 0)) else (if j < 259 then (if j = 225 then 0x7d3f562f682d7d13cd94313ff4bb5652570 else 0) else (if j = 259 then 0xefb4eee4ca4a57be8537ffd6546d30e40c1 else 0))) else (if j < 265 then (if j < 263 then (if j = 261 then 0x8dbff3f36d90d6143ae55ffb95457b2e345 else 0) else (if j = 263 then 0x897ff403945c92a56f76583392ad9a7973e else 0)) else (if j < 270 then (if j = 265 then 0x72401584e5cd0fbdea114d530e214ae792b else 0) else (if j = 270 then 0x8e3ff3477b4dbf3341bc393a03b7827f910 else 0)))) else (if j < 330 then (if j < 304 then (if j < 291 then (if j = 275 then 0xf5ad9ffcae51122e1168e85ad58d03f9467 else 0) else (if j = 291 then 0x793ff5db7f6795135f454776659547497ab else 0)) else (if j < 312 then (if j = 304 then 0x873bc68b6c33bba325a23d7ff4c35354937 else 0) else (if j = 312 then 0x927ff3877f8813f3f74556bec3b9ab3b335 else 0))) else (if j < 374 then (if j < 364 then (if j = 330 then 0xebf6645bf84c09af295f4d7c643551ffca8 else 0) else (if j = 364 then 0xebb67393ff43cdaf954e5a7e9378e4fe0f5 else 0)) else (if j < 381 then (if j = 374 then 0xf2ed1f38a846172e6d65ffd884a52ce14a0 else 0) else (if j < 395 then (if j = 381 then 0x8bbff49f995b93e41f8c437a5331806b756 else 0) else (if j = 395 then 0xfe2d7ffcd84ad0aea14cee245530c6de079 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 405 then (if j = 391 then 0x803fc65fff4fabb46d56a6f643fafb4f8ca else 0) else (if j < 407 then (if j = 405 then 0x803ff3b5e3a02492d3b2a7dfc51d86c2d8e else 0) else (if j = 407 then 0x803328360cc6a10af00176a48699f371281 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 43 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 43 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 43 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 43 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 43 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 43 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 43 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 43 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 43 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 43 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 43 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 43 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 43 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 43 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 43 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 43 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 43 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 43 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 43 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 43 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 43 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 43 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 43 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 43 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 43 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 43 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 43. -/
theorem checked : Rows 43 44 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row043

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
