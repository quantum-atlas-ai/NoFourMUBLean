import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row156

private def orth (j : Nat) : Nat := (if j < 153 then (if j < 89 then (if j < 61 then (if j < 50 then (if j < 8 then (if j = 3 then 0x82c012a17c85b5648b504c169497c843b6b else 0) else (if j = 8 then 0x867ffec8fbded4446979e1969e31715ec99 else 0)) else (if j < 52 then (if j = 50 then 0x80bfff4cf64c939ef50edacab4aa03ea515 else 0) else (if j = 52 then 0x880011896f6db5c5efa356d5e4e39c2f7b6 else 0))) else (if j < 74 then (if j < 73 then (if j = 61 then 0xce766ffd234873c58122ce11246ffd4d169 else 0) else (if j = 73 then 0x78ffff5d6c40913ef4ecec4d94fd52f4513 else 0)) else (if j < 81 then (if j = 74 then 0xecb0115be85174d5d9bb61f8d27fff46535 else 0) else (if j = 81 then 0xe8b6027fff37b596ad805cf842fffe3018b else 0)))) else (if j < 137 then (if j < 108 then (if j < 106 then (if j = 89 then 0x7d7fff6d0dee4c93f598f110dfb1324e4d7 else 0) else (if j = 106 then 0x863fffb0e7de9164ad72dc569f5173414d9 else 0)) else (if j < 133 then (if j = 108 then 0xdef59f9cf95179247d2bffd455837f4bcad else 0) else (if j = 133 then 0xe8b49163bb39b7f799a24dfd93abff4e8cc else 0))) else (if j < 146 then (if j < 143 then (if j = 137 then 0xfa75511bff5136a571b16a3f324bc5458f8 else 0) else (if j = 143 then 0xcfb64ffd2a48f2e51940d654955fe049103 else 0)) else (if j < 148 then (if j = 146 then 0xd873cffd025bb2341d68cc9583d3f25e118 else 0) else (if j = 148 then 0xe43c3277b03a34e6d5c75838d387ff44123 else 0))))) else (if j < 255 then (if j < 232 then (if j < 198 then (if j < 186 then (if j = 153 then 0x953fff84abea12d3d5aafb568df97c6182a else 0) else (if j = 186 then 0x88bbc387ffd381256a6679b86de10f4f0d2 else 0)) else (if j < 219 then (if j = 198 then 0x8a7eaeace1e0ce540e0affd39ed8c159ceb else 0) else (if j = 219 then 0xe9b25ffcbe60b813f543f0d5f3dfb859cc8 else 0))) else (if j < 244 then (if j < 241 then (if j = 232 then 0x78ffff093646d50ef0e1e44865bdc3dd142 else 0) else (if j = 241 then 0xdc760ffd104b77a45d33ef909493cd528fe else 0)) else (if j < 246 then (if j = 244 then 0x7f7ffef12740113fa91ffc8ae61178e58ce else 0) else (if j = 246 then 0xddb17ffcd362f2d4c146ce5aa44fea4f8e2 else 0)))) else (if j < 347 then (if j < 293 then (if j < 262 then (if j = 255 then 0xc8712f9126546f45954cb296d4cfff4d960 else 0) else (if j = 262 then 0x8b3fff44fb4dce0f4d49f550b46174f3cc5 else 0)) else (if j < 334 then (if j = 293 then 0x867ffee0ab4a93cfad4be409f58a25e30bd else 0) else (if j = 334 then 0x81fffed53fe711d4f915e0522e91ab508cc else 0))) else (if j < 363 then (if j < 360 then (if j = 347 then 0x883fff1508f093742930ec926e15cc60c54 else 0) else (if j = 360 then 0x8ffffef4a1d5d3144209f118de38f95c8b6 else 0)) else (if j < 378 then (if j = 363 then 0xf0eee007d659b7760dc85e3d62bbf257cb3 else 0) else (if j < 398 then (if j = 378 then 0x89fe6ecd16ec4dd40da7ffd01e3d3e5dcbc else 0) else (if j = 398 then 0xde3b2ffcdd517f64f4acf3cc1497fe3816d else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 365 then (if j < 360 then (if j = 327 then 0x80001c9a54875736695cae2387f93e98972 else 0) else (if j = 360 then 0x800016d1a9646a789a457c647702008e9ce else 0)) else (if j < 393 then (if j = 365 then 0x80001afa173d23d71e33a8a497dd4e9b163 else 0) else (if j < 402 then (if j = 393 then 0x803ffbc9479577831137841a3601eb74b0f else 0) else (if j = 402 then 0x80001716436910ac2641885a6612289a224 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 156 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 156 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 156 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 156 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 156 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 156 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 156 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 156 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 156 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 156 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 156 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 156 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 156 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 156 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 156 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 156 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 156 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 156 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 156 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 156 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 156 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 156 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 156 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 156 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 156 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 156 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 156. -/
theorem checked : Rows 156 157 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row156

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
