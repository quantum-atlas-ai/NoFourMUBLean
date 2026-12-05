import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row156
private def orth (j : Nat) : Nat := (if j < 262 then (if j < 241 then (if j < 219 then (if j < 198 then (if j = 186 then 0x88bbc387ffd381256a6679b86de10f4f0d2 else 0) else (if j = 198 then 0x8a7eaeace1e0ce540e0affd39ed8c159ceb else 0)) else (if j < 232 then (if j = 219 then 0xe9b25ffcbe60b813f543f0d5f3dfb859cc8 else 0) else (if j = 232 then 0x78ffff093646d50ef0e1e44865bdc3dd142 else 0))) else (if j < 246 then (if j < 244 then (if j = 241 then 0xdc760ffd104b77a45d33ef909493cd528fe else 0) else (if j = 244 then 0x7f7ffef12740113fa91ffc8ae61178e58ce else 0)) else (if j < 255 then (if j = 246 then 0xddb17ffcd362f2d4c146ce5aa44fea4f8e2 else 0) else (if j = 255 then 0xc8712f9126546f45954cb296d4cfff4d960 else 0)))) else (if j < 360 then (if j < 334 then (if j < 293 then (if j = 262 then 0x8b3fff44fb4dce0f4d49f550b46174f3cc5 else 0) else (if j = 293 then 0x867ffee0ab4a93cfad4be409f58a25e30bd else 0)) else (if j < 347 then (if j = 334 then 0x81fffed53fe711d4f915e0522e91ab508cc else 0) else (if j = 347 then 0x883fff1508f093742930ec926e15cc60c54 else 0))) else (if j < 378 then (if j < 363 then (if j = 360 then 0x8ffffef4a1d5d3144209f118de38f95c8b6 else 0) else (if j = 363 then 0xf0eee007d659b7760dc85e3d62bbf257cb3 else 0)) else (if j < 398 then (if j = 378 then 0x89fe6ecd16ec4dd40da7ffd01e3d3e5dcbc else 0) else (if j = 398 then 0xde3b2ffcdd517f64f4acf3cc1497fe3816d else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 365 then (if j < 360 then (if j = 327 then 0x80001c9a54875736695cae2387f93e98972 else 0) else (if j = 360 then 0x800016d1a9646a789a457c647702008e9ce else 0)) else (if j < 393 then (if j = 365 then 0x80001afa173d23d71e33a8a497dd4e9b163 else 0) else (if j < 402 then (if j = 393 then 0x803ffbc9479577831137841a3601eb74b0f else 0) else (if j = 402 then 0x80001716436910ac2641885a6612289a224 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 156 orth unbiased (156 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 156 orth unbiased (156 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 156 orth unbiased (156 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 156 orth unbiased (156 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 156 orth unbiased (156 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 156 orth unbiased (156 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 156 orth unbiased (156 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 156 orth unbiased (156 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 156 orth unbiased (156 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 156 orth unbiased (156 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 156 orth unbiased (156 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 156 orth unbiased (156 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 156 orth unbiased (156 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 156 orth unbiased (156 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 156 orth unbiased (156 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 12 (fun d => checkPair 156 orth unbiased (156 + (240 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 156 pass both released edge tests. -/
theorem checked : Rows 156 157 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 12)] (by decide +kernel)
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
end Row156

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
