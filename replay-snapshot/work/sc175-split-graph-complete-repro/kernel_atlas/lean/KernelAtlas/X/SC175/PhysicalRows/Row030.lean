import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row030

private def orth (j : Nat) : Nat := (if j < 143 then (if j < 50 then (if j < 28 then (if j < 10 then (if j = 3 then 0x7a4015d4f1fb95141f5440166e40f855bbb else 0) else (if j < 20 then (if j = 10 then 0x7840b37d3ef44a2ffd706a827e5576d89c2 else 0) else (if j = 20 then 0x7978d11c343da22f7c22dc03c7ab487f9 else 0))) else (if j < 37 then (if j < 34 then (if j = 28 then 0x63802604ecffcf24fb6537d44de5534afe6 else 0) else (if j = 34 then 0x64c165d44ede13bffd8a5946cccd31cfa8d else 0)) else (if j < 39 then (if j = 37 then 0x69c144a8d7f38c9ffd6958433e4158d3238 else 0) else (if j = 39 then 0x15f9869d452d7ff3977c1e9b169b6b38be2 else 0)))) else (if j < 101 then (if j < 61 then (if j < 52 then (if j = 50 then 0x5480142fd02f95072f4c367ae5097a41bb7 else 0) else (if j = 52 then 0x7fc07550edffd075775c49d69de1213ffd9 else 0)) else (if j < 73 then (if j = 61 then 0xe1ba0fe0d9fd8bf3a990dad55dac0160255 else 0) else (if j = 73 then 0x7b0014f7b64258e5272c42b658656d4030a else 0))) else (if j < 121 then (if j < 108 then (if j = 101 then 0x9f3f855480d7d744b854a931377fd337ff else 0) else (if j = 108 then 0xf5f2de70edf9592438f1ffd3fea91f470dc else 0)) else (if j < 140 then (if j = 121 then 0x7e00152137f38baf791b488aff254de6182 else 0) else (if j = 140 then 0x639789d6b1c38c337a64f0f1363f1437ff else 0))))) else (if j < 244 then (if j < 227 then (if j < 207 then (if j < 146 then (if j = 143 then 0xf23b3f64cdffd0e3e953ef563e386457d8f else 0) else (if j = 146 then 0xf5330f90b8f856f3154fd954affc2c70166 else 0)) else (if j < 219 then (if j = 207 then 0x794015352df49124b3764950bf653a5476d else 0) else (if j = 219 then 0xfaecfee0baf41c93c903ebd45ffcb55c4e7 else 0))) else (if j < 241 then (if j < 232 then (if j = 227 then 0x18f0f9a18e2f72f4071e5417d3035547fff else 0) else (if j = 232 then 0x62001577b623d7e62f5533bdc5a50f5937b else 0)) else (if j < 242 then (if j = 241 then 0xf7f52fcceaffd4a3310dfd911ed88c5715a else 0) else (if j = 242 then 0x1bbbc6216419be74eb8d44111663ff35f71 else 0)))) else (if j < 300 then (if j < 285 then (if j < 246 then (if j = 244 then 0x70801547e22fdac44f503175a8b54240f6f else 0) else (if j = 246 then 0xff31de9851ffdb03ed5fda5b2fd04b63518 else 0)) else (if j < 293 then (if j = 285 then 0x8e01740139ecce6ffd3063c7df6d1cdf181 else 0) else (if j = 293 then 0x5242043ff926d6564b672fb6c60978377ff else 0))) else (if j < 356 then (if j < 320 then (if j = 300 then 0x77801530ffea51bf192a4a8efd6134ee5a1 else 0) else (if j = 320 then 0x9a42153580e30c8ebd30608bcffd51d551d else 0)) else (if j < 376 then (if j = 356 then 0x854014d93ff5d0859f445912ce454c43387 else 0) else (if j = 376 then 0x74c0145515f3cfcfe5114f08ee390fe9df2 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 348 then (if j = 255 then 0x800013aa7e44f2c96dfe68a037b6b58fd79 else 0) else (if j = 348 then 0x803ff99deb4dad3851915b983842c587a1c else 0)) else (if j < 394 then (if j = 392 then 0x803ffb5e24216582cf7547db0bfdd0bb974 else 0) else (if j < 403 then (if j = 394 then 0x803ff83ebf4ca29789f5b45afbd5936f53c else 0) else (if j = 403 then 0x803ca92afc5d37415d7b68928903ff8bcc8 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 30 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 30 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 30 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 30 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 30 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 30 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 30 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 30 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 30 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 30 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 30 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 30 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 30 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 30 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 30 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 30 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 30 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 30 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 30 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 30 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 30 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 30 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 30 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 30 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 30 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 30 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 30. -/
theorem checked : Rows 30 31 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row030

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
