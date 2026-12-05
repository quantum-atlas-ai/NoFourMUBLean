import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row145

private def orth (j : Nat) : Nat := (if j < 190 then (if j < 107 then (if j < 43 then (if j < 16 then (if j < 2 then (if j = 0 then 0x803ff55d0f383cd4dfb68254f2fb513ef9f else 0) else (if j = 2 then 0xf3772ddd8150c93ffd33fb8e16617be7c7f else 0)) else (if j < 35 then (if j = 16 then 0x73bff47fd933fc14dd4060baf53fba20d43 else 0) else (if j = 35 then 0xaac0ed691affc626a183f3ccce19c8518d1 else 0))) else (if j < 77 then (if j < 67 then (if j = 43 then 0x73bd240fe639798605184e78c477ff24d8d else 0) else (if j = 67 then 0xedf79e019958c82e8163e314643162ffcc1 else 0)) else (if j < 84 then (if j = 77 then 0xd373bc38d94dfff5199dff1494ab155a513 else 0) else (if j < 97 then (if j = 84 then 0x8a3ff571006e7a33bf5948d973639a5bb66 else 0) else (if j = 97 then 0xd23aae11192dbff5bd3fe1d1445bfb3b965 else 0))))) else (if j < 147 then (if j < 128 then (if j < 109 then (if j = 107 then 0x4a0170af7effc9b8c58d4239ce0dfd3b0f1 else 0) else (if j = 109 then 0x783f530fff323d95e9244f3e247bef2d121 else 0)) else (if j < 142 then (if j = 128 then 0x7efff4550d58fbe50f7a495484979c437c5 else 0) else (if j = 142 then 0x41c8724fa2e14017ea4b5d75de81e42f0ee else 0))) else (if j < 155 then (if j < 149 then (if j = 147 then 0x803ff60d5921ba05db88911283f2e848b8e else 0) else (if j = 149 then 0x88845c894ee70406c204ffcdfde12d4b94f else 0)) else (if j < 160 then (if j = 155 then 0xdc769dd116323ff4b583f1d284c7b148d0c else 0) else (if j < 177 then (if j = 160 then 0xfff6fdb8f96ac67ff18bf3d17505e6eb047 else 0) else (if j = 177 then 0xde745d98f73f3ff45d90f150f3779e5e538 else 0)))))) else (if j < 289 then (if j < 229 then (if j < 210 then (if j < 191 then (if j = 190 then 0x763ed437bd247b76854d4939459bff2993e else 0) else (if j = 191 then 0xc7f56c9150393fb57d4cffd1160b1846d3b else 0)) else (if j < 223 then (if j = 210 then 0x92401d18a6e1ccc61a3bf4d37df133580e7 else 0) else (if j = 223 then 0x464894ab3bc3801756b668afae45fc29532 else 0))) else (if j < 250 then (if j < 230 then (if j = 229 then 0x8abff5dcd04fbde3abb47cd8d1ab724f767 else 0) else (if j = 230 then 0x71801d6cf2e1c4766a4bfb50af690234d5a else 0)) else (if j < 251 then (if j = 250 then 0xe8b27dc5b857455f0963ffd3a51113f0cad else 0) else (if j < 279 then (if j = 251 then 0x84bff450c263fc744bc14f58a2d7dc41ba2 else 0) else (if j = 279 then 0xe8b49dd8c942bff3e1c0ebd4e34fb962cec else 0))))) else (if j < 325 then (if j < 299 then (if j < 290 then (if j = 289 then 0x6ebf5573fe333b23d1347ab705b3ac0058d else 0) else (if j = 290 then 0x89401d593ce9450721b0e94f8e9da43713c else 0)) else (if j < 306 then (if j = 299 then 0x6e7f347bec1efba6712456b6f5cbff0cd92 else 0) else (if j = 306 then 0x488b903f7bffd11839584fb83cf9ba48526 else 0))) else (if j < 358 then (if j < 337 then (if j = 325 then 0x7c7f1447ff3b7bc4493471f9346bdb16158 else 0) else (if j = 337 then 0xd936ee20da427d653971d994f357ff4c147 else 0)) else (if j < 371 then (if j = 358 then 0xc7ba2d194d32bff57149f750f6535e37944 else 0) else (if j < 390 then (if j = 371 then 0x81fff373d8443c746d5a5f3c844bb43f0fa else 0) else (if j = 390 then 0x76828d696af1c015ddfdf7cb9f90fd40586 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 339 then (if j < 327 then (if j = 251 then 0x80001969667e250879da696419f21972dbb else 0) else (if j = 327 then 0x803ffa4225831b544a78721edd3a344e191 else 0)) else (if j < 358 then (if j = 339 then 0x8000192e779b1157d9c66f2639c1fc7e97a else 0) else (if j = 358 then 0x8000177e806a549ad9f8552838aa1182de3 else 0))) else (if j < 392 then (if j < 390 then (if j = 385 then 0x800015ff2da24f55aa6d7ae5c9fa8c47d90 else 0) else (if j = 390 then 0x80001792069b28081925546836b690861d7 else 0)) else (if j < 393 then (if j = 392 then 0x803ff8adca7311e4ffe38a2cb42aa4b887d else 0) else (if j < 401 then (if j = 393 then 0x800017d9c95ab7a7518a4ee7167ea689de7 else 0) else (if j = 401 then 0x803ff1ac31d7dd8abb7f75983aff0b09ab8 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 145 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 145 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 145 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 145 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 145 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 145 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 145 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 145 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 145 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 145 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 145 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 145 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 145 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 145 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 145 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 145 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 145 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 145 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 145 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 145 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 145 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 145 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 145 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 145 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 145 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 145 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 145. -/
theorem checked : Rows 145 146 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row145

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
