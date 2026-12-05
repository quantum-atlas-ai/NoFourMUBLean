import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row236

private def orth (j : Nat) : Nat := (if j < 204 then (if j < 78 then (if j < 35 then (if j < 14 then (if j = 2 then 0xc728317ff363bd59d3f5afe338bea37d06 else 0) else (if j < 31 then (if j = 14 then 0x7ebffd8131d44875e21ff6924de8dc58949 else 0) else (if j = 31 then 0x713ffca4a677105f2189c55194c678d70cd else 0))) else (if j < 67 then (if j < 59 then (if j = 35 then 0x9d00142d1c7ab9c4db1c485474e35d543b3 else 0) else (if j = 59 then 0x2b316c4d1359be04d95effd66492e75892e else 0)) else (if j < 75 then (if j = 67 then 0x13ed047bff43b884b91e80789373822398a else 0) else (if j = 75 then 0x23391e690641bff4f91df65293afc63cd5a else 0)))) else (if j < 144 then (if j < 124 then (if j < 117 then (if j = 78 then 0x70bffe14f0664d7fe123df4d84da4ada0c3 else 0) else (if j = 117 then 0x11f4cebcba56bff37d5fff5993cfba41cb6 else 0)) else (if j < 136 then (if j = 124 then 0x14b4de7ccc597d342155e3d781ebff5093f else 0) else (if j = 136 then 0x6b7ffe1d086d4acf4d3dea5243addde50d6 else 0))) else (if j < 160 then (if j < 149 then (if j = 144 then 0x7d7ffe05825fce0f78c0f58d057594d790b else 0) else (if j = 149 then 0x984014ad1d9cf80386e42e196463c35eb5d else 0)) else (if j < 200 then (if j = 160 then 0x7b1038fff4eb913517f7d3ae32bac36d0d else 0) else (if j = 200 then 0x530eee883663ff2e573f65b520fe6514c4 else 0))))) else (if j < 258 then (if j < 235 then (if j < 210 then (if j < 208 then (if j = 204 then 0x767ffd9129de0db6598ae8126cb9ab600e1 else 0) else (if j = 208 then 0x76ff8e41495c08fffd2afc11b4b553ee4bd else 0)) else (if j < 230 then (if j = 210 then 0x97801248c68bba1507982fd78467d13abf5 else 0) else (if j = 230 then 0x72c014a0b880792433804f5c72879e4b78f else 0))) else (if j < 247 then (if j < 237 then (if j = 235 then 0x6ffffd24b0c48eb5b29eff177cb09d6d90f else 0) else (if j = 237 then 0x162b938bff4377a5613f69f6d337f42d975 else 0)) else (if j < 250 then (if j = 247 then 0x1c765e590845fff3896af852726bbd5a936 else 0) else (if j = 250 then 0x1b34e427ff31b885fd2b5fb8840bd926187 else 0)))) else (if j < 348 then (if j < 290 then (if j < 266 then (if j = 258 then 0x1aef8c9ce163bef42571ffd8d3ab0e5f4ff else 0) else (if j = 266 then 0xbe9f317ff4eb934495d797b22eba739125 else 0)) else (if j < 344 then (if j = 290 then 0x758014d9155f37f53b6d6a98d357404af89 else 0) else (if j = 344 then 0x814012f10967fa7583965a14f43399367cc else 0))) else (if j < 384 then (if j < 366 then (if j = 348 then 0x1fb47f6cea477ad48d4ee355340bff3c12f else 0) else (if j = 366 then 0x6e7ffe30dadc8b65960dfbd38d5d395fcca else 0)) else (if j < 388 then (if j = 384 then 0x757d9d60f5cc48a5e67fffd4fd8c8f5915b else 0) else (if j = 388 then 0xeeb4247ff4db9258d4455bc42cffa45525 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 365 then (if j < 344 then (if j = 327 then 0x803fff19decf1852091a642063dac2796ce else 0) else (if j = 344 then 0x8000162a6e665c2a72107d68476ddf9497c else 0)) else (if j < 390 then (if j = 365 then 0x803ff9f9ab5ca7e44ad565a2149270792d1 else 0) else (if j < 407 then (if j = 390 then 0x8000191a60b8d578ccee82e69861b58f981 else 0) else (if j = 407 then 0x803935e67f94587ffc3056a1437606f51dc else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 236 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 236 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 236 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 236 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 236 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 236 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 236 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 236 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 236 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 236 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 236 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 236 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 236 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 236 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 236 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 236 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 236 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 236 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 236 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 236 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 236 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 236 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 236 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 236 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 236 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 236 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 236. -/
theorem checked : Rows 236 237 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row236

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
