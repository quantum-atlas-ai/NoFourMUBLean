import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row339

private def orth (j : Nat) : Nat := (if j < 157 then (if j < 94 then (if j < 71 then (if j < 22 then (if j = 12 then 0x82fff6850743b9247f9a33593633823cb9f else 0) else (if j = 22 then 0x7e41ae250ed6e1a5d47eed0f1ffd224ad0f else 0)) else (if j < 72 then (if j = 71 then 0xfd73c4616dfb124f28a144ce2ffc8dfd18b else 0) else (if j < 83 then (if j = 72 then 0x897ff3d793311925ffa34bf966acea3afbc else 0) else (if j = 83 then 0xe7f8b380cbf75574a3f94d541ffcb242fce else 0)))) else (if j < 118 then (if j < 104 then (if j = 94 then 0x82ff033b803459877b6a4cb6852945363ff else 0) else (if j = 104 then 0x827f63fbd81d9636cf9e3b7ce54d18373ff else 0)) else (if j < 122 then (if j = 118 then 0x7cbff5213c3bb825b79f4494c6d3a332383 else 0) else (if j < 151 then (if j = 122 then 0xa9417f24a9e41ce558dae291cffc7b5b573 else 0) else (if j = 151 then 0x857fb303de2d174633ae463986f11a1efff else 0))))) else (if j < 224 then (if j < 168 then (if j < 158 then (if j = 157 then 0xeef5b404aaf998d3f7e53b939ffca05bbcd else 0) else (if j = 158 then 0x9a801f00ffe2da2590b0ee8ecf38c44fd88 else 0)) else (if j < 180 then (if j = 168 then 0xe1f4c424cbf99614c3b64054becce048fff else 0) else (if j < 182 then (if j = 180 then 0xd3fb7310fbf2125557fe5dd0dffd082fbb7 else 0) else (if j = 182 then 0xd0b5739d18f595457b794f94cd59223ffff else 0)))) else (if j < 271 then (if j < 259 then (if j = 224 then 0xd737a3f4e3ec93954be349519ffcff463ab else 0) else (if j < 268 then (if j = 259 then 0x91401f990ceb1ae58452f9ccffd4de3ed7d else 0) else (if j = 268 then 0x833bb3436f3119e823574fb5e4f9363c7ff else 0))) else (if j < 275 then (if j = 271 then 0x8a7ff433be15d7a687c541ff1584a94b3d2 else 0) else (if j < 288 then (if j = 275 then 0x74001d5906e31f763096eb513f695235540 else 0) else (if j = 288 then 0xf832650d53ed5aae387d4395bf0c71ffd64 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 270 then (if j < 118 then (if j < 70 then (if j < 22 then (if j = 12 then 0x80001991c5919848e5d4ab6548c13e6dddb else 0) else (if j < 45 then (if j = 22 then 0x800017e1ee7f98779aae7ee8b6d97e7227e else 0) else (if j = 45 then 0x8000198e4961e845e1d1a2a897a1ba4fe0c else 0))) else (if j < 72 then (if j < 71 then (if j = 70 then 0x800018c62d5da276de4d9f26f745ca4b64e else 0) else (if j = 71 then 0x8000182e2b7a2206ba149ba7e75db65662e else 0)) else (if j < 94 then (if j = 72 then 0x800018edb891a557dd7ba25e38f5cd6f9cc else 0) else (if j = 94 then 0x8000186d7ea4e0f7fdc5a01f8989a4751ae else 0)))) else (if j < 157 then (if j < 122 then (if j = 118 then 0x800018521c819bf93dbca0e6a89d30765e3 else 0) else (if j < 145 then (if j = 122 then 0x8000155a446a6667e65e7ce686c9ea70a46 else 0) else (if j = 145 then 0x800016f2639c1fc7e97a92e779b1157d9c6 else 0))) else (if j < 225 then (if j < 158 then (if j = 157 then 0x80001a3a4c712306599ba9a56739c9611e9 else 0) else (if j = 158 then 0x800016d25a6020689a457be7c70dc072e47 else 0)) else (if j < 255 then (if j = 225 then 0x80001ac64e76d37a5958aca8e7c90774df4 else 0) else (if j = 255 then 0x803f14efff53a48769568e7f28dcb867947 else 0))))) else (if j < 359 then (if j < 288 then (if j < 275 then (if j = 270 then 0x800016d5ffa95d97a5e49563d9e55b7a9b0 else 0) else (if j < 280 then (if j = 275 then 0x800017a20e6518996e917b2996cd6a79a79 else 0) else (if j = 280 then 0x803ff62a838094a7aabc82da2af15190604 else 0))) else (if j < 304 then (if j < 292 then (if j = 288 then 0x800018cdb070a317b23e9d654731d651a50 else 0) else (if j = 292 then 0x800017222e7b60263e8c9927f6fdb75265e else 0)) else (if j < 322 then (if j = 304 then 0x800019a67e6f9849cd649e6937d91f7d1eb else 0) else (if j = 322 then 0x80001776576ea5e6262a9568a74dd45821a else 0)))) else (if j < 385 then (if j < 377 then (if j < 368 then (if j = 359 then 0x80001a195783e459a56596dc3801f58b9be else 0) else (if j = 368 then 0x80001831d57c97282ab293e659b5396720a else 0)) else (if j < 379 then (if j = 377 then 0x803ff8ca69b89b3754fc6b1be77e44622ec else 0) else (if j = 379 then 0x803fd62e222118aaa39d7f5a9476a4267ff else 0))) else (if j < 398 then (if j < 387 then (if j = 385 then 0x8000178696b248a4c3069ba89a88e03f28a else 0) else (if j = 387 then 0x803ff82590b2ea754da273e336f61c5a2be else 0)) else (if j < 405 then (if j = 398 then 0x803ff55fda66a1d994b387bc98aced6456f else 0) else (if j = 405 then 0x803ff55d976daf85d2f1ca1f9921375f1e5 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 339 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 339 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 339 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 339 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 339 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 339 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 339 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 339 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 339 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 339 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 339 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 339 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 339 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 339 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 339 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 339 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 339 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 339 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 339 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 339 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 339 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 339 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 339 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 339 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 339 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 339 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 339. -/
theorem checked : Rows 339 340 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row339

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
