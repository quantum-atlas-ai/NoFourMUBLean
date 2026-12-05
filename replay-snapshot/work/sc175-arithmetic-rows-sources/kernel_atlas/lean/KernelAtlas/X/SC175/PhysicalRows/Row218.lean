import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row218

private def orth (j : Nat) : Nat := (if j < 207 then (if j < 73 then (if j < 50 then (if j < 28 then (if j = 3 then 0x122fe71898ffd46cd5274edeee04c5df914 else 0) else (if j < 48 then (if j = 28 then 0x1377570097ffcbfdcd7941db4e2cf5f88e2 else 0) else (if j = 48 then 0x80fe73afc051511403ff417d22e14c6279c else 0))) else (if j < 52 then (if j = 50 then 0x2af6e533ff43d23d3d3446b7e4611ff954c else 0) else (if j < 61 then (if j = 52 then 0x1a6dc668aeffcffd396c5ade5d1ce7e9cdc else 0) else (if j = 61 then 0x7bfe87c3993f3ad354fa3afff4aba32f98b else 0)))) else (if j < 129 then (if j < 98 then (if j = 73 then 0x1f3235afff3518ad08f73bf505c4e7fdd73 else 0) else (if j < 108 then (if j = 98 then 0x843f3463961c5645fbff4972422952a2352 else 0) else (if j = 108 then 0x6f3ff6dfb1287815b90814b9d6ff5b511b2 else 0))) else (if j < 146 then (if j < 143 then (if j = 129 then 0x8b3ff43fa545d204e7dc45b883396a63b9d else 0) else (if j = 143 then 0x70fff7e3b62976f4811d353d66139835166 else 0)) else (if j < 173 then (if j = 146 then 0x7efff5cbbe46bb738d1d32bcb45fb554d4c else 0) else (if j = 173 then 0x8b401e50275de09d9d5dee4ed50155f70e9 else 0))))) else (if j < 246 then (if j < 232 then (if j < 216 then (if j = 207 then 0x11b506803cfa125d6dbd3391cff4c1ffd59 else 0) else (if j < 219 then (if j = 216 then 0x847d54bf933191758bff3b3762519988b50 else 0) else (if j = 219 then 0x7e7ff52bad407ae56101153755778d6d996 else 0))) else (if j < 241 then (if j = 232 then 0x1af7157ffc3054ae4d08393ff44cede7181 else 0) else (if j < 244 then (if j = 241 then 0x74fff6ffc22efae4b4e815bce59f9053996 else 0) else (if j = 244 then 0x1874f55fff28d99d51192cf806a8fcf5553 else 0)))) else (if j < 262 then (if j < 255 then (if j = 246 then 0x843ff62faa46f7a4651d4076e55fbf4a951 else 0) else (if j < 257 then (if j = 255 then 0x88fff777d33ebbc27cfb587bf467fa2852b else 0) else (if j = 257 then 0x7c3ed44bc231d45483ff3e37332d228239f else 0))) else (if j < 356 then (if j < 293 then (if j = 262 then 0x2f33f587f34317dbb53644ae36611fffd54 else 0) else (if j = 293 then 0x29f7b4a3ff3cd44d1d5b3ff7457d4af550f else 0)) else (if j < 372 then (if j = 356 then 0x206f66e078f353cca59e4f556d88d5ffd37 else 0) else (if j = 372 then 0x7fbff55b9d25d63513cf42f314011c82f9d else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 365 then (if j = 333 then 0x803ffd89fc879c9611379921a721847be46 else 0) else (if j < 372 then (if j = 365 then 0x8000185620202dd62ee3771fd79a395ca97 else 0) else (if j = 372 then 0x80001941606428b82a2b7a6019ae32671de else 0))) else (if j < 393 then (if j = 379 then 0x800088033e0062ce3d065b2419ae17789ef else 0) else (if j < 401 then (if j = 393 then 0x803ffa9da9417bb362192823bbd1e1a25c7 else 0) else (if j = 401 then 0x8036389801bb23e92e63776f16a9766527f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 218 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 218 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 218 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 218 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 218 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 218 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 218 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 218 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 218 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 218 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 218 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 218 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 218 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 218 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 218 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 218 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 218 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 218 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 218 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 218 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 218 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 218 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 218 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 218 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 218 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 218 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 218. -/
theorem checked : Rows 218 219 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row218

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
