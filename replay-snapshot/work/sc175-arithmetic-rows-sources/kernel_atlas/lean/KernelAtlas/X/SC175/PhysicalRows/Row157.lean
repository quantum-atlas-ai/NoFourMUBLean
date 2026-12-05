import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row157

private def orth (j : Nat) : Nat := (if j < 163 then (if j < 84 then (if j < 31 then (if j < 2 then (if j = 0 then 0xeb4b23549fb8e367fba594eaef569233ff else 0) else (if j < 25 then (if j = 2 then 0x80c014c7911894e86b733ebb14615544fd4 else 0) else (if j = 25 then 0xaad14c14627fff5b3804a9366d7e92177f else 0))) else (if j < 77 then (if j < 67 then (if j = 31 then 0x7cfff44694d30eec90fd78520fb171d4051 else 0) else (if j = 67 then 0x84401357414092a9f34157376309bb3e7b8 else 0)) else (if j < 78 then (if j = 77 then 0x793e4ff8e6e595761ca9ea10fffcff3b95c else 0) else (if j = 78 then 0x753ff4ba4dde8c6be54c67115e25b7d3cbf else 0)))) else (if j < 147 then (if j < 128 then (if j < 97 then (if j = 84 then 0x21387494e4f090d5c7b745504ffd5f45f72 else 0) else (if j = 97 then 0x7d3dfffd03da4c168534cb936d947d51675 else 0)) else (if j < 136 then (if j = 128 then 0x2075f4191af4d0565b7248525d5d8836fff else 0) else (if j = 136 then 0x7c3ff4fa1ce1d26c94d459947efd51e24b9 else 0))) else (if j < 155 then (if j < 150 then (if j = 147 then 0xa7211e56ffc0a2787a55949ae3de2247ff else 0) else (if j = 150 then 0xdb213297147bff5bf393c97b9df8a27ef3 else 0)) else (if j < 160 then (if j = 155 then 0x82bffffcf0df91c604f6e2913ebcb74e9c3 else 0) else (if j = 160 then 0x8783f4cf36261729c31d4674d2f99751bff else 0))))) else (if j < 251 then (if j < 208 then (if j < 177 then (if j = 163 then 0x117355215635bff4b7603a97e6a386263d1 else 0) else (if j < 191 then (if j = 177 then 0x80fc2ffcffdf94b544e9dc102ef8b6581ba else 0) else (if j = 191 then 0x787e4ffd3be44da670bfec101d950b389fd else 0))) else (if j < 237 then (if j < 229 then (if j = 208 then 0x893ff4e5bbe0d6bc9cf752565cd950ecd19 else 0) else (if j = 229 then 0x2373f38d3ee3d255dfb35dd0dffd3c3d74b else 0)) else (if j < 245 then (if j = 237 then 0x8ec0143b1439d728af5a5736d445564f393 else 0) else (if j = 245 then 0x274f3f5712efff49bb243cd67fbe62eb7d else 0)))) else (if j < 302 then (if j < 279 then (if j < 266 then (if j = 251 then 0x1cbae3e0d7fdd15517e043162f64e6353ff else 0) else (if j = 266 then 0xa401139f3624550ab7554d3a91955959bff else 0)) else (if j < 287 then (if j = 279 then 0x837cdf7cded59815d0f9d5d1cffcc65e14f else 0) else (if j = 287 then 0xf6b93695d473ff50f6b3597ba474229738 else 0))) else (if j < 339 then (if j < 336 then (if j = 302 then 0x1373d21178f0ce468bbc60c9bffd8d33f87 else 0) else (if j = 336 then 0x52c33058833fff5a78041d129f39c27732 else 0)) else (if j < 358 then (if j = 339 then 0x1175b3b939ffca05bbcd404aaf998d3f7e5 else 0) else (if j = 358 then 0x75ffff8551d609973910d451bd6cd143e59 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 339 then (if j < 333 then (if j = 319 then 0x800019e9335a22e93a70b1d9497a775158b else 0) else (if j = 333 then 0x80001cc19989d25921a3b4a00701ed711bd else 0)) else (if j < 348 then (if j = 339 then 0x80001a9a56739c9611e9a3a4c712306599b else 0) else (if j < 376 then (if j = 348 then 0x803ff82e1d08f9e98db3bece2a570f10e3c else 0) else (if j = 376 then 0x803ff67657705e9b09a08ed6daa60694957 else 0)))) else (if j < 393 then (if j < 385 then (if j = 379 then 0x803ff71f3097154b0c96c90d7e56af358ea else 0) else (if j < 392 then (if j = 385 then 0x8000123abba685f8f38288db681e7c771c9 else 0) else (if j = 392 then 0x80001b1dbc4aa474b6df9521266a4f5b246 else 0))) else (if j < 398 then (if j = 393 then 0x803ffe499e1bf735fd6fdf5819b9d4a4430 else 0) else (if j < 405 then (if j = 398 then 0x803ff516de4dea3c2cf8bb5fab91dd205d7 else 0) else (if j = 405 then 0x803fb23b446c1ca5bb47943ff99d90454a5 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 157 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 157 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 157 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 157 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 157 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 157 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 157 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 157 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 157 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 157 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 157 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 157 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 157 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 157 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 157 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 157 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 157 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 157 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 157 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 157 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 157 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 157 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 157 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 157 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 157 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 157 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 157. -/
theorem checked : Rows 157 158 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row157

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
