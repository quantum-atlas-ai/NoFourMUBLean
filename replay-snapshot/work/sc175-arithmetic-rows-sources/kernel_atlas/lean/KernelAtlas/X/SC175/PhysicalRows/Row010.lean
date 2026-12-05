import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row010

private def orth (j : Nat) : Nat := (if j < 215 then (if j < 125 then (if j < 85 then (if j < 33 then (if j < 30 then (if j = 11 then 0x73bff377e34d9274eba851b9c219477178c else 0) else (if j = 30 then 0x87c0b6a827e5576d89c237d3ef44a2ffd70 else 0)) else (if j < 60 then (if j = 33 then 0x7cfff3d7c44f36053d5c2db5b553777d92e else 0) else (if j = 60 then 0x740016dcc8d851dda5993e1cadf917de530 else 0))) else (if j < 96 then (if j < 86 then (if j = 85 then 0x757ff4b7da335674ef8b4e35d36cf581795 else 0) else (if j = 86 then 0xc7bcf306b595baf38dbf5d814b4b6ffcc7 else 0)) else (if j < 103 then (if j = 96 then 0x58c016d06bf6923e05634a9d5dd8a4fecec else 0) else (if j < 120 then (if j = 103 then 0x28f844a7e43b936e693440bff3f925ded60 else 0) else (if j = 120 then 0x13b3deac185d1d9e3563ffd374413ff50a8 else 0))))) else (if j < 152 then (if j < 130 then (if j < 126 then (if j = 125 then 0x5e0017048ff255adb52042a27e5cbcda912 else 0) else (if j = 126 then 0x83ffa653c5433a03fcfb2b7ff3eb9c4dd86 else 0)) else (if j < 135 then (if j = 130 then 0x7cbff54bf7447a23c91128ba6433d56d521 else 0) else (if j = 135 then 0x78bff34bf85c8cf453e1423da1596c6abb2 else 0))) else (if j < 181 then (if j < 174 then (if j = 152 then 0x34b264ebf84b943c853c4cf1656131ffd2f else 0) else (if j = 174 then 0x24345d94796a1ecd493cd5d4757d2cffcd9 else 0)) else (if j < 183 then (if j = 181 then 0x27b3243bff4b11cd156551f684654ff5914 else 0) else (if j < 194 then (if j = 183 then 0x77ffa60fdc4bf9e2c921443ff38bd844525 else 0) else (if j = 194 then 0x31b7a4dfff2e97edbd2332b9063106f4942 else 0)))))) else (if j < 296 then (if j < 248 then (if j < 221 then (if j < 217 then (if j = 215 then 0x77bff4b7d1289454f3df39b9f1f14790377 else 0) else (if j = 217 then 0x8b3ff707f130b85450f32d3b5527d34e143 else 0)) else (if j < 240 then (if j = 221 then 0x307834e7ff38d5fde90c44fc243ce4ed583 else 0) else (if j = 240 then 0x82bff48fe1437ad4f50512bab46b867d176 else 0))) else (if j < 256 then (if j < 254 then (if j = 248 then 0x7cfff3fbe5614f0387c839bf53353f4d3e5 else 0) else (if j = 254 then 0x83801684a4d0d06d322748925e1cf0ff146 else 0)) else (if j < 278 then (if j = 256 then 0x25347433ff45521e1d384e3c63651bf0d4b else 0) else (if j < 284 then (if j = 278 then 0x77bff457ec4f9423bf90423bc41cea5dfd3 else 0) else (if j = 284 then 0x10b6bd94016e5b8e6d8efd95b28585f50b6 else 0))))) else (if j < 328 then (if j < 311 then (if j < 307 then (if j = 296 then 0x7f3ff56bec4c76d3f12046b6347fea5e501 else 0) else (if j = 307 then 0x803ff443fb4a11134bea357c82b11a717d8 else 0)) else (if j < 313 then (if j = 311 then 0x20f72de05d5a23ee1101f34e347d46ffcec else 0) else (if j = 313 then 0x8c7ff6c3ee2bf9d4cce211bd9567895dd88 else 0))) else (if j < 349 then (if j < 341 then (if j = 328 then 0x8e3ff55bed34788581031137361f8373173 else 0) else (if j = 341 then 0x3ab5b513ff40d7cce1064572e5c0fafd95c else 0)) else (if j < 352 then (if j = 349 then 0x29f654ebff4091ce052838fb34ad41f412e else 0) else (if j < 386 then (if j = 352 then 0x8c40171852d797fdc99829988f18d0ed188 else 0) else (if j = 386 then 0x30b46453ff53150c793360f1a43519fdd47 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j = 296 then 0x800015e1318fe5f85aa27061f9058c7b667 else 0) else (if j = 391 then 0x80001682c72cb599a5244be7996e4f86596 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 10 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 10 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 10 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 10 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 10 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 10 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 10 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 10 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 10 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 10 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 10 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 10 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 10 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 10 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 10 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 10 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 10 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 10 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 10 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 10 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 10 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 10 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 10 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 10 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 10 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 10 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 10. -/
theorem checked : Rows 10 11 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row010

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
