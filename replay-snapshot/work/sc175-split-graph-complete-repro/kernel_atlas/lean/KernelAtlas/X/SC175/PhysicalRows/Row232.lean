import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row232

private def orth (j : Nat) : Nat := (if j < 174 then (if j < 116 then (if j < 60 then (if j < 24 then (if j < 23 then (if j = 18 then 0xcff83543ff3f921d3d443af7f5893df4527 else 0) else (if j = 23 then 0xf5aef47ffb2afff4412b127fc487a474126 else 0)) else (if j < 30 then (if j = 24 then 0xd1b8553fff3792ed75494aba845100ef15e else 0) else (if j = 30 then 0x9e00133bdc5a50f5937b577b623d7e62f55 else 0))) else (if j < 86 then (if j < 79 then (if j = 60 then 0x9d0014c3e545cdd4afcd3738c2c1646e7cb else 0) else (if j = 79 then 0x7ebff6a88ee8d36d35a2549a3d94e7ef900 else 0)) else (if j < 96 then (if j = 86 then 0xf5f174fbff333ef3b51b2afce44ffd5a90e else 0) else (if j = 96 then 0x77c0145bc0611294db4651b8c451414ef9d else 0)))) else (if j < 139 then (if j < 125 then (if j < 120 then (if j = 116 then 0x94fffeec646752ed7db6ee9ac48562e2c8c else 0) else (if j = 120 then 0xe7f554c7ff21fe350d2212fba5a3a96b53d else 0)) else (if j < 131 then (if j = 125 then 0x9500149bd23852d5a7924e32c2fd33823a2 else 0) else (if j = 131 then 0x7ebff6ccb0db13ad619f441c1ded25d9529 else 0))) else (if j < 159 then (if j < 156 then (if j = 139 then 0x827ff5f4b7d00ced426e4d0f4e5137f5d35 else 0) else (if j = 156 then 0x877ffe44865bdc3dd142f093646d50ef0e1 else 0)) else (if j < 167 then (if j = 159 then 0xd27424afff4f514c197f53f0f5615bfd4f9 else 0) else (if j = 167 then 0x8f7e070001d9bb42c674331b6e0f64678fa else 0))))) else (if j < 272 then (if j < 209 then (if j < 189 then (if j < 188 then (if j = 174 then 0xe1f4c5e3c72dba54455434fff50b964a92d else 0) else (if j = 188 then 0x94bdf9a0e7f773a005993f9fed5b7e4b104 else 0)) else (if j < 205 then (if j = 189 then 0x7cbff5486ff0cebdda1c57134eb4f5fc0de else 0) else (if j = 205 then 0xd9b4138fff4611ad499a60b6044133f94f5 else 0))) else (if j < 253 then (if j < 218 then (if j = 209 then 0x8bffff7c6d5957be254cec5a050904efca9 else 0) else (if j = 218 then 0xe5771393ff44cede718157ffc3054ae4d08 else 0)) else (if j < 254 then (if j = 253 then 0x743ff61415f4d46e19c73f54ef68cff5d36 else 0) else (if j = 254 then 0x908043afd068cf745797463ff2dd744cb8c else 0)))) else (if j < 311 then (if j < 284 then (if j < 282 then (if j = 272 then 0xd2f74513c73a91ee356047bff4053dd3159 else 0) else (if j = 282 then 0x85bffe24c5629dbd80eccdd655f4f2fd500 else 0)) else (if j < 308 then (if j = 284 then 0xf03172c3c639bff571490bfb84c76a86965 else 0) else (if j = 308 then 0xc8f36543f24614ec414852efc58110ffd4a else 0))) else (if j < 335 then (if j < 314 then (if j = 311 then 0xe433962fd8233e64b4fe173ff5079055180 else 0) else (if j = 314 then 0xde74a44bff45cf6dd56e47b9c4995af6ceb else 0)) else (if j < 361 then (if j = 335 then 0x887ffd78d763984d6d5ee5dbf45d4acf10e else 0) else (if j < 380 then (if j = 361 then 0x758014b7d662cfa37f993e3ba4653644fec else 0) else (if j = 380 then 0xe66df5efa63d7c736949393ff4238c51543 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 377 then (if j = 355 then 0x800017a2e2545d58c5e06b6968024552a2e else 0) else (if j = 377 then 0x8000154afd961f2639d8622a589e3d4c63f else 0)) else (if j < 396 then (if j = 386 then 0x803ab62401b2ed29aa6f736a056726162bd else 0) else (if j < 404 then (if j = 396 then 0x80001a92b09459366d2d90ab36067f505c9 else 0) else (if j = 404 then 0x803ff635367e113b6b58baeb335ecc85ca7 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 232 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 232 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 232 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 232 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 232 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 232 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 232 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 232 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 232 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 232 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 232 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 232 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 232 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 232 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 232 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 232 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 232 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 232 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 232 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 232 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 232 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 232 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 232 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 232 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 232 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 232 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 232. -/
theorem checked : Rows 232 233 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row232

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
