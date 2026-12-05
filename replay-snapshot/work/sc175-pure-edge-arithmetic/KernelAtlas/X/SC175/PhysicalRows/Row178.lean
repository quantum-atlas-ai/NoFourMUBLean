import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row178

private def orth (j : Nat) : Nat := (if j < 175 then (if j < 78 then (if j < 35 then (if j < 26 then (if j < 14 then (if j = 2 then 0xf7a139ba9373ff5d12250ff33ebd33ed02 else 0) else (if j = 14 then 0x873ffdf171e0cca51580e58d3e696d58d2e else 0)) else (if j < 31 then (if j = 26 then 0xb44b4456245e001e13c96313339da4e3b27 else 0) else (if j = 31 then 0x7d3ffd9928664d5f213cd70da4be03e4907 else 0))) else (if j < 67 then (if j < 59 then (if j = 35 then 0x82c0137d7a67f9f3f76c5a8f84739551ba7 else 0) else (if j = 59 then 0x30f42d15675afcf44508ffd315530957d14 else 0)) else (if j < 75 then (if j = 67 then 0x536a45bff40ff0440e87d7cd2bf9923568 else 0) else (if j = 75 then 0x29bcff995b3f7ff448b1fa4cb4c7ed3ad43 else 0)))) else (if j < 136 then (if j < 117 then (if j < 99 then (if j = 78 then 0x7cbffe79655b8a6fe0f3f04924f9e4e5cf4 else 0) else (if j = 99 then 0x803ffd8978640def68dffc091629a7d110a else 0)) else (if j < 124 then (if j = 117 then 0x16f8afb51652bff2ad0afed5748fec3e8a4 else 0) else (if j = 124 then 0x22f6df292c59fa63b90edb534363ff4f94a else 0))) else (if j < 149 then (if j < 144 then (if j = 136 then 0x76fffe718e6287bf3505f61073a181ef4fa else 0) else (if j = 144 then 0x893f2e0df1580c5f2c9cffcad58d48e1125 else 0)) else (if j < 160 then (if j = 149 then 0x7f0013d979883862bf3b3d941417fb55f71 else 0) else (if j < 169 then (if j = 160 then 0x7b336fb755bec31966757e12cbb440ce2 else 0) else (if j = 169 then 0x82bffda980c50f65bd9dd4d1ae096e4c971 else 0)))))) else (if j < 247 then (if j < 210 then (if j < 204 then (if j < 200 then (if j = 175 then 0xb7801142528f01bde38f6b4b1351d9deb7b else 0) else (if j = 200 then 0x10b46f80e864be72512bedd7b303ff4f4d1 else 0)) else (if j < 208 then (if j = 204 then 0x80bffdb969ead1f5acf3d28d4d0a35600ed else 0) else (if j = 208 then 0x81be3e19c65406efa10effd144b518f24e0 else 0))) else (if j < 231 then (if j < 230 then (if j = 210 then 0x7d8011a130777b03ffdd4212740bf83abed else 0) else (if j = 230 then 0x58801395136c7b62fbe3589871c7f5443a2 else 0)) else (if j < 235 then (if j = 231 then 0x8a3ffdbda0dc50e5e0fbbf8eee6a114a142 else 0) else (if j < 237 then (if j = 235 then 0x7a3ffdad01d51094aa0bee130d552a694f4 else 0) else (if j = 237 then 0xf72f3a3d4427c35552263785307ff30d6c else 0))))) else (if j < 344 then (if j < 266 then (if j < 258 then (if j = 247 then 0x213a5f8951463ff2990ffc4c6393ec55d23 else 0) else (if j = 258 then 0x2033bd8d2361bea3812affd65427405bce4 else 0)) else (if j < 290 then (if j = 266 then 0x7202d7dd53fe63e93e727f924fb33e4fe else 0) else (if j = 290 then 0x5ac013f96d49b9a413d17714d26b974778a else 0))) else (if j < 366 then (if j < 348 then (if j = 344 then 0x67c0121962567ba46bea67d13383d836fbb else 0) else (if j = 348 then 0x2bb70fd11e3f7ae43935de92f4f7ff3d526 else 0)) else (if j < 384 then (if j = 366 then 0x793ffe7115e70f64ad92e7d05db9bd5d8bc else 0) else (if j < 388 then (if j = 384 then 0x7c7ffe5d22dfca64b1f6fbcf9e98fe55d1d else 0) else (if j = 388 then 0xa725243d2503d658925483ff2b3fe48517 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 388 then (if j < 366 then (if j = 162 then 0x800014fe3e97e955ca1d5ea197de5872257 else 0) else (if j < 379 then (if j = 366 then 0x800017ee4c501fa79a996a60660a1591674 else 0) else (if j = 379 then 0x8034e7ea6f00706c35835e97e982e64ba94 else 0))) else (if j < 390 then (if j = 388 then 0x800019ea3174a2e5a1ed82d9e7e9db9163c else 0) else (if j < 407 then (if j = 390 then 0x8000195e3fb91688c0ef8260a8c1b2915c5 else 0) else (if j = 407 then 0x803aa69aa09756dfb80153dc544a28e5a1c else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 178 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 178 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 178 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 178 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 178 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 178 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 178 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 178 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 178 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 178 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 178 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 178 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 178 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 178 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 178 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 178 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 178 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 178 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 178 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 178 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 178 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 178 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 178 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 178 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 178 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 178 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 178. -/
theorem checked : Rows 178 179 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row178

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
