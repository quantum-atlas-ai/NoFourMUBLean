import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row104

private def orth (j : Nat) : Nat := (if j < 162 then (if j < 99 then (if j < 59 then (if j < 31 then (if j < 25 then (if j = 0 then 0x7b7ff2afca6694c3dfad543e03291b4e7b2 else 0) else (if j = 25 then 0x9f801f00b7599d1dc8e0e29935d0b0ef103 else 0)) else (if j < 35 then (if j = 31 then 0xd238f29bff4ed29e51625f7b03b12af2cf3 else 0) else (if j = 35 then 0xe8beb540a9e48f1e49f24f925f18d0ffd07 else 0))) else (if j < 78 then (if j < 75 then (if j = 59 then 0x903ff567b13bf875b5122038657f2e705ac else 0) else (if j = 75 then 0x8cfff6f7bd3978545508383d64df9342178 else 0)) else (if j < 84 then (if j = 78 then 0xd737e3d7ff4d520e492543bc54a939f2900 else 0) else (if j = 84 then 0x7f7fa41fac27568527ff49b8d149599135d else 0)))) else (if j < 136 then (if j < 124 then (if j < 117 then (if j = 99 then 0xdc376413b84416beb51c43bff4f917d5d47 else 0) else (if j = 117 then 0x8abff583c341b435613d3eb465db8863533 else 0)) else (if j < 128 then (if j = 124 then 0x7dfff4afc257b9b3ad3045fa537bbf5ad3c else 0) else (if j = 128 then 0x867ff45bc84216434be4403c93910563fbf else 0))) else (if j < 147 then (if j < 144 then (if j = 136 then 0xd3b6444bfe50956d191251b4d4f115ffd1c else 0) else (if j = 144 then 0xe97424c7ff3cd7fea4b5363d5568d9f2d54 else 0)) else (if j < 149 then (if j = 147 then 0x7bfca387986bd3538bc149bff3515d47b8d else 0) else (if j < 150 then (if j = 149 then 0xfbfbb6445fe5198e415533992ffc83eed63 else 0) else (if j = 150 then 0x6dc01e605c5d63bde4e3f510040538fd0ff else 0)))))) else (if j < 247 then (if j < 210 then (if j < 200 then (if j < 163 then (if j = 162 then 0xe1b8f35fff4394aef91452fe43b0def4534 else 0) else (if j = 163 then 0x80c01e285c6b5bad7156ea5873ed45ec0e0 else 0)) else (if j < 208 then (if j = 200 then 0x7c3ff3bfaa5bb6d5014c41b2046fa87b92a else 0) else (if j = 208 then 0xdff12493ed3fda9d50f3443386a0efffd21 else 0))) else (if j < 230 then (if j < 229 then (if j = 210 then 0xf3b32530eeffd23e2d195ea4ae04b6d24bc else 0) else (if j = 229 then 0x773ff283d24b9514ebd45f3a61394975373 else 0)) else (if j < 245 then (if j = 230 then 0xfe71559046ff15dec14c3fdb7ffc7dee914 else 0) else (if j = 245 then 0x78c01d74d85ce30ca0ffe311a5a537e6521 else 0)))) else (if j < 302 then (if j < 287 then (if j < 251 then (if j = 247 then 0x8afff54fdd413a84550f28fb542f916e952 else 0) else (if j = 251 then 0x7ffff437af3358b4ebb257b502f10583f83 else 0)) else (if j < 290 then (if j = 287 then 0x7f817f2c215c9f1d495ff11154f544ffca8 else 0) else (if j = 290 then 0xe83475907de692dde9df4e13beacc2ffd22 else 0))) else (if j < 336 then (if j < 333 then (if j = 302 then 0x7abec257c16613b42fcb55fff199605d76f else 0) else (if j = 333 then 0x68431ec81558dfee0d55ffd0f3ad8eea8cf else 0)) else (if j < 339 then (if j = 336 then 0x89c01ec89d54220d10fce5909640f9fe0e0 else 0) else (if j < 344 then (if j = 339 then 0x7dff63b7ce54d18373ff3fbd81d9636cf9e else 0) else (if j = 344 then 0xf33414c0aeffd17e497b645abe0496fd4b8 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 365 then (if j = 327 then 0x803ffc3e4f6f6b9141dc48e0cacdd1b1987 else 0) else (if j = 365 then 0x803ff72a5f09aeb50b845be4ab31709f18f else 0)) else (if j < 390 then (if j = 379 then 0x8037d7dfff365d28953a8b77247a7b455b3 else 0) else (if j < 401 then (if j = 390 then 0x8000196e999cdd16393a91e985ba4255e19 else 0) else (if j = 401 then 0x803ca83401c5e9747b2644693af495982aa else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 104 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 104 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 104 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 104 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 104 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 104 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 104 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 104 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 104 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 104 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 104 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 104 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 104 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 104 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 104 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 104 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 104 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 104 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 104 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 104 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 104 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 104 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 104 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 104 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 104 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 104 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 104. -/
theorem checked : Rows 104 105 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row104

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
