import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row299

private def orth (j : Nat) : Nat := (if j < 197 then (if j < 105 then (if j < 22 then (if j < 6 then (if j = 4 then 0x958133b178da8acffd875957be3987e5476 else 0) else (if j = 6 then 0x89bff557514a7f228d9e343b7297687e173 else 0)) else (if j < 80 then (if j = 22 then 0xfcaeafb52d51090ffd13f49e14149ff10e5 else 0) else (if j < 100 then (if j = 80 then 0x6e4014a524c58d2f69f24ecdee5173f6107 else 0) else (if j = 100 then 0x9900147568e2500fecf74b5e1e8d3de2489 else 0)))) else (if j < 145 then (if j < 111 then (if j = 105 then 0xd4f684db5756111ffd0a42bb651d4bead03 else 0) else (if j = 111 then 0x7400142ce2dc12bf799a4c50af850ef1d10 else 0)) else (if j < 158 then (if j = 145 then 0x91ff356b6f5cbff0cd9247bec1efba67124 else 0) else (if j < 184 then (if j = 158 then 0xef732fc53142108ffccff057f55483f9d02 else 0) else (if j = 184 then 0xd8f14467095cd0effd5f573e840166ce11e else 0))))) else (if j < 270 then (if j < 211 then (if j < 203 then (if j = 197 then 0xdf72745b3d678b2ffd5e62fc22b193d9d0c else 0) else (if j = 203 then 0x9a80139521e98e7fc57c57d6dec112fc082 else 0)) else (if j < 222 then (if j = 211 then 0xcab4253f105a517ffd22493eb4614ecb95e else 0) else (if j < 259 then (if j = 222 then 0xe7b42403ab5f4aefd93458f953895fffcc8 else 0) else (if j = 259 then 0xeaf1aea51e4d132ffcd4f656d3c0e7ec931 else 0)))) else (if j < 330 then (if j < 275 then (if j = 270 then 0x95fff47b43673c51f5c04f38122f937fd27 else 0) else (if j < 304 then (if j = 275 then 0xf26acf991f4f4edf3105e41ad4e0acffcdf else 0) else (if j = 304 then 0x8a3db70351463b4209a0417ff36b6060d3f else 0))) else (if j < 364 then (if j = 330 then 0xdef40527725c8bbffd18477e03f984e20f8 else 0) else (if j < 374 then (if j = 364 then 0xd9b4a467705c8eeffd19503e839d29e4d35 else 0) else (if j = 374 then 0xf7ac0f38e846937ff8fbffd8e3ecdbed4e8 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 377 then (if j < 265 then (if j < 158 then (if j < 111 then (if j = 80 then 0x800018ca957bddc7918a9c1d15da6892199 else 0) else (if j = 111 then 0x800018b2318da3274d689b9aa5e661985ae else 0)) else (if j < 255 then (if j = 158 then 0x800016a245796406c63d81d6d7729c98db0 else 0) else (if j = 255 then 0x803dc3f9c150eaf5d3da8b8b85ed309bfff else 0))) else (if j < 327 then (if j < 270 then (if j = 265 then 0x80001a1e296464e5122d9cdb65c251899f0 else 0) else (if j = 270 then 0x800017bd8b999b589a45951358a5c3a85eb else 0)) else (if j < 354 then (if j = 327 then 0x803bbffdd875e1d33169ecdc2471f56edbf else 0) else (if j < 375 then (if j = 354 then 0x803ff8d9926927171260b7db338ecae243a else 0) else (if j = 375 then 0x800015962a872798fd9d6321e8c67099152 else 0))))) else (if j < 396 then (if j < 393 then (if j < 381 then (if j = 377 then 0x803ff8c61081db18b9d9705d36c6f9ac511 else 0) else (if j = 381 then 0x8000195dda7d201965809f52d7ea4cac55f else 0)) else (if j < 395 then (if j = 393 then 0x80001addd77d37347cec86e2aa89af76591 else 0) else (if j = 395 then 0x800016a5209228e6deaa819477f6c7919a8 else 0))) else (if j < 402 then (if j < 400 then (if j = 396 then 0x803ff8f579e0d848f107739fd499cf986df else 0) else (if j = 400 then 0x803ff157feb91ec830d1a373720f54678c7 else 0)) else (if j < 405 then (if j = 402 then 0x803e24c1e069449fff02b112c62e98d449c else 0) else (if j < 407 then (if j = 405 then 0x803ff42df48fac836b22b699352da1c5d8f else 0) else (if j = 407 then 0x803ff86dffd9a0e9801276df84c1bc8b714 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 299 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 299 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 299 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 299 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 299 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 299 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 299 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 299 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 299 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 299 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 299 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 299 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 299 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 299 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 299 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 299 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 299 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 299 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 299 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 299 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 299 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 299 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 299 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 299 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 299 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 299 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 299. -/
theorem checked : Rows 299 300 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row299

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
