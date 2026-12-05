import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row352

private def orth (j : Nat) : Nat := (if j < 146 then (if j < 61 then (if j < 28 then (if j < 10 then (if j = 3 then 0x6bc0144d1dfe1375335451d28e45004d3cc else 0) else (if j = 10 then 0x73c0129988f18d0ed18871852d797fdc998 else 0)) else (if j < 37 then (if j = 28 then 0x570224c113ffcee6174a4f916dad6042bd8 else 0) else (if j < 52 then (if j = 37 then 0x6480139d18f50ebf05815e855da14cdc60d else 0) else (if j = 52 then 0x70c1240d21ffd036434b59534d8538393ea else 0)))) else (if j < 108 then (if j < 101 then (if j = 61 then 0xd333dffcefe54c94a58ad115dd802562252 else 0) else (if j = 101 then 0x1c3a05596320bff4bb984451d61fe82afb7 else 0)) else (if j < 121 then (if j = 108 then 0xf5310fdce2f714c4a8d4ffd13f10f13e141 else 0) else (if j < 143 then (if j = 121 then 0x794014259aef0f6de13454ce2e5951e7d45 else 0) else (if j = 143 then 0xe4353ffce5ec4f54e13ee5947e286f571cd else 0))))) else (if j < 246 then (if j < 219 then (if j < 207 then (if j = 146 then 0xe2ee5ffcdae254643d49d293ff60476b9aa else 0) else (if j = 207 then 0x6ac013e54bf5d045b3755d8d0f614548b7c else 0)) else (if j < 241 then (if j = 219 then 0xf2aacffcbeea985470f7e8d28ff8955614a else 0) else (if j < 244 then (if j = 241 then 0xe8308ffcf6ec52c45519ed115e808d57dac else 0) else (if j = 244 then 0x5740142bb3225af68b693f76f65d253f3db else 0)))) else (if j < 300 then (if j < 285 then (if j = 246 then 0xf4ae2ffc7aefd714a52edd174ff44b5b562 else 0) else (if j < 293 then (if j = 285 then 0x8a40132198e990eee5346b8a3ee918e4d4a else 0) else (if j = 293 then 0x4347a40f822619e86f2a4574445d7a463ff else 0))) else (if j < 320 then (if j = 300 then 0x734013f971ea946d953c56926ca539f2955 else 0) else (if j < 356 then (if j = 320 then 0x97401445f1e18e9d75326b4e0f895ed60db else 0) else (if j = 356 then 0x7680139962f610164b4d668f4dfd653b3a1 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 370 then (if j < 207 then (if j < 121 then (if j = 28 then 0x8000196e5c5b1e0801fcaae238520d7d11e else 0) else (if j = 121 then 0x80001941ff712087261ca921983e2962d80 else 0)) else (if j < 285 then (if j = 207 then 0x80001952607edcc84175a66337de117b53f else 0) else (if j = 285 then 0x8000175e127b6506be2aa4a3584e1e64d75 else 0))) else (if j < 394 then (if j < 392 then (if j = 370 then 0x8000173d588ba089125f78d8494a588d9ba else 0) else (if j = 392 then 0x803ff992653261e527076716dc15baaed7d else 0)) else (if j < 399 then (if j = 394 then 0x803ff70e904825f7ce3bbd5bdbe1985117a else 0) else (if j = 399 then 0x800019d65f52653576339c6527ae19635ac else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 352 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 352 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 352 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 352 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 352 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 352 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 352 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 352 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 352 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 352 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 352 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 352 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 352 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 352 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 352 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 352 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 352 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 352 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 352 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 352 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 352 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 352 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 352 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 352 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 352 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 352 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 352. -/
theorem checked : Rows 352 353 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row352

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
