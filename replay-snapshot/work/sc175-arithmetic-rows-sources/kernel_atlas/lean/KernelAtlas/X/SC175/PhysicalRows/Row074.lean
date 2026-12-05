import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row074

private def orth (j : Nat) : Nat := (if j < 196 then (if j < 126 then (if j < 42 then (if j < 29 then (if j < 17 then (if j = 11 then 0xac4205047dffd05e31b15193cf14e5f7cf4 else 0) else (if j = 17 then 0x17f468482af43d20062138992e33b6690a8 else 0)) else (if j < 33 then (if j = 29 then 0x918013dbbf4c4eee29a25db684e561f64ae else 0) else (if j = 33 then 0xce3e7ffce95cca2e0d80eaa3b4f103d787e else 0))) else (if j < 85 then (if j < 79 then (if j = 42 then 0xa500152bae3ad3fe6148527a44e0f4e7948 else 0) else (if j = 79 then 0x8400151f764cd714db694cf4948d4e6e35b else 0)) else (if j < 113 then (if j = 85 then 0x9441d584f4ffd15da92c61601d6d04e1495 else 0) else (if j < 116 then (if j = 113 then 0xf6e86439c39fe2229814bbff433bf468ed else 0) else (if j = 116 then 0x1b37f423972bbff4a98b14bb557f497b564 else 0))))) else (if j < 135 then (if j < 131 then (if j < 130 then (if j = 126 then 0xf4795f04e64f58ef1cc6e5940528d7ffd0a else 0) else (if j = 130 then 0xdfbfffcd1f4751be4526f45e05c8c7cdcdf else 0)) else (if j < 132 then (if j = 131 then 0x920015836f2dd5b55fc93cb0539d7492766 else 0) else (if j < 134 then (if j = 132 then 0x788014d39b3fd07ee173493cb5355fe08e3 else 0) else (if j = 134 then 0x8e40146b7550cf8e9d8e5fbd73e15ccf11b else 0)))) else (if j < 156 then (if j < 139 then (if j = 135 then 0xb280148cb1f4899e5e2a510cefa52afa0f3 else 0) else (if j = 139 then 0x7040140fa35e8f2473d343ba52e5a45ff72 else 0)) else (if j < 161 then (if j = 156 then 0x13b0161f8d27fff4653515be85174d5d9bb else 0) else (if j < 189 then (if j = 161 then 0x1ab4e43ba13e3ff30999317d341f8875902 else 0) else (if j = 189 then 0x77c013778f7110d5137f5a75f3ad8d4fb81 else 0)))))) else (if j < 280 then (if j < 240 then (if j < 215 then (if j < 209 then (if j = 196 then 0x81c0759f7939534efd47467ff4f52dca156 else 0) else (if j = 209 then 0x6b4f63fb31d7ff41545227d4557af4d56a else 0)) else (if j < 217 then (if j = 215 then 0x99c0161cd9e8109dbd8849585e212ee510b else 0) else (if j = 217 then 0xec76fffd0536585ec0efed984678a5e78e5 else 0))) else (if j < 264 then (if j < 248 then (if j = 240 then 0xe07d6eecd051130ebd52ffd8e40937db0ce else 0) else (if j = 248 then 0xae4204e4faf047ddfe0f67d22d8d57ffc85 else 0)) else (if j < 269 then (if j = 264 then 0xa3c274b3c942130d757556b235c11cffcf8 else 0) else (if j < 278 then (if j = 269 then 0x8a4015cba838d4adf53b3eb746451bea53d else 0) else (if j = 278 then 0xa3c134e8ffffccfde97e6e9abd2522f585a else 0))))) else (if j < 335 then (if j < 307 then (if j < 282 then (if j = 280 then 0xa24014abdc560d8e353d54f843f132f9516 else 0) else (if j = 282 then 0x126c074363363c63595944bff47f8a3696c else 0)) else (if j < 313 then (if j = 307 then 0x9c0015091cec8bdda5cb66d5add962e14ae else 0) else (if j < 328 then (if j = 313 then 0xee752f70b93f9a7e8d24ffcfa56124ef0cf else 0) else (if j = 328 then 0xdd360f70a14a14fe5976ffd794ed3ddb0a4 else 0)))) else (if j < 369 then (if j < 355 then (if j = 335 then 0x1ef324ef883cbff41d451ff994537874989 else 0) else (if j = 355 then 0xbac17839514bce42d602c3ff5b35741987 else 0)) else (if j < 377 then (if j = 369 then 0x71801507a360516353b03cf884d54748be7 else 0) else (if j < 387 then (if j = 377 then 0x18ee16077a3d3dc3316836fff4035958d6a else 0) else (if j = 387 then 0x10b5c547af423ff2715d45fb5387f756d01 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 387 then (if j < 280 then (if j = 132 then 0x80001955e7735e567277875ab95a61655eb else 0) else (if j = 280 then 0x800017999ba862078ddb7d1bf9de6e635da else 0)) else (if j < 396 then (if j = 387 then 0x800015e15194e488aa73849bf979d47d209 else 0) else (if j < 402 then (if j = 396 then 0x80001b11aabbdbc800e8861cca72356bd9d else 0) else (if j = 402 then 0x800014a7506b40fdf24f94225625948ae43 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 74 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 74 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 74 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 74 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 74 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 74 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 74 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 74 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 74 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 74 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 74 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 74 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 74 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 74 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 74 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 74 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 74 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 74 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 74 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 74 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 74 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 74 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 74 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 74 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 74 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 74 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 74. -/
theorem checked : Rows 74 75 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row074

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
