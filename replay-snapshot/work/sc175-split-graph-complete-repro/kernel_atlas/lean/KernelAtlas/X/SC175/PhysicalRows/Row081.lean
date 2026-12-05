import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row081

private def orth (j : Nat) : Nat := (if j < 189 then (if j < 130 then (if j < 79 then (if j < 33 then (if j < 29 then (if j = 11 then 0x92801394c9eed11f5dae5493cf88f4f74bf else 0) else (if j = 29 then 0x7740135b6c588dffd189633b14a171ef86c else 0)) else (if j < 42 then (if j = 33 then 0xd779dffd2054472f0d5be8a5f4acaee4495 else 0) else (if j = 42 then 0x870014435c4c528fe5425a3d64ad03e3907 else 0))) else (if j < 113 then (if j < 85 then (if j = 79 then 0x5c80153b67775ab2df0c487a05a52154763 else 0) else (if j = 85 then 0x7a4013f537f2d16f3d1c5ea01e3110e8049 else 0)) else (if j < 116 then (if j = 113 then 0x1ab3860b8e4afc3109bf59bff32fcf580a2 else 0) else (if j < 126 then (if j = 116 then 0x1fff43cf8938bff2d9ed2d3dc3775c8b50a else 0) else (if j = 126 then 0xf3f2af3d0f49143fe0c5e91884a4a0ffd0c else 0))))) else (if j < 135 then (if j < 132 then (if j < 131 then (if j = 130 then 0xe739effd363fcd7fb509f5e0b53476de4e1 else 0) else (if j = 131 then 0x6ac015bb59551a231f7d3b7554b54f75b6b else 0)) else (if j < 134 then (if j = 132 then 0x608384973a4e904ffd63527e552974d70b8 else 0) else (if j = 134 then 0x744283e3165e8f9ffd7f64bf33e173c80f0 else 0))) else (if j < 156 then (if j < 139 then (if j = 135 then 0x958013590adf8b7f521657ce6f8155f04c5 else 0) else (if j = 139 then 0x48c0e413937e54722f9f3bfff3bd8048783 else 0)) else (if j < 161 then (if j = 156 then 0x17b605cf842fffe3018b27fff37b596ad80 else 0) else (if j < 183 then (if j = 161 then 0x22bad3db9f4e3ff125eb463ef27fa5834a8 else 0) else (if j = 183 then 0xec765ffd3c42905fa0cdda1da60c43f9114 else 0)))))) else (if j < 278 then (if j < 217 then (if j < 209 then (if j < 196 then (if j = 189 then 0x50c013437d94d493733b53bb94816d38b8a else 0) else (if j = 196 then 0x69847517164d12fff14650bff4f945c2932 else 0)) else (if j < 215 then (if j = 209 then 0x9fd0603ad297ff2719434bfd36bd95cd0b else 0) else (if j = 215 then 0x7e8014e51dd6913f21764b982e6d4de30dc else 0))) else (if j < 248 then (if j < 240 then (if j = 217 then 0xeff17ffd272e54ffc4e1f01b95f065efce7 else 0) else (if j = 240 then 0xe9384f50f54b4e4ff929ffdcb38cefe60cc else 0)) else (if j < 264 then (if j = 248 then 0x944013553de248bf6dff6892ce017efd43f else 0) else (if j < 269 then (if j = 264 then 0x894013ef8d4dd13f495c5cb775651dff8a2 else 0) else (if j = 269 then 0x6d80152b584452effd2145bbd5f120e74f3 else 0))))) else (if j < 313 then (if j < 282 then (if j < 280 then (if j = 278 then 0x8940135d46eecdef59756cdb1da943f5818 else 0) else (if j = 280 then 0x864014138f608cafbd325a7c63d544ec8e6 else 0)) else (if j < 307 then (if j = 282 then 0x1ab106fb5a427ac27196517ff36f9748d27 else 0) else (if j = 307 then 0x818013a557dc8cdf2db564d5fe358dddc7d else 0))) else (if j < 335 then (if j < 328 then (if j = 313 then 0xf16fff7ce63a564f810effd484e0f0f28c6 else 0) else (if j = 328 then 0xe671ff98c64311ff5952ffdab48906e5498 else 0)) else (if j < 387 then (if j = 335 then 0x26b8549f7948fff2819f36baa2af8e7f546 else 0) else (if j < 404 then (if j = 387 then 0x22fa05238d553d2179a7583af277ff64cc2 else 0) else (if j = 404 then 0xef719f6cfd3a92effd11ee99b4e0c7ff8af else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 387 then (if j < 377 then (if j = 355 then 0x80001981fd5c96fb91df95552919cca2dbc else 0) else (if j = 377 then 0x80001786359597698dbb94d77919d092dd5 else 0)) else (if j < 396 then (if j = 387 then 0x800016153f9323a92e6a90185941b598dd3 else 0) else (if j < 407 then (if j = 396 then 0x80001ac594acdbe940f99757f9423591959 else 0) else (if j = 407 then 0x8000192dbf99251ba0599415689e21a1d8c else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 81 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 81 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 81 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 81 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 81 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 81 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 81 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 81 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 81 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 81 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 81 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 81 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 81 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 81 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 81 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 81 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 81 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 81 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 81 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 81 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 81 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 81 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 81 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 81 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 81 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 81 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 81. -/
theorem checked : Rows 81 82 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row081

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
