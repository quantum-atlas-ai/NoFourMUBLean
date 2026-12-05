import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row077

private def orth (j : Nat) : Nat := (if j < 172 then (if j < 83 then (if j < 45 then (if j < 6 then (if j = 4 then 0x8f3d151a056f804cbff638e84afb62cbf7 else 0) else (if j < 12 then (if j = 6 then 0x23b76ffd3f4637c4f4f0f54b6517b850137 else 0) else (if j = 12 then 0x2a77cffd0a50b8048d13f053c53bc0480d4 else 0))) else (if j < 71 then (if j < 70 then (if j = 45 then 0x7dc162b74042b2f8cda63af1e497ff4f198 else 0) else (if j = 70 then 0x81001383383cf58829924df5a54f944c557 else 0)) else (if j < 80 then (if j = 71 then 0x68c012d78a5372b6e58e59f623c78f4699d else 0) else (if j = 80 then 0x67ab241fa3ab594cfff834f8413c22e37e else 0)))) else (if j < 118 then (if j < 105 then (if j < 100 then (if j = 83 then 0x837ffec105ee9184ed3deed20e75704e8de else 0) else (if j = 100 then 0x1a736245a2687553ffd95a94e40fff35b70 else 0)) else (if j < 111 then (if j = 105 then 0x7e3ffee5c5388e3ed908fc8c360105ee90c else 0) else (if j = 111 then 0x1774336dbf48f5f39bff8a16c2ffa53b71b else 0))) else (if j < 157 then (if j < 145 then (if j = 118 then 0x28b51ffd4a45b325a106d21215aff240d38 else 0) else (if j = 145 then 0x2cf3bff1494ab155a513c38d94dfff5199d else 0)) else (if j < 168 then (if j = 157 then 0x873e4ea10fffcff3b95cff8e6e595761ca9 else 0) else (if j = 168 then 0x8e3eff28d6ffd2b38554eb918e71b85f869 else 0))))) else (if j < 224 then (if j < 197 then (if j < 182 then (if j < 180 then (if j = 172 then 0xa3c05017725e75a88197267cb38fff6b50c else 0) else (if j = 180 then 0x803ffea93bf754c5b486cf11fe3a37454cb else 0)) else (if j < 184 then (if j = 182 then 0x8e7e9e9903ffd6b480cdd152bdae4761858 else 0) else (if j = 184 then 0x7f7ffe91783f54ce2d10de8956657ae2d52 else 0))) else (if j < 211 then (if j < 203 then (if j = 197 then 0x75bffed90d53559dad2dd20af4d9e9df56c else 0) else (if j = 203 then 0x12ad12bdb94334f4ffff8615f3df912f345 else 0)) else (if j < 222 then (if j = 211 then 0x72fffed9e539d44e1cb4f107a69d21df57d else 0) else (if j = 222 then 0x86bfff516745ce2e5936ddd0446961fa91f else 0)))) else (if j < 304 then (if j < 270 then (if j < 225 then (if j = 224 then 0x803e2f0913ffd0846d09e48ebe95ef520a7 else 0) else (if j = 225 then 0x16b5affd5a3cb885fcaef68bf637ab3894c else 0)) else (if j < 292 then (if j = 270 then 0x33b74ffd1957f294f124cd94246feb53d32 else 0) else (if j = 292 then 0x7e00124b555c34c6a9b362f8d4476355d1d else 0))) else (if j < 330 then (if j < 322 then (if j = 304 then 0x24b3dffd8d3131f6190bceca6627e846994 else 0) else (if j = 322 then 0x76001153924bf777619c51f923bfe34992f else 0)) else (if j < 364 then (if j = 330 then 0x7c3fff3d7241d08e9909e6096509bced120 else 0) else (if j = 364 then 0x7d7fff25ce3e533dd0c9db4d954925f117e else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 373 then (if j < 304 then (if j = 270 then 0x800014a5e6aa21169a938a5a8a613c80e58 else 0) else (if j < 364 then (if j = 304 then 0x8000160a9b719db949f0891eb945508ce1c else 0) else (if j = 364 then 0x8000158e009de4d87dba7fdca9c1e466e48 else 0))) else (if j < 397 then (if j < 385 then (if j = 373 then 0x800016b2dd57d9395e2e83de07bd7b89683 else 0) else (if j = 385 then 0x80001556847dd128fae0801ac6762891a47 else 0)) else (if j < 406 then (if j = 397 then 0x803ff2430f57e3acd593cc5b3b119d469a1 else 0) else (if j = 406 then 0x80001985b6ad861a5e3b9517695d729022d else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 77 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 77 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 77 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 77 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 77 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 77 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 77 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 77 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 77 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 77 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 77 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 77 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 77 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 77 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 77 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 77 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 77 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 77 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 77 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 77 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 77 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 77 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 77 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 77 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 77 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 77 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 77. -/
theorem checked : Rows 77 78 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row077

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
