import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row077
private def orth (j : Nat) : Nat := (if j < 184 then (if j < 145 then (if j < 105 then (if j < 83 then (if j = 80 then 0x67ab241fa3ab594cfff834f8413c22e37e else 0) else (if j < 100 then (if j = 83 then 0x837ffec105ee9184ed3deed20e75704e8de else 0) else (if j = 100 then 0x1a736245a2687553ffd95a94e40fff35b70 else 0))) else (if j < 111 then (if j = 105 then 0x7e3ffee5c5388e3ed908fc8c360105ee90c else 0) else (if j < 118 then (if j = 111 then 0x1774336dbf48f5f39bff8a16c2ffa53b71b else 0) else (if j = 118 then 0x28b51ffd4a45b325a106d21215aff240d38 else 0)))) else (if j < 172 then (if j < 157 then (if j = 145 then 0x2cf3bff1494ab155a513c38d94dfff5199d else 0) else (if j < 168 then (if j = 157 then 0x873e4ea10fffcff3b95cff8e6e595761ca9 else 0) else (if j = 168 then 0x8e3eff28d6ffd2b38554eb918e71b85f869 else 0))) else (if j < 180 then (if j = 172 then 0xa3c05017725e75a88197267cb38fff6b50c else 0) else (if j < 182 then (if j = 180 then 0x803ffea93bf754c5b486cf11fe3a37454cb else 0) else (if j = 182 then 0x8e7e9e9903ffd6b480cdd152bdae4761858 else 0))))) else (if j < 225 then (if j < 211 then (if j < 197 then (if j = 184 then 0x7f7ffe91783f54ce2d10de8956657ae2d52 else 0) else (if j < 203 then (if j = 197 then 0x75bffed90d53559dad2dd20af4d9e9df56c else 0) else (if j = 203 then 0x12ad12bdb94334f4ffff8615f3df912f345 else 0))) else (if j < 222 then (if j = 211 then 0x72fffed9e539d44e1cb4f107a69d21df57d else 0) else (if j < 224 then (if j = 222 then 0x86bfff516745ce2e5936ddd0446961fa91f else 0) else (if j = 224 then 0x803e2f0913ffd0846d09e48ebe95ef520a7 else 0)))) else (if j < 304 then (if j < 270 then (if j = 225 then 0x16b5affd5a3cb885fcaef68bf637ab3894c else 0) else (if j < 292 then (if j = 270 then 0x33b74ffd1957f294f124cd94246feb53d32 else 0) else (if j = 292 then 0x7e00124b555c34c6a9b362f8d4476355d1d else 0))) else (if j < 330 then (if j < 322 then (if j = 304 then 0x24b3dffd8d3131f6190bceca6627e846994 else 0) else (if j = 322 then 0x76001153924bf777619c51f923bfe34992f else 0)) else (if j < 364 then (if j = 330 then 0x7c3fff3d7241d08e9909e6096509bced120 else 0) else (if j = 364 then 0x7d7fff25ce3e533dd0c9db4d954925f117e else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 373 then (if j < 304 then (if j = 270 then 0x800014a5e6aa21169a938a5a8a613c80e58 else 0) else (if j < 364 then (if j = 304 then 0x8000160a9b719db949f0891eb945508ce1c else 0) else (if j = 364 then 0x8000158e009de4d87dba7fdca9c1e466e48 else 0))) else (if j < 397 then (if j < 385 then (if j = 373 then 0x800016b2dd57d9395e2e83de07bd7b89683 else 0) else (if j = 385 then 0x80001556847dd128fae0801ac6762891a47 else 0)) else (if j < 406 then (if j = 397 then 0x803ff2430f57e3acd593cc5b3b119d469a1 else 0) else (if j = 406 then 0x80001985b6ad861a5e3b9517695d729022d else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 77 orth unbiased (77 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 11 (fun d => checkPair 77 orth unbiased (77 + (320 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 77 pass both released edge tests. -/
theorem checked : Rows 77 78 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
  · exact window160
  · exact window176
  · exact window192
  · exact window208
  · exact window224
  · exact window240
  · exact window256
  · exact window272
  · exact window288
  · exact window304
  · exact window320
end Row077

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
