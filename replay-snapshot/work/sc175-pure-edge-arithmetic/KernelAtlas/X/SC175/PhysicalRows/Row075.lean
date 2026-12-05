import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row075

private def orth (j : Nat) : Nat := (if j < 193 then (if j < 80 then (if j < 57 then (if j < 45 then (if j < 7 then (if j = 4 then 0xe83fffb4a7edcc23a20bfd523f65235e474 else 0) else (if j = 7 then 0xc8f5bd4d0b56fd244d62ffd3e47f2d5d902 else 0)) else (if j < 46 then (if j = 45 then 0x9780fd7971644b6f4d17ffd134e16ce04ca else 0) else (if j = 46 then 0xbd7e1e607a61bff35d93fd5661c3a56a8e6 else 0))) else (if j < 70 then (if j < 62 then (if j = 57 then 0x737ff3f8fa7eb8b4277a4d1bb2b7ba4e772 else 0) else (if j = 62 then 0x77bff3f51f7cb9f433464b15e3eb6c593ac else 0)) else (if j < 71 then (if j = 70 then 0xab02cd9d2c5b0bdffd45e84f956dcfe9098 else 0) else (if j < 72 then (if j = 71 then 0x9a001e051e698b7f4532e251c379fce9cdb else 0) else (if j = 72 then 0x80fe5383ff417894c1636af6d377ee31558 else 0))))) else (if j < 111 then (if j < 100 then (if j < 94 then (if j = 80 then 0xecb90e9551e444356ddcffccbf151c4d91f else 0) else (if j = 94 then 0x7efed483ff4b36a2f98d8e73b35f992b56e else 0)) else (if j < 104 then (if j = 100 then 0xc7fc0d7cddc24c34eebdffd52dd8746313a else 0) else (if j = 104 then 0x737ff383d64df93421786f7bd3978545508 else 0))) else (if j < 151 then (if j < 141 then (if j = 111 then 0xdb7c2e094fd2c2d4ae8cfecf4ffc4b4bd98 else 0) else (if j = 141 then 0xbffb2ed4ef56f7b3c595cc5692c3ff6352a else 0)) else (if j < 172 then (if j = 151 then 0x843ff427dd367984a18179b7248ba12fd26 else 0) else (if j < 178 then (if j = 172 then 0xc2045d611665503ffcfaeccb160e13cc0d7 else 0) else (if j = 178 then 0xd6bcffa4cb4c7ed3ad43f995b3f7ff448b1 else 0)))))) else (if j < 291 then (if j < 265 then (if j < 261 then (if j < 236 then (if j = 193 then 0x777ff4293ca876c2f2f1221aa43bf063344 else 0) else (if j = 236 then 0xdd391f65293afc63cd5ae690641bff4f91d else 0)) else (if j < 263 then (if j = 261 then 0x85fff37d506179053f6d60d603eb9045f7d else 0) else (if j = 263 then 0x6cbff5210c88b8d31b36495b42ab8168f59 else 0))) else (if j < 268 then (if j < 267 then (if j = 265 then 0xd8767dc91fd989d50e2affd08d9d0b628fe else 0) else (if j = 267 then 0xc0bb5d64dd5a7dd3a99affd6c40f3f64cc0 else 0)) else (if j < 271 then (if j = 268 then 0x7efff443ed5077d235b9a035c3af6433907 else 0) else (if j < 288 then (if j = 271 then 0x75fe726fff4abab4a1695d7ce34fd3484f6 else 0) else (if j = 288 then 0x88401dbd3665472f9171f65563c178f4499 else 0))))) else (if j < 321 then (if j < 297 then (if j < 292 then (if j = 291 then 0x7e3ff255179277b5034f20974577d2493b7 else 0) else (if j = 292 then 0xb8822cecb96d4edffd6cd14ed51a67df8a4 else 0)) else (if j < 312 then (if j = 297 then 0x75fed31bff4ff973c9727b3832d7ca38131 else 0) else (if j = 312 then 0x7ffff4f56a597834ff32711553b72f5cb5a else 0))) else (if j < 353 then (if j < 322 then (if j = 321 then 0xda7b7e952145be13dd4dffd1c52f9149ce2 else 0) else (if j = 322 then 0xa1801cd93a640edf3945dd50957dcae2ccf else 0)) else (if j < 354 then (if j = 353 then 0xd2bc4e9cf64f3ff32161ff9022f7b85dd14 else 0) else (if j < 359 then (if j = 354 then 0xc43fff64b1523e12d598f39752d7ea5f8a0 else 0) else (if j = 359 then 0x833ff40bf63736e5756161b4b42beb2859a else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 326 then (if j = 321 then 0x800017569368d24b1e0a5fa936b1e1a55cd else 0) else (if j < 327 then (if j = 326 then 0x80001a6acb53192781dd6f2a550e4fa2983 else 0) else (if j = 327 then 0x803eaa019b83155d7528392053e25bffdc5 else 0))) else (if j < 403 then (if j = 386 then 0x803ff768becd942c31e473b0860aef71cf2 else 0) else (if j < 407 then (if j = 403 then 0x803ff5f7abc70703ae619ceef27a64c049b else 0) else (if j = 407 then 0x803d883abfd0d1cb4c01751b758a91666e9 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 75 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 75 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 75 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 75 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 75 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 75 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 75 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 75 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 75 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 75 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 75 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 75 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 75 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 75 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 75 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 75 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 75 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 75 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 75 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 75 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 75 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 75 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 75 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 75 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 75 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 75 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 75. -/
theorem checked : Rows 75 76 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row075

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
