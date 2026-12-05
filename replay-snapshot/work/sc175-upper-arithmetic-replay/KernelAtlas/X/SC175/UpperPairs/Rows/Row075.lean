import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row075
private def orth (j : Nat) : Nat := (if j < 265 then (if j < 151 then (if j < 104 then (if j < 94 then (if j = 80 then 0xecb90e9551e444356ddcffccbf151c4d91f else 0) else (if j < 100 then (if j = 94 then 0x7efed483ff4b36a2f98d8e73b35f992b56e else 0) else (if j = 100 then 0xc7fc0d7cddc24c34eebdffd52dd8746313a else 0))) else (if j < 111 then (if j = 104 then 0x737ff383d64df93421786f7bd3978545508 else 0) else (if j < 141 then (if j = 111 then 0xdb7c2e094fd2c2d4ae8cfecf4ffc4b4bd98 else 0) else (if j = 141 then 0xbffb2ed4ef56f7b3c595cc5692c3ff6352a else 0)))) else (if j < 193 then (if j < 172 then (if j = 151 then 0x843ff427dd367984a18179b7248ba12fd26 else 0) else (if j < 178 then (if j = 172 then 0xc2045d611665503ffcfaeccb160e13cc0d7 else 0) else (if j = 178 then 0xd6bcffa4cb4c7ed3ad43f995b3f7ff448b1 else 0))) else (if j < 261 then (if j < 236 then (if j = 193 then 0x777ff4293ca876c2f2f1221aa43bf063344 else 0) else (if j = 236 then 0xdd391f65293afc63cd5ae690641bff4f91d else 0)) else (if j < 263 then (if j = 261 then 0x85fff37d506179053f6d60d603eb9045f7d else 0) else (if j = 263 then 0x6cbff5210c88b8d31b36495b42ab8168f59 else 0))))) else (if j < 297 then (if j < 271 then (if j < 267 then (if j = 265 then 0xd8767dc91fd989d50e2affd08d9d0b628fe else 0) else (if j < 268 then (if j = 267 then 0xc0bb5d64dd5a7dd3a99affd6c40f3f64cc0 else 0) else (if j = 268 then 0x7efff443ed5077d235b9a035c3af6433907 else 0))) else (if j < 291 then (if j < 288 then (if j = 271 then 0x75fe726fff4abab4a1695d7ce34fd3484f6 else 0) else (if j = 288 then 0x88401dbd3665472f9171f65563c178f4499 else 0)) else (if j < 292 then (if j = 291 then 0x7e3ff255179277b5034f20974577d2493b7 else 0) else (if j = 292 then 0xb8822cecb96d4edffd6cd14ed51a67df8a4 else 0)))) else (if j < 322 then (if j < 312 then (if j = 297 then 0x75fed31bff4ff973c9727b3832d7ca38131 else 0) else (if j < 321 then (if j = 312 then 0x7ffff4f56a597834ff32711553b72f5cb5a else 0) else (if j = 321 then 0xda7b7e952145be13dd4dffd1c52f9149ce2 else 0))) else (if j < 354 then (if j < 353 then (if j = 322 then 0xa1801cd93a640edf3945dd50957dcae2ccf else 0) else (if j = 353 then 0xd2bc4e9cf64f3ff32161ff9022f7b85dd14 else 0)) else (if j < 359 then (if j = 354 then 0xc43fff64b1523e12d598f39752d7ea5f8a0 else 0) else (if j = 359 then 0x833ff40bf63736e5756161b4b42beb2859a else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 326 then (if j = 321 then 0x800017569368d24b1e0a5fa936b1e1a55cd else 0) else (if j < 327 then (if j = 326 then 0x80001a6acb53192781dd6f2a550e4fa2983 else 0) else (if j = 327 then 0x803eaa019b83155d7528392053e25bffdc5 else 0))) else (if j < 403 then (if j = 386 then 0x803ff768becd942c31e473b0860aef71cf2 else 0) else (if j < 407 then (if j = 403 then 0x803ff5f7abc70703ae619ceef27a64c049b else 0) else (if j = 407 then 0x803d883abfd0d1cb4c01751b758a91666e9 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 75 orth unbiased (75 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 13 (fun d => checkPair 75 orth unbiased (75 + (320 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 75 pass both released edge tests. -/
theorem checked : Rows 75 76 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 13)] (by decide +kernel)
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
end Row075

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
