import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row122
private def orth (j : Nat) : Nat := (if j < 229 then (if j < 162 then (if j < 144 then (if j < 136 then (if j = 128 then 0x4b401d9ce1f40a26c594fd4d8cf1c55a8c8 else 0) else (if j = 136 then 0xe8b3b5ebc2357ff434e3707835a7af0618d else 0)) else (if j < 147 then (if j = 144 then 0xfa6b34b3c62c7ff690ba3fbd7517ed21175 else 0) else (if j < 150 then (if j = 147 then 0x6fc01cb95df90c3790e8cc0c7d127851509 else 0) else (if j = 150 then 0x5c863c157344fff5a50dfa90e57b2844d6e else 0)))) else (if j < 190 then (if j < 163 then (if j = 162 then 0xf070949bcd3d7ff4a4f06b3c0447cd1d541 else 0) else (if j < 169 then (if j = 163 then 0x64c4abe53050fff4ad6bf4d53497305612c else 0) else (if j = 169 then 0x6600760cf925bfe3c7ff9096c053bf47761 else 0))) else (if j < 204 then (if j = 190 then 0x1a34fd3a065e477e6922ffd245dd1ae0cc9 else 0) else (if j < 208 then (if j = 204 then 0x6100155d5129bf4443ae7a8fd2e77e50ba0 else 0) else (if j = 208 then 0xf0ad0607a21e7ff61cde59b5d6efc707d9c else 0))))) else (if j < 302 then (if j < 245 then (if j < 235 then (if j = 229 then 0x45c2cd7944e704e621ecefcc0ffd2c3717b else 0) else (if j = 235 then 0x894094a0e85b3f3313cd4ed5423fff4bfb3 else 0)) else (if j < 287 then (if j = 245 then 0x5bc32d617f363ff43544eb0eb48f9f50166 else 0) else (if j < 289 then (if j = 287 then 0x6f042c516b39fff4e961f7928637334312e else 0) else (if j = 289 then 0x23f80df9c569804e4581eb98e2ed4dffcbd else 0)))) else (if j < 339 then (if j < 333 then (if j = 302 then 0x56001d498bf78426e54adf488f85bf3d964 else 0) else (if j < 336 then (if j = 333 then 0x5f099ba95a4e3e74e963ffd4059aca5952c else 0) else (if j = 336 then 0x6f420d598828fff4ed46ee4f25c38f3f15a else 0))) else (if j < 366 then (if j = 339 then 0x56c17e291cffc7b5b573f24a9e41ce558da else 0) else (if j < 384 then (if j = 366 then 0x7d8014ecfb547ed3aba25594133b91507c9 else 0) else (if j = 384 then 0x8700158cc65aff42abcd55d9e107e55a77d else 0))))))
private def unbiased (j : Nat) : Nat := (if j = 339 then 0x800017ce686c9ea70a4655a446a6667e65e else 0)

private theorem window0 : allNat 16 (fun d => checkPair 122 orth unbiased (122 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 122 orth unbiased (122 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 122 orth unbiased (122 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 122 orth unbiased (122 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 122 orth unbiased (122 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 122 orth unbiased (122 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 122 orth unbiased (122 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 122 orth unbiased (122 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 122 orth unbiased (122 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 122 orth unbiased (122 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 122 orth unbiased (122 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 122 orth unbiased (122 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 122 orth unbiased (122 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 122 orth unbiased (122 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 122 orth unbiased (122 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 122 orth unbiased (122 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 122 orth unbiased (122 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 14 (fun d => checkPair 122 orth unbiased (122 + (272 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 122 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 122 123 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row122

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
