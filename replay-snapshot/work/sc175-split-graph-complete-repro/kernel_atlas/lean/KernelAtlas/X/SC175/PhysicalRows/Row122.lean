import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row122

private def orth (j : Nat) : Nat := (if j < 163 then (if j < 84 then (if j < 25 then (if j < 14 then (if j = 0 then 0x5e001cd542e40b66f585da0e8e05d04a537 else 0) else (if j < 16 then (if j = 14 then 0x6a0075b11a3c3ff313c87654f12fb45a771 else 0) else (if j = 16 then 0x14fc9e99a763c33f6d16ffcf94317ff6ca2 else 0))) else (if j < 58 then (if j < 31 then (if j = 25 then 0x78018d85323f7ff4ad46ea937443c741145 else 0) else (if j = 31 then 0xdeb66603ba3d7ff2cd208ef9d5836d0b52f else 0)) else (if j < 78 then (if j = 58 then 0x6e8014692c377fe41bd96d5062dbc8413c3 else 0) else (if j = 78 then 0xe833457b8f39fff4ad02643c55c76a2453f else 0)))) else (if j < 144 then (if j < 128 then (if j < 99 then (if j = 84 then 0x4007dd452ce8862681deffcd0de9554a13b else 0) else (if j = 99 then 0xf3ef93d3a63ebff5292248bde46bee3bd09 else 0)) else (if j < 136 then (if j = 128 then 0x4b401d9ce1f40a26c594fd4d8cf1c55a8c8 else 0) else (if j = 136 then 0xe8b3b5ebc2357ff434e3707835a7af0618d else 0))) else (if j < 150 then (if j < 147 then (if j = 144 then 0xfa6b34b3c62c7ff690ba3fbd7517ed21175 else 0) else (if j = 147 then 0x6fc01cb95df90c3790e8cc0c7d127851509 else 0)) else (if j < 162 then (if j = 150 then 0x5c863c157344fff5a50dfa90e57b2844d6e else 0) else (if j = 162 then 0xf070949bcd3d7ff4a4f06b3c0447cd1d541 else 0))))) else (if j < 287 then (if j < 208 then (if j < 190 then (if j < 169 then (if j = 163 then 0x64c4abe53050fff4ad6bf4d53497305612c else 0) else (if j = 169 then 0x6600760cf925bfe3c7ff9096c053bf47761 else 0)) else (if j < 204 then (if j = 190 then 0x1a34fd3a065e477e6922ffd245dd1ae0cc9 else 0) else (if j = 204 then 0x6100155d5129bf4443ae7a8fd2e77e50ba0 else 0))) else (if j < 235 then (if j < 229 then (if j = 208 then 0xf0ad0607a21e7ff61cde59b5d6efc707d9c else 0) else (if j = 229 then 0x45c2cd7944e704e621ecefcc0ffd2c3717b else 0)) else (if j < 245 then (if j = 235 then 0x894094a0e85b3f3313cd4ed5423fff4bfb3 else 0) else (if j = 245 then 0x5bc32d617f363ff43544eb0eb48f9f50166 else 0)))) else (if j < 336 then (if j < 302 then (if j < 289 then (if j = 287 then 0x6f042c516b39fff4e961f7928637334312e else 0) else (if j = 289 then 0x23f80df9c569804e4581eb98e2ed4dffcbd else 0)) else (if j < 333 then (if j = 302 then 0x56001d498bf78426e54adf488f85bf3d964 else 0) else (if j = 333 then 0x5f099ba95a4e3e74e963ffd4059aca5952c else 0))) else (if j < 366 then (if j < 339 then (if j = 336 then 0x6f420d598828fff4ed46ee4f25c38f3f15a else 0) else (if j = 339 then 0x56c17e291cffc7b5b573f24a9e41ce558da else 0)) else (if j < 384 then (if j = 366 then 0x7d8014ecfb547ed3aba25594133b91507c9 else 0) else (if j = 384 then 0x8700158cc65aff42abcd55d9e107e55a77d else 0))))))
private def unbiased (j : Nat) : Nat := (if j = 339 then 0x800017ce686c9ea70a4655a446a6667e65e else 0)

private theorem window0 : allNat 16 (fun d => checkPair 122 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 122 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 122 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 122 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 122 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 122 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 122 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 122 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 122 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 122 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 122 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 122 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 122 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 122 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 122 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 122 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 122 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 122 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 122 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 122 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 122 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 122 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 122 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 122 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 122 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 122 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 122. -/
theorem checked : Rows 122 123 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row122

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
