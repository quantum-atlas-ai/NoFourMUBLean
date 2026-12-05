import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row231

private def orth (j : Nat) : Nat := (if j < 184 then (if j < 71 then (if j < 57 then (if j < 45 then (if j = 7 then 0x873ffd4d32eca16438a5f9932e7548508c1 else 0) else (if j < 46 then (if j = 45 then 0x670361bff311d827f4024f789cd0c45362 else 0) else (if j = 46 then 0x743efcd4eedf26949cd0dc553ffd0865c9e else 0))) else (if j < 62 then (if j = 57 then 0x1133c658a4fad3f3afb13b98bffc9a503ad else 0) else (if j < 70 then (if j = 62 then 0x1b348590f0fe13d3a78d3a53eea8f94dfff else 0) else (if j = 70 then 0xeec949bff2f5834a7732c78887d2f3af8e else 0)))) else (if j < 158 then (if j < 105 then (if j = 71 then 0xf75f49fff2a97c5875325bc16494e3f7cc else 0) else (if j < 141 then (if j = 105 then 0x79bff614c1e7537f91033e8eadc4fce7213 else 0) else (if j = 141 then 0x6ffffce0f2dda014c52ec8d68f54ab74124 else 0))) else (if j < 172 then (if j = 158 then 0x974019156827f1748f7a551353e3944ebb2 else 0) else (if j < 178 then (if j = 172 then 0x4ec2687ff0eda5437731bbea694cf593cf else 0) else (if j = 178 then 0x763ffbf8eee6a114a142dbda0dc50e5e0fb else 0))))) else (if j < 291 then (if j < 222 then (if j < 193 then (if j = 184 then 0x823e953d0fe110fffd105b8adedce9de5cc else 0) else (if j < 197 then (if j = 193 then 0x6f33694adffd7c20fb02798df6c8b64fdc else 0) else (if j = 197 then 0x79fbd5a558db8fff94ed568c8ffd06d4588 else 0))) else (if j < 261 then (if j = 222 then 0x7bfe85593feb50affcb640cfafa0edf116a else 0) else (if j < 263 then (if j = 261 then 0x23b825a0f4ffd264536b47d68e54f1463db else 0) else (if j = 263 then 0x1a31560ce8ea560377b03d54affcd85e771 else 0)))) else (if j < 322 then (if j < 292 then (if j = 291 then 0x1c7136c8d1fb14e3ff44345a7cf4ff533ff else 0) else (if j < 312 then (if j = 292 then 0x126fe46bed2117f647662d3b05b92143bff else 0) else (if j = 312 then 0x207ab4c102ffd133fbbe434f8f952446bd8 else 0))) else (if j < 364 then (if j = 322 then 0x2f43427ff1c98f527ae2dbe56e4b6427ec else 0) else (if j < 381 then (if j = 364 then 0x7afe24ed20ea916ffce64f8b0e68dde5e04 else 0) else (if j = 381 then 0xe377584e6ffd382d7cd2c912facfe583f3 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 374 then (if j < 322 then (if j < 261 then (if j = 31 then 0x800013f1ffb713e862d2446ef89910bb5dc else 0) else (if j = 261 then 0x800016127158e1dae9d163a907ddbab2169 else 0)) else (if j < 354 then (if j = 322 then 0x80001705b49563d8a9cf76a158d9c6a7177 else 0) else (if j = 354 then 0x80001701f373dbb842b45f66869dbe9366a else 0))) else (if j < 395 then (if j < 375 then (if j = 374 then 0x800019c6118d98094d7485e52959619a178 else 0) else (if j = 375 then 0x800017a9407f63e6f2df716978d1718edc4 else 0)) else (if j < 402 then (if j = 395 then 0x800016e998a95e985a0b6d260ab153a7550 else 0) else (if j = 402 then 0x803ff435f5f5d8b8099a44e83e8cbabf511 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 231 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 231 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 231 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 231 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 231 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 231 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 231 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 231 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 231 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 231 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 231 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 231 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 231 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 231 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 231 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 231 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 231 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 231 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 231 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 231 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 231 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 231 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 231 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 231 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 231 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 231 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 231. -/
theorem checked : Rows 231 232 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row231

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
