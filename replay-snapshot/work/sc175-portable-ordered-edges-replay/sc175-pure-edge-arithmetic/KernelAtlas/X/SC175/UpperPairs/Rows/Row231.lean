import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row231
private def orth (j : Nat) : Nat := (if j < 312 then (if j < 291 then (if j < 263 then (if j = 261 then 0x23b825a0f4ffd264536b47d68e54f1463db else 0) else (if j = 263 then 0x1a31560ce8ea560377b03d54affcd85e771 else 0)) else (if j < 292 then (if j = 291 then 0x1c7136c8d1fb14e3ff44345a7cf4ff533ff else 0) else (if j = 292 then 0x126fe46bed2117f647662d3b05b92143bff else 0))) else (if j < 364 then (if j < 322 then (if j = 312 then 0x207ab4c102ffd133fbbe434f8f952446bd8 else 0) else (if j = 322 then 0x2f43427ff1c98f527ae2dbe56e4b6427ec else 0)) else (if j < 381 then (if j = 364 then 0x7afe24ed20ea916ffce64f8b0e68dde5e04 else 0) else (if j = 381 then 0xe377584e6ffd382d7cd2c912facfe583f3 else 0))))
private def unbiased (j : Nat) : Nat := (if j < 374 then (if j < 322 then (if j = 261 then 0x800016127158e1dae9d163a907ddbab2169 else 0) else (if j < 354 then (if j = 322 then 0x80001705b49563d8a9cf76a158d9c6a7177 else 0) else (if j = 354 then 0x80001701f373dbb842b45f66869dbe9366a else 0))) else (if j < 395 then (if j < 375 then (if j = 374 then 0x800019c6118d98094d7485e52959619a178 else 0) else (if j = 375 then 0x800017a9407f63e6f2df716978d1718edc4 else 0)) else (if j < 402 then (if j = 395 then 0x800016e998a95e985a0b6d260ab153a7550 else 0) else (if j = 402 then 0x803ff435f5f5d8b8099a44e83e8cbabf511 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 231 orth unbiased (231 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 231 orth unbiased (231 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 231 orth unbiased (231 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 231 orth unbiased (231 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 231 orth unbiased (231 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 231 orth unbiased (231 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 231 orth unbiased (231 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 231 orth unbiased (231 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 231 orth unbiased (231 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 231 orth unbiased (231 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 231 orth unbiased (231 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 1 (fun d => checkPair 231 orth unbiased (231 + (176 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 231 pass both released edge tests. -/
theorem checked : Rows 231 232 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row231

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
