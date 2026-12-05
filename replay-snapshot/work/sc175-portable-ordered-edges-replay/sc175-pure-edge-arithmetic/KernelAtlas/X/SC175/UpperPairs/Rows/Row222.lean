import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row222
private def orth (j : Nat) : Nat := (if j < 290 then (if j < 245 then (if j < 231 then (if j = 230 then 0xcf7d4c7394cdc4283ff29b883fd3f7e39d else 0) else (if j < 235 then (if j = 231 then 0x847e840cfafa0edf116a5593feb50affcb6 else 0) else (if j = 235 then 0x843e45858dffd2ae704c56699d4923cf85b else 0))) else (if j < 279 then (if j = 245 then 0x8000d8676451385061a24e3ff38f8e47d39 else 0) else (if j < 289 then (if j = 279 then 0x76bffdf57b480ffef52bdedec5c46bd5965 else 0) else (if j = 289 then 0x243685238d51d07fe8e34ab855110affd04 else 0)))) else (if j < 337 then (if j < 299 then (if j = 290 then 0x1935d44b3b6c9a522fd12c3ff4415259f87 else 0) else (if j < 325 then (if j = 299 then 0x18b4258f953895fffcc8403ab5f4aefd934 else 0) else (if j = 325 then 0x2cb505473052d2bffd0a53fcf494ecdad67 else 0))) else (if j < 371 then (if j < 358 then (if j = 337 then 0x677ffe11793d165fb8bdd81cb63808e5da7 else 0) else (if j = 358 then 0x70bdce19023d1dcea101e00e5660d6ffd2f else 0)) else (if j < 384 then (if j = 371 then 0x3632e5d6e856130fcd284d3ff4b96ab655d else 0) else (if j = 384 then 0x7abff5c14cff122f48543ce5ee6d16d6ca4 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 390 then (if j = 333 then 0x80001bf0fea012d8fa1c9113e9b953a2e32 else 0) else (if j < 398 then (if j = 390 then 0x800019e1bfc61df868b887560aa9cd8c5db else 0) else (if j = 398 then 0x803cb7b20e8e76b98001b0d6a88129a69f1 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 222 orth unbiased (222 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 222 orth unbiased (222 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 222 orth unbiased (222 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 222 orth unbiased (222 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 222 orth unbiased (222 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 222 orth unbiased (222 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 222 orth unbiased (222 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 222 orth unbiased (222 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 222 orth unbiased (222 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 222 orth unbiased (222 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 222 orth unbiased (222 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 10 (fun d => checkPair 222 orth unbiased (222 + (176 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 222 pass both released edge tests. -/
theorem checked : Rows 222 223 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 10)] (by decide +kernel)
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
end Row222

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
