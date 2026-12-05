import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row119
private def orth (j : Nat) : Nat := (if j < 385 then (if j = 216 then 0x3b875df74d820fd3515cd6f9830a976d001 else 0) else (if j = 385 then 0x61e9f5bb0a7bc018eb5eb4200338fb94716 else 0))
private def unbiased (j : Nat) : Nat := (if j < 405 then (if j < 392 then (if j = 391 then 0x803e7d5121047ff6d1c7d61f971f2042cbd else 0) else (if j = 392 then 0x803e0f10481ce4cbfe375795b5a999ffe45 else 0)) else (if j < 406 then (if j = 405 then 0x800016ad5eb416c453a785df77e679755ab else 0) else (if j < 407 then (if j = 406 then 0x8031671986bd801d2a735ddaf806bfb793d else 0) else (if j = 407 then 0x8000183ef5b6579a6012865d48457a73abb else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 119 orth unbiased (119 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 1 (fun d => checkPair 119 orth unbiased (119 + (288 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 119 pass both released edge tests. -/
theorem checked : Rows 119 120 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row119

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
