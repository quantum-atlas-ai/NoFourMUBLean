import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row167
private def orth (j : Nat) : Nat := (if j < 403 then (if j = 232 then 0x70fe0331b6e0f64678fa70001d9bb42c674 else 0) else (if j = 403 then 0x56db5727c9bbd310064cc26d8829ed3a93f else 0))
private def unbiased (j : Nat) : Nat := (if j < 400 then (if j < 393 then (if j = 391 then 0x803ffda228387ff384afcbce73cf38719f8 else 0) else (if j = 393 then 0x803ffc9e08abe685406b5108fdbb298617f else 0)) else (if j < 405 then (if j = 400 then 0x803ffb5219667966c035d7cb738f4e6c608 else 0) else (if j < 407 then (if j = 405 then 0x800388305b7c9bb7b7ff91504496c49aa64 else 0) else (if j = 407 then 0x800366c683a8618c48016f96f76a0c9b282 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 167 orth unbiased (167 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 167 orth unbiased (167 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 167 orth unbiased (167 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 167 orth unbiased (167 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 167 orth unbiased (167 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 167 orth unbiased (167 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 167 orth unbiased (167 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 167 orth unbiased (167 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 167 orth unbiased (167 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 167 orth unbiased (167 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 167 orth unbiased (167 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 167 orth unbiased (167 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 167 orth unbiased (167 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 167 orth unbiased (167 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 167 orth unbiased (167 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 1 (fun d => checkPair 167 orth unbiased (167 + (240 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 167 pass both released edge tests. -/
theorem checked : Rows 167 168 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row167

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
