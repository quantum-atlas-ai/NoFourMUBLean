import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row333
private def orth (j : Nat) : Nat := (if j < 381 then (if j < 374 then (if j = 359 then 0x70001fdd9a420f3e80d3fc0d247144f1d17 else 0) else (if j = 374 then 0x7e401fdd11477b0504ebf41014bfe146904 else 0)) else (if j < 395 then (if j = 381 then 0x17b2dffcf8f99553d4d9f38e8ebe054fc57 else 0) else (if j = 395 then 0x89c41ffd0352b395a113d455a473e64ad27 else 0)))
private def unbiased (_ : Nat) : Nat := 0

private theorem window0 : allNat 16 (fun d => checkPair 333 orth unbiased (333 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 333 orth unbiased (333 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 333 orth unbiased (333 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 333 orth unbiased (333 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 11 (fun d => checkPair 333 orth unbiased (333 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 333 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 333 334 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row333

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
