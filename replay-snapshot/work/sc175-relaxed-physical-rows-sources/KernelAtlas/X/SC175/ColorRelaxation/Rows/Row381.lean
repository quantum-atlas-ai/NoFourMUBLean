import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row381
private def orth (j : Nat) : Nat := (if j = 384 then 0xc5fbb5188ae9d80507c83e95cffce75af59 else 0)
private def unbiased (_ : Nat) : Nat := 0

private theorem window0 : allNat 16 (fun d => checkPair 381 orth unbiased (381 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 11 (fun d => checkPair 381 orth unbiased (381 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 381 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 381 382 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row381

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
