import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row378
private def orth (_ : Nat) : Nat := 0
private def unbiased (_ : Nat) : Nat := 0

private theorem window0 : allNat 16 (fun d => checkPair 378 orth unbiased (378 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 14 (fun d => checkPair 378 orth unbiased (378 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 378 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 378 379 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row378

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
