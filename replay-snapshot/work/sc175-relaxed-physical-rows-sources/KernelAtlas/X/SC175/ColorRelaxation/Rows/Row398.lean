import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row398
private def orth (_ : Nat) : Nat := 0
private def unbiased (_ : Nat) : Nat := 0

private theorem window0 : allNat 10 (fun d => checkPair 398 orth unbiased (398 + (0 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 398 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 398 399 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl
  · exact window0
end Row398

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
