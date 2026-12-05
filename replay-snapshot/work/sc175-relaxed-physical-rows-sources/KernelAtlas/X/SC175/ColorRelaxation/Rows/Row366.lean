import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row366
private def orth (_ : Nat) : Nat := 0
private def unbiased (_ : Nat) : Nat := 0

private theorem window0 : allNat 16 (fun d => checkPair 366 orth unbiased (366 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 366 orth unbiased (366 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 10 (fun d => checkPair 366 orth unbiased (366 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 366 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 366 367 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row366

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
