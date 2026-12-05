import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row368
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j = 406 then 0x800019be3563870aaeb29debf4e51196627 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 368 orth unbiased (368 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 368 orth unbiased (368 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 8 (fun d => checkPair 368 orth unbiased (368 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 368 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 368 369 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row368

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
