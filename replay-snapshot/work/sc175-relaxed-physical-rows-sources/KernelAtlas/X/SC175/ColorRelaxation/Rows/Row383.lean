import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row383
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j = 403 then 0x800015cac2a1df15f5d6556337a20ab01c6 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 383 orth unbiased (383 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 9 (fun d => checkPair 383 orth unbiased (383 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 383 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 383 384 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 9)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row383

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
