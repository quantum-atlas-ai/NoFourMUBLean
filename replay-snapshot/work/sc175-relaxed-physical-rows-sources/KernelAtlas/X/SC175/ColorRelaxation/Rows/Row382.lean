import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row382
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j = 401 then 0x800013f0b3a46aea3a8441d07a2e4f996b4 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 382 orth unbiased (382 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 10 (fun d => checkPair 382 orth unbiased (382 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 382 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 382 383 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row382

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
