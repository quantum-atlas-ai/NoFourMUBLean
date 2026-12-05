import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row361
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j = 392 then 0x803ff9ea5140e703fac43d1a2a15d8b862c else 0)

private theorem window0 : allNat 16 (fun d => checkPair 361 orth unbiased (361 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 361 orth unbiased (361 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 15 (fun d => checkPair 361 orth unbiased (361 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 361 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 361 362 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 15)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row361

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
