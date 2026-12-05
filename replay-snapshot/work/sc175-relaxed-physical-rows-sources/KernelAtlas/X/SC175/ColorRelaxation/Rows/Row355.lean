import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row355
private def orth (j : Nat) : Nat := (if j = 363 then 0xffeb5173f063b9242d89727eb15fdf4dcdf else 0)
private def unbiased (j : Nat) : Nat := (if j = 356 then 0x800018fe5e799849a1929de7c5e177aad73 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 355 orth unbiased (355 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 355 orth unbiased (355 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 355 orth unbiased (355 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 5 (fun d => checkPair 355 orth unbiased (355 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 355 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 355 356 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 5)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row355

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
