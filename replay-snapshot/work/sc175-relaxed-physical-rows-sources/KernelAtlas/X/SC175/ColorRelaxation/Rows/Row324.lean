import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row324
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j = 382 then 0x803ffbc55547b7f5b9afd8d96763133f51f else 0)

private theorem window0 : allNat 16 (fun d => checkPair 324 orth unbiased (324 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 324 orth unbiased (324 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 324 orth unbiased (324 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 324 orth unbiased (324 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 324 orth unbiased (324 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 4 (fun d => checkPair 324 orth unbiased (324 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 324 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 324 325 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row324

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
