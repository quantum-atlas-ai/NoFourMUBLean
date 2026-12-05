import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row365
private def orth (j : Nat) : Nat := (if j = 387 then 0x6780a5e0fc3b7ff39bbb301554c3d73f3e9 else 0)
private def unbiased (_ : Nat) : Nat := 0

private theorem window0 : allNat 16 (fun d => checkPair 365 orth unbiased (365 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 365 orth unbiased (365 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 11 (fun d => checkPair 365 orth unbiased (365 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 365 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 365 366 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row365

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
