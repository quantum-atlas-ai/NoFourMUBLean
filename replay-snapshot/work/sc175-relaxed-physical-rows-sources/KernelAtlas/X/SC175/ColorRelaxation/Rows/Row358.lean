import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row358
private def orth (j : Nat) : Nat := (if j = 364 then 0x8b3ffe39615c4defc0d2eacda47985eb52a else 0)
private def unbiased (j : Nat) : Nat := (if j = 385 then 0x8000184a0a7157c8a67a759d85b2499c22d else 0)

private theorem window0 : allNat 16 (fun d => checkPair 358 orth unbiased (358 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 358 orth unbiased (358 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 358 orth unbiased (358 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 2 (fun d => checkPair 358 orth unbiased (358 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 358 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 358 359 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 2)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row358

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
