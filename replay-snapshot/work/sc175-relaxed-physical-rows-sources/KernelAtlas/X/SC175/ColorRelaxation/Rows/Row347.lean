import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row347
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j = 377 then 0x800015beb2749e289a04682755c62089e33 else 0) else (if j = 402 then 0x800013ae5ba24c0b7695741c07ee34905ff else 0))

private theorem window0 : allNat 16 (fun d => checkPair 347 orth unbiased (347 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 347 orth unbiased (347 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 347 orth unbiased (347 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 13 (fun d => checkPair 347 orth unbiased (347 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 347 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 347 348 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row347

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
