import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row367
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j = 406 then 0x8000196a0b81049b328292ac960d3e8e5f2 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 367 orth unbiased (367 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 367 orth unbiased (367 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 9 (fun d => checkPair 367 orth unbiased (367 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 367 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 367 368 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 9)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row367

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
