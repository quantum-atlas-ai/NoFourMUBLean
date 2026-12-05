import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row342
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j = 398 then 0x80001a26c3a4e3d71c1e93256a4edc408ed else 0)

private theorem window0 : allNat 16 (fun d => checkPair 342 orth unbiased (342 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 342 orth unbiased (342 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 342 orth unbiased (342 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 342 orth unbiased (342 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 2 (fun d => checkPair 342 orth unbiased (342 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 342 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 342 343 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 2)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row342

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
