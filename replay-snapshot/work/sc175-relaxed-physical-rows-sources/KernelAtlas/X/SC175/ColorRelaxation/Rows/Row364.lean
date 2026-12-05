import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row364
private def orth (j : Nat) : Nat := (if j < 384 then (if j = 371 then 0x3536d5274c4d4f4ffd434dbf84117dcc120 else 0) else (if j = 384 then 0x73fff5d8bfe7919f4d42321dfef91ce38f1 else 0))
private def unbiased (_ : Nat) : Nat := 0

private theorem window0 : allNat 16 (fun d => checkPair 364 orth unbiased (364 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 364 orth unbiased (364 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 12 (fun d => checkPair 364 orth unbiased (364 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 364 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 364 365 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row364

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
