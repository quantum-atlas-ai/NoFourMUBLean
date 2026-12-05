import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row356
private def orth (j : Nat) : Nat := (if j = 361 then 0x658315dd1ff393c49b3a45d4cc555a4bfff else 0)
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j = 386 then 0x800018352da663f99d8984dd683204a0984 else 0) else (if j = 403 then 0x803ff9fbd558de21222147167b29f3bbdd1 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 356 orth unbiased (356 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 356 orth unbiased (356 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 356 orth unbiased (356 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 4 (fun d => checkPair 356 orth unbiased (356 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 356 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 356 357 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row356

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
