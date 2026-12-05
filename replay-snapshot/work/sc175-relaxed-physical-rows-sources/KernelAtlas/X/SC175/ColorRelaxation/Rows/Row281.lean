import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row281
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j = 403 then 0x80001547aabfda42c9b14b23378e63b458a else 0)

private theorem window0 : allNat 16 (fun d => checkPair 281 orth unbiased (281 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 281 orth unbiased (281 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 281 orth unbiased (281 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 281 orth unbiased (281 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 281 orth unbiased (281 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 281 orth unbiased (281 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 281 orth unbiased (281 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 15 (fun d => checkPair 281 orth unbiased (281 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 281 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 281 282 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 15)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
end Row281

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
