import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row306
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j = 342 then 0x8000133da3b737584d2c2f18b9977497184 else 0) else (if j = 403 then 0x800192abffdf9e12cd451aa4c9bad8bf508 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 306 orth unbiased (306 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 306 orth unbiased (306 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 306 orth unbiased (306 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 306 orth unbiased (306 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 306 orth unbiased (306 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 306 orth unbiased (306 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 6 (fun d => checkPair 306 orth unbiased (306 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 306 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 306 307 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
end Row306

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
