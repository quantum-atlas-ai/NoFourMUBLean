import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row310
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j = 401 then 0x8007f20401b96d0b42f837cc2a0ea1aae90 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 310 orth unbiased (310 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 310 orth unbiased (310 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 310 orth unbiased (310 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 310 orth unbiased (310 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 310 orth unbiased (310 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 310 orth unbiased (310 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 2 (fun d => checkPair 310 orth unbiased (310 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 310 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 310 311 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 2)] (by decide +kernel)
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
end Row310

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
