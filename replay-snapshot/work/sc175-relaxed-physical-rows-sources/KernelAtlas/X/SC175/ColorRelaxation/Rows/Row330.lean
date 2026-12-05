import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row330
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 336 then (if j = 333 then 0x80001a5d5e9b96f7e635a29af8dd517f244 else 0) else (if j < 384 then (if j = 336 then 0x800017cdd5791c59ce1c8f5b69510493269 else 0) else (if j = 384 then 0x80001979c56ee53632439cdf96f57b76a81 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 330 orth unbiased (330 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 330 orth unbiased (330 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 330 orth unbiased (330 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 330 orth unbiased (330 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 14 (fun d => checkPair 330 orth unbiased (330 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 330 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 330 331 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row330

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
