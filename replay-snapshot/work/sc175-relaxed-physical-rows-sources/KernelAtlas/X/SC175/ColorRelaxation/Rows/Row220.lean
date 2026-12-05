import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row220
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 407 then (if j = 404 then 0x800017c1d0660bdcbabd7855256a6eaaa5b else 0) else (if j = 407 then 0x800013f15bb52ddd3caa3d0d2a3a89a7a85 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 220 orth unbiased (220 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 220 orth unbiased (220 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 220 orth unbiased (220 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 220 orth unbiased (220 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 220 orth unbiased (220 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 220 orth unbiased (220 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 220 orth unbiased (220 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 220 orth unbiased (220 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 220 orth unbiased (220 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 220 orth unbiased (220 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 220 orth unbiased (220 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 12 (fun d => checkPair 220 orth unbiased (220 + (176 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 220 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 220 221 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
  · exact window160
  · exact window176
end Row220

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
