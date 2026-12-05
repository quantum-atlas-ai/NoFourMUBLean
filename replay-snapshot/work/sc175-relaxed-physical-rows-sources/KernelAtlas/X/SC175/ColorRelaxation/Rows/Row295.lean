import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row295
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 342 then (if j = 326 then 0x80001b72958095f4ddf785e88b8ded53942 else 0) else (if j < 392 then (if j = 342 then 0x8000152a6af8a7a56c945ce77f3e675887d else 0) else (if j = 392 then 0x80001a45db63ddc63e9a78e35725c8971fc else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 295 orth unbiased (295 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 295 orth unbiased (295 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 295 orth unbiased (295 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 295 orth unbiased (295 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 295 orth unbiased (295 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 295 orth unbiased (295 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 295 orth unbiased (295 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 1 (fun d => checkPair 295 orth unbiased (295 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 295 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 295 296 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 1)] (by decide +kernel)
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
end Row295

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
