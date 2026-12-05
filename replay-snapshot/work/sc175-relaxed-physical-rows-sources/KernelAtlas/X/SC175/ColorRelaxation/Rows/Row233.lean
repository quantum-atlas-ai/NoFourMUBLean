import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row233
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 397 then (if j < 306 then (if j = 234 then 0x8000156a30b828b7e1134c1667268dbf617 else 0) else (if j = 306 then 0x800012718c94f91a11702b93781f81b7db2 else 0)) else (if j < 398 then (if j = 397 then 0x800015b22c8ea51c00dd62d7671e2fa0289 else 0) else (if j = 398 then 0x80001a261879994af5277659f6fab78c9e0 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 233 orth unbiased (233 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 233 orth unbiased (233 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 233 orth unbiased (233 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 233 orth unbiased (233 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 233 orth unbiased (233 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 233 orth unbiased (233 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 233 orth unbiased (233 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 233 orth unbiased (233 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 233 orth unbiased (233 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 233 orth unbiased (233 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 15 (fun d => checkPair 233 orth unbiased (233 + (160 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 233 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 233 234 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 15)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row233

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
