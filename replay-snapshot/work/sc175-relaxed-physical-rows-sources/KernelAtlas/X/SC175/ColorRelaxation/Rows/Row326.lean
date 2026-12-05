import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row326
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j = 407 then 0x800019febb891ad9b08997a2f8e58a67214 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 326 orth unbiased (326 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 326 orth unbiased (326 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 326 orth unbiased (326 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 326 orth unbiased (326 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 326 orth unbiased (326 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 2 (fun d => checkPair 326 orth unbiased (326 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 326 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 326 327 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 2)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row326

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
