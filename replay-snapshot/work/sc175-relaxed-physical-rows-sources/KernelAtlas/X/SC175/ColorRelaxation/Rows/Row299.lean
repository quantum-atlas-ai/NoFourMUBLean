import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row299
private def orth (j : Nat) : Nat := (if j < 364 then (if j < 330 then (if j = 304 then 0x8a3db70351463b4209a0417ff36b6060d3f else 0) else (if j = 330 then 0xdef40527725c8bbffd18477e03f984e20f8 else 0)) else (if j < 374 then (if j = 364 then 0xd9b4a467705c8eeffd19503e839d29e4d35 else 0) else (if j = 374 then 0xf7ac0f38e846937ff8fbffd8e3ecdbed4e8 else 0)))
private def unbiased (_ : Nat) : Nat := 0

private theorem window0 : allNat 16 (fun d => checkPair 299 orth unbiased (299 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 299 orth unbiased (299 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 299 orth unbiased (299 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 299 orth unbiased (299 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 299 orth unbiased (299 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 299 orth unbiased (299 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 13 (fun d => checkPair 299 orth unbiased (299 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 299 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 299 300 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 13)] (by decide +kernel)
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
end Row299

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
