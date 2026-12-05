import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row327
private def orth (j : Nat) : Nat := (if j = 328 then 0x9e411f6ccfee5a1538aeffd01f150e36155 else 0)
private def unbiased (j : Nat) : Nat := (if j < 370 then (if j = 340 then 0x800017ea038f5ac74a49d8213946053316b else 0) else (if j = 370 then 0x8000188a19a1d735d655a52508a98a50626 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 327 orth unbiased (327 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 327 orth unbiased (327 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 327 orth unbiased (327 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 327 orth unbiased (327 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 327 orth unbiased (327 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 1 (fun d => checkPair 327 orth unbiased (327 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 327 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 327 328 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row327

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
