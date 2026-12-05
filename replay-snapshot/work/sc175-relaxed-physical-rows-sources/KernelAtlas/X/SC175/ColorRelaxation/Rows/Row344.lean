import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row344
private def orth (j : Nat) : Nat := (if j < 359 then (if j = 354 then 0xacc5f8615137b7637367401753cb624e3ff else 0) else (if j = 359 then 0x1af8969d40e8521ffc5827929f20c9f55d4 else 0))
private def unbiased (_ : Nat) : Nat := 0

private theorem window0 : allNat 16 (fun d => checkPair 344 orth unbiased (344 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 344 orth unbiased (344 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 344 orth unbiased (344 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 344 orth unbiased (344 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 344 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 344 345 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row344

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
