import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row341
private def orth (j : Nat) : Nat := (if j < 362 then (if j < 347 then (if j = 343 then 0xa881b613573fbee249a7373ff2db7969d4e else 0) else (if j = 347 then 0x76fff4ad1dc68cde8e2f5d0f3dd581ee8ea else 0)) else (if j < 376 then (if j = 362 then 0x7d0136bf8a52bcf0bd7e52fd42cfff558d8 else 0) else (if j < 399 then (if j = 376 then 0xdb3a33ebe94f4ebfdcfe473de400f6ffd11 else 0) else (if j = 399 then 0xcbf6e4c33455cfdffd49477eb4d16fd210d else 0))))
private def unbiased (j : Nat) : Nat := (if j = 365 then 0x8000180d7e55683a760b9dd6473668a914c else 0)

private theorem window0 : allNat 16 (fun d => checkPair 341 orth unbiased (341 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 341 orth unbiased (341 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 341 orth unbiased (341 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 341 orth unbiased (341 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 3 (fun d => checkPair 341 orth unbiased (341 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 341 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 341 342 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row341

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
