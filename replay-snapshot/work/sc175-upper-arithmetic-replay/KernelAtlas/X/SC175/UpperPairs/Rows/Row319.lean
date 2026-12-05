import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row319
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 397 then (if j < 379 then (if j = 332 then 0x803ffd099c977700bd26cf4d41932c94a0c else 0) else (if j = 379 then 0x803ffe36f42871c6a818c2cbc27f378da2d else 0)) else (if j < 405 then (if j = 397 then 0x8000131db38aa87e81354d91ca8e6a94e4e else 0) else (if j = 405 then 0x800014711ca61f068b9da19b0541f78a25c else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 319 orth unbiased (319 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 319 orth unbiased (319 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 319 orth unbiased (319 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 319 orth unbiased (319 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 319 orth unbiased (319 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 9 (fun d => checkPair 319 orth unbiased (319 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 319 pass both released edge tests. -/
theorem checked : Rows 319 320 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 9)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row319

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
