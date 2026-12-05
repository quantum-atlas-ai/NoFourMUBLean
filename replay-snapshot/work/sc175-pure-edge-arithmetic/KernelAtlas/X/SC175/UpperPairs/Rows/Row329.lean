import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row329
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 393 then (if j = 368 then 0x803ffca8a427b1ca01f8d919e3f7375b95c else 0) else (if j < 403 then (if j = 393 then 0x800017bcbf8637a7f5c24ed4091639946b6 else 0) else (if j = 403 then 0x800013ff8ac39df3c9983be3f83a7abb95d else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 329 orth unbiased (329 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 329 orth unbiased (329 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 329 orth unbiased (329 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 329 orth unbiased (329 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 15 (fun d => checkPair 329 orth unbiased (329 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 329 pass both released edge tests. -/
theorem checked : Rows 329 330 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 15)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row329

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
