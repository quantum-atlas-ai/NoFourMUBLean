import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row369
private def orth (j : Nat) : Nat := (if j = 372 then 0xd079b4ad05dfd5a3e3ff40d76ea4ed4b3c5 else 0)
private def unbiased (j : Nat) : Nat := (if j = 376 then 0x803ff57e0a975d9ce927336a06a10a9e768 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 369 orth unbiased (369 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 369 orth unbiased (369 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 7 (fun d => checkPair 369 orth unbiased (369 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 369 pass both released edge tests. -/
theorem checked : Rows 369 370 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 7)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row369

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
