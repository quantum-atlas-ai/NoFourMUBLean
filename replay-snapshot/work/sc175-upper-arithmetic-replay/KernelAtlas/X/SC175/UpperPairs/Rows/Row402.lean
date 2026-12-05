import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row402
private def orth (j : Nat) : Nat := (if j = 406 then 0x6cc01a80c13e2b1d11b29b56b4423deed1e else 0)
private def unbiased (j : Nat) : Nat := (if j = 405 then 0x800316160da1684007657bb3d7bd176164a else 0)

private theorem window0 : allNat 6 (fun d => checkPair 402 orth unbiased (402 + (0 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 402 pass both released edge tests. -/
theorem checked : Rows 402 403 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl
  · exact window0
end Row402

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
