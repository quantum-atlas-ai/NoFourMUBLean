import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row404
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j = 407 then 0x80001abe1464d3b8d63a97a565d11094677 else 0)

private theorem window0 : allNat 4 (fun d => checkPair 404 orth unbiased (404 + (0 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 404 pass both released edge tests. -/
theorem checked : Rows 404 405 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl
  · exact window0
end Row404

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
