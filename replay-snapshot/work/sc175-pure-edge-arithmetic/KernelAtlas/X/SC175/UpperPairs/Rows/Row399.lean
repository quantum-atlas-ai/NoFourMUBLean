import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row399
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j = 400 then 0x8000131ea28be6ebf8fd566789225c82583 else 0)

private theorem window0 : allNat 9 (fun d => checkPair 399 orth unbiased (399 + (0 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 399 pass both released edge tests. -/
theorem checked : Rows 399 400 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 9)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl
  · exact window0
end Row399

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
