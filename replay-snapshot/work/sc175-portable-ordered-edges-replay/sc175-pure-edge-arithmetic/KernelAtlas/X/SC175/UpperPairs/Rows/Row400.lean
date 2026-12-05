import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row400
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 407 then (if j = 404 then 0x80366899b2bb801c46272fde9b3a43b9163 else 0) else (if j = 407 then 0x800014bad7ca6459ec125e9f85ee1a8b6cb else 0))

private theorem window0 : allNat 8 (fun d => checkPair 400 orth unbiased (400 + (0 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 400 pass both released edge tests. -/
theorem checked : Rows 400 401 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl
  · exact window0
end Row400

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
