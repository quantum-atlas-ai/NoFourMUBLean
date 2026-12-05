import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row398
private def orth (j : Nat) : Nat := (if j = 401 then 0x62688b282e67bd45e61ecea782be41d7401 else 0)
private def unbiased (j : Nat) : Nat := (if j = 400 then 0x80303379517be82d99fab7dd95e518ffcb7 else 0)

private theorem window0 : allNat 10 (fun d => checkPair 398 orth unbiased (398 + (0 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 398 pass both released edge tests. -/
theorem checked : Rows 398 399 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl
  · exact window0
end Row398

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
