import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row394
private def orth (j : Nat) : Nat := (if j = 398 then 0x653d9e12f85f876e3801eff4250011ac8fb else 0)
private def unbiased (j : Nat) : Nat := (if j < 400 then (if j = 395 then 0x803ff850bccc0f7c4df54e33db5904b50dc else 0) else (if j < 407 then (if j = 400 then 0x803e147989497ffad580485dc79fe830275 else 0) else (if j = 407 then 0x800016fe4bb75c792d08a6e286e62570d9b else 0)))

private theorem window0 : allNat 14 (fun d => checkPair 394 orth unbiased (394 + (0 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 394 pass both released edge tests. -/
theorem checked : Rows 394 395 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl
  · exact window0
end Row394

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
