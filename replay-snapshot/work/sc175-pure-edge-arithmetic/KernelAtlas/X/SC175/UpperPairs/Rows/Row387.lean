import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row387
private def orth (j : Nat) : Nat := (if j = 405 then 0xaaf13488fba3636487ff909b24a276bcd7c else 0)
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j = 393 then 0x803ffa8d7ba122967d95639576b69c70f10 else 0) else (if j < 406 then (if j = 402 then 0x800018e1da591fc996288617f5a64a99e4f else 0) else (if j = 406 then 0x803d37320b9481171fff6d1097a5cb717ca else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 387 orth unbiased (387 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 5 (fun d => checkPair 387 orth unbiased (387 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 387 pass both released edge tests. -/
theorem checked : Rows 387 388 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 5)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row387

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
