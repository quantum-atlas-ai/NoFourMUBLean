import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row383
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 394 then (if j < 393 then (if j = 386 then 0x803f9440b7ca8f5fee1e6014341a6effdcb else 0) else (if j = 393 then 0x80001630e7922e79620649d3997e4492eb2 else 0)) else (if j < 403 then (if j = 394 then 0x800018fa8c80182841a3829c86c260895f9 else 0) else (if j = 403 then 0x800015cac2a1df15f5d6556337a20ab01c6 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 383 orth unbiased (383 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 9 (fun d => checkPair 383 orth unbiased (383 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 383 pass both released edge tests. -/
theorem checked : Rows 383 384 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 9)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row383

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
