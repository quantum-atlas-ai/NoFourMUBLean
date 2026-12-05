import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row392
private def orth (j : Nat) : Nat := (if j = 401 then 0xd3ad300a309f918ceefc60904cdc7a72bff else 0)
private def unbiased (j : Nat) : Nat := (if j < 396 then (if j = 393 then 0x800018f14547250a1a8d8ed5645a3599abe else 0) else (if j = 396 then 0x800017ce22c94ea785fa9f5e74f5297c346 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 392 orth unbiased (392 + (0 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 392 pass both released edge tests. -/
theorem checked : Rows 392 393 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl
  · exact window0
end Row392

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
