import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row365
private def orth (j : Nat) : Nat := (if j = 387 then 0x6780a5e0fc3b7ff39bbb301554c3d73f3e9 else 0)
private def unbiased (j : Nat) : Nat := (if j < 394 then (if j < 382 then (if j = 375 then 0x803d48e58c5a1f94fb9c4268e249e47d7ff else 0) else (if j = 382 then 0x803ff3c9cb635e7a8f2db157a39ed726769 else 0)) else (if j < 398 then (if j = 394 then 0x803da7d3ff7ad3377d0f63fe36559f6c1aa else 0) else (if j = 398 then 0x8000154e0699685a29345a6159aeaa735a1 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 365 orth unbiased (365 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 365 orth unbiased (365 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 11 (fun d => checkPair 365 orth unbiased (365 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 365 pass both released edge tests. -/
theorem checked : Rows 365 366 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row365

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
