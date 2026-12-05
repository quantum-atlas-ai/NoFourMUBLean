import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row370
private def orth (j : Nat) : Nat := (if j = 393 then 0xaaf6d8b62f6a7595c133556ba83001fc5f4 else 0)
private def unbiased (j : Nat) : Nat := (if j < 398 then (if j = 377 then 0x800018d28195a0c60d659da0b7fa8c67557 else 0) else (if j < 406 then (if j = 398 then 0x8000186d7258a6fa520eabd605466189a18 else 0) else (if j = 406 then 0x803ffc71846cc95f0556579076d9c6e9a7a else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 370 orth unbiased (370 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 370 orth unbiased (370 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 6 (fun d => checkPair 370 orth unbiased (370 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 370 pass both released edge tests. -/
theorem checked : Rows 370 371 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row370

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
