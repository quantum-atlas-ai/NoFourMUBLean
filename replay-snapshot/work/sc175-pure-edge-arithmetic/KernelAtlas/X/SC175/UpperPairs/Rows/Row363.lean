import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row363
private def orth (j : Nat) : Nat := (if j < 377 then (if j = 369 then 0x81c01483d8524df407e039b993b14557ff2 else 0) else (if j < 387 then (if j = 377 then 0xdadf5c3c03bbea40cf4247ff40f935a171 else 0) else (if j = 387 then 0x1133854be3467c53f8f03bb8140bff58d2d else 0)))
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j = 401 then 0x803f6700328b7ff60e5f5cd8d7dbd57615c else 0) else (if j = 402 then 0x800015bb1462877caa5390e485757e8f65d else 0))

private theorem window0 : allNat 16 (fun d => checkPair 363 orth unbiased (363 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 363 orth unbiased (363 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 13 (fun d => checkPair 363 orth unbiased (363 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 363 pass both released edge tests. -/
theorem checked : Rows 363 364 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row363

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
