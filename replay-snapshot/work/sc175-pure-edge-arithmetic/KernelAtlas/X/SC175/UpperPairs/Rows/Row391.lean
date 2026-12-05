import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row391
private def orth (j : Nat) : Nat := (if j = 392 then 0x17c01f05739190a4da462fab338ef0752e8 else 0)
private def unbiased (j : Nat) : Nat := (if j < 404 then (if j = 398 then 0x80090dd23847516d68c661d5d32bff90612 else 0) else (if j < 407 then (if j = 404 then 0x803ff591e1b08e7c4201725ec78e4a95dc6 else 0) else (if j = 407 then 0x8009c41aafd5618b7801849a020ea087f0c else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 391 orth unbiased (391 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 1 (fun d => checkPair 391 orth unbiased (391 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 391 pass both released edge tests. -/
theorem checked : Rows 391 392 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row391

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
