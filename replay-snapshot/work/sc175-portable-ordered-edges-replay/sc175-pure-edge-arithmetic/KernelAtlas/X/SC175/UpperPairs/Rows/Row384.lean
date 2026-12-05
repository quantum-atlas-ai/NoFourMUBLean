import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row384
private def orth (j : Nat) : Nat := (if j = 395 then 0x5082d58161267ff4e36f3d16867b97253db else 0)
private def unbiased (j : Nat) : Nat := (if j < 404 then (if j = 391 then 0x803ff66e9db2e7f53d2fc088df36684c50b else 0) else (if j < 405 then (if j = 404 then 0x803ff3aeec2616ddbeb4b7dc9c0dc2389b2 else 0) else (if j = 405 then 0x803ff7f109ad95c6335d7bce388f1d6f232 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 384 orth unbiased (384 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 8 (fun d => checkPair 384 orth unbiased (384 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 384 pass both released edge tests. -/
theorem checked : Rows 384 385 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row384

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
