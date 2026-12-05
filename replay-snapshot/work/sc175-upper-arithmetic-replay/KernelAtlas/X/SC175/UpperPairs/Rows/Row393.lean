import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row393
private def orth (j : Nat) : Nat := (if j = 407 then 0x309672651ba6f44fe8736cc01837f3d64f3 else 0)
private def unbiased (j : Nat) : Nat := (if j < 399 then (if j < 395 then (if j = 394 then 0x80001a1e97714e683a28d7184612575b9d7 else 0) else (if j = 395 then 0x803ff97873afe5d4fed49919d7cee545611 else 0)) else (if j < 405 then (if j = 399 then 0x803e3f3224449aa4d220ffd346d6ac4c13c else 0) else (if j = 405 then 0x8039644916ed109473ffefd1d4b7f945ce7 else 0)))

private theorem window0 : allNat 15 (fun d => checkPair 393 orth unbiased (393 + (0 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 393 pass both released edge tests. -/
theorem checked : Rows 393 394 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 15)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl
  · exact window0
end Row393

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
