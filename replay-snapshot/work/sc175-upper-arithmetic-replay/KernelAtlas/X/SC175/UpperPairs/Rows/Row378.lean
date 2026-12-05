import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row378
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 391 then (if j = 380 then 0x800018b26b8099f9297f9ee5d7c1a380594 else 0) else (if j = 391 then 0x800018ba277e1f05f24793e4e86d8a6821e else 0)) else (if j < 400 then (if j = 392 then 0x803e5ffd2846a026821de8a07575f342dfc else 0) else (if j < 406 then (if j = 400 then 0x80001662359d9e9821cb98e3577df861e0c else 0) else (if j = 406 then 0x803ff831d991137d6d467bb28789a24ba38 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 378 orth unbiased (378 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 14 (fun d => checkPair 378 orth unbiased (378 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 378 pass both released edge tests. -/
theorem checked : Rows 378 379 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row378

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
