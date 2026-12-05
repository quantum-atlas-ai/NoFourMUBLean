import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row380
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 399 then (if j < 397 then (if j = 391 then 0x800019d2445b30d5956a8fe6189e1768d7f else 0) else (if j = 397 then 0x800018a6605c99cbed6e8de256a59673299 else 0)) else (if j < 400 then (if j = 399 then 0x800017727477a274fe6b5b6ba7ce0377606 else 0) else (if j < 401 then (if j = 400 then 0x8000173246806d17e52395e8587dde71d5f else 0) else (if j = 401 then 0x803ff3ad249163e8475e9920dc0db36294f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 380 orth unbiased (380 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 12 (fun d => checkPair 380 orth unbiased (380 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 380 pass both released edge tests. -/
theorem checked : Rows 380 381 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row380

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
