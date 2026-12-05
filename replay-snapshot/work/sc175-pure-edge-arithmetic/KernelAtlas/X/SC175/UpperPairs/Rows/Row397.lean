import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row397
private def orth (j : Nat) : Nat := (if j < 403 then (if j = 401 then 0x6354f53c018b6e2d42512c97b7e64bf89ad else 0) else (if j = 403 then 0x3ade6c3188a22810066345555e19249429c else 0))
private def unbiased (j : Nat) : Nat := (if j < 405 then (if j = 400 then 0x800014a53dab63a92e694a1398e287a4e4d else 0) else (if j = 405 then 0x800018ee065c9be70ecc91e24479b198267 else 0))

private theorem window0 : allNat 11 (fun d => checkPair 397 orth unbiased (397 + (0 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 397 pass both released edge tests. -/
theorem checked : Rows 397 398 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl
  · exact window0
end Row397

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
