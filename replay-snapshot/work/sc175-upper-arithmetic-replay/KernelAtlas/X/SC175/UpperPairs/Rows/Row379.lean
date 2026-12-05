import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row379
private def orth (j : Nat) : Nat := (if j = 385 then 0x6fe01862ab7245e7c726c2e65005679fea8 else 0)
private def unbiased (j : Nat) : Nat := (if j < 397 then (if j < 388 then (if j = 380 then 0x8000181d97596549be3bb31e52766e9edc9 else 0) else (if j = 388 then 0x803b831b58a05d23f692bf77f005bf829ba else 0)) else (if j < 398 then (if j = 397 then 0x800019c527811a9a9e149499e7c594b71af else 0) else (if j < 406 then (if j = 398 then 0x803b340a567524cffc88ab62e0a159da23d else 0) else (if j = 406 then 0x803ff5b55fb2cb8ed5fc68dd65da56eb50e else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 379 orth unbiased (379 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 13 (fun d => checkPair 379 orth unbiased (379 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 379 pass both released edge tests. -/
theorem checked : Rows 379 380 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row379

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
