import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row377
private def orth (j : Nat) : Nat := (if j = 385 then 0x939538df725f8019f65bc2e796c8c3d30bb else 0)
private def unbiased (j : Nat) : Nat := (if j < 397 then (if j = 390 then 0x803ffc4d9ac2d7e6254065e114eadb7b256 else 0) else (if j < 403 then (if j = 397 then 0x800013ce819e67bbd8a14621cb66ae7b558 else 0) else (if j = 403 then 0x803ff799fbffd1351dc75021cf06035d56b else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 377 orth unbiased (377 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 15 (fun d => checkPair 377 orth unbiased (377 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 377 pass both released edge tests. -/
theorem checked : Rows 377 378 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 15)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row377

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
