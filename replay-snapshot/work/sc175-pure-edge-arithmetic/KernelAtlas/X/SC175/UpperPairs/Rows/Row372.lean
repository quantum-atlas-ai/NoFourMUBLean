import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row372
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 380 then (if j = 374 then 0x803ff9a54f689f36fef4979d187de15966b else 0) else (if j < 385 then (if j = 380 then 0x800014fa7968e838b9f36de02512a88be2b else 0) else (if j = 385 then 0x803ff94a036f5524b3702a2713aded9eb95 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 372 orth unbiased (372 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 372 orth unbiased (372 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 4 (fun d => checkPair 372 orth unbiased (372 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 372 pass both released edge tests. -/
theorem checked : Rows 372 373 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row372

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
