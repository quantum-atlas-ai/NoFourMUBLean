import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row385
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 393 then (if j < 392 then (if j = 388 then 0x8000176dfb892488c98c416eb8f96695218 else 0) else (if j = 392 then 0x803ff924517021a993275d7208d57f41ab1 else 0)) else (if j < 403 then (if j = 393 then 0x800019b8bc96a3f7fe3e67d8c9914e9daac else 0) else (if j < 406 then (if j = 403 then 0x8000196ef89d9676015063a2a9355daf5e1 else 0) else (if j = 406 then 0x8000196a5254ce3a1a97906bd4f11ea0626 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 385 orth unbiased (385 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 7 (fun d => checkPair 385 orth unbiased (385 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 385 pass both released edge tests. -/
theorem checked : Rows 385 386 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 7)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row385

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
