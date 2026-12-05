import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row395
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j = 397 then 0x803de59e6974d55ffd095714657a1ceb238 else 0) else (if j < 403 then (if j = 402 then 0x803ff48a2744edeb75e94f4dca1b7a38705 else 0) else (if j = 403 then 0x80001566d49663b4b6133757a8aad49c23c else 0)))

private theorem window0 : allNat 13 (fun d => checkPair 395 orth unbiased (395 + (0 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 395 pass both released edge tests. -/
theorem checked : Rows 395 396 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl
  · exact window0
end Row395

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
