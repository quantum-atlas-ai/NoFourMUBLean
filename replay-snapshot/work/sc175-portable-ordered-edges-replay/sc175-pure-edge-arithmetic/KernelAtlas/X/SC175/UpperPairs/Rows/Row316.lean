import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row316
private def orth (j : Nat) : Nat := (if j = 407 then 0x5f9b36b6a6b719ccd40185a52b2f091f148 else 0)
private def unbiased (j : Nat) : Nat := (if j < 366 then (if j < 348 then (if j < 340 then (if j = 324 then 0x803ffd5982653533995ccc60d7132c348ff else 0) else (if j = 340 then 0x8000183d96481cbb36a3922bd821bf5e5bb else 0)) else (if j < 353 then (if j = 348 then 0x80001836808330841959b46a496a802a108 else 0) else (if j < 365 then (if j = 353 then 0x8000170a4084a077c5f49ea748b6265117c else 0) else (if j = 365 then 0x803d28b52318b2f47fff6f1d95618c797a1 else 0)))) else (if j < 397 then (if j < 368 then (if j = 366 then 0x800018ee1b6520176a3b8f6a097d9d47e07 else 0) else (if j < 386 then (if j = 368 then 0x803ff5dabe4cd3af917b59fb85017ab355a else 0) else (if j = 386 then 0x803c566762662b75f53a6cfff9917040977 else 0))) else (if j < 398 then (if j = 397 then 0x803a6006a9551b5eee93bfa456895c2073f else 0) else (if j < 401 then (if j = 398 then 0x803ff5e6c21eb1ee549864625c679919933 else 0) else (if j = 401 then 0x80001695249ea4b826696e9ac911ed7d275 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 316 orth unbiased (316 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 316 orth unbiased (316 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 316 orth unbiased (316 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 316 orth unbiased (316 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 316 orth unbiased (316 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 12 (fun d => checkPair 316 orth unbiased (316 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 316 pass both released edge tests. -/
theorem checked : Rows 316 317 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row316

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
