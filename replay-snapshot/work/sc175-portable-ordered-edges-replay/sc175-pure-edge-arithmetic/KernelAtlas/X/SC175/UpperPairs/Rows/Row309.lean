import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row309
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 401 then (if j = 315 then 0x80001f5a404ac8d596cdf266a4d49a5aa95 else 0) else (if j = 401 then 0x80001818f7c2988523288ae25a0d4c57e82 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 309 orth unbiased (309 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 309 orth unbiased (309 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 309 orth unbiased (309 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 309 orth unbiased (309 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 309 orth unbiased (309 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 309 orth unbiased (309 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 3 (fun d => checkPair 309 orth unbiased (309 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 309 pass both released edge tests. -/
theorem checked : Rows 309 310 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
end Row309

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
