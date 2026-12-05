import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row313
private def orth (j : Nat) : Nat := (if j < 356 then (if j = 320 then 0x66fff2539f6374347ddd857742e782510f9 else 0) else (if j = 356 then 0x7f001f4523d113158536df557e319f438f3 else 0))
private def unbiased (j : Nat) : Nat := (if j < 376 then (if j = 365 then 0x8000167635356be81a9671235682118b629 else 0) else (if j < 401 then (if j = 376 then 0x800019414f991f3aa562955d888d5f9edd6 else 0) else (if j = 401 then 0x803ff558a2e898685aca889b65121673aff else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 313 orth unbiased (313 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 313 orth unbiased (313 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 313 orth unbiased (313 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 313 orth unbiased (313 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 313 orth unbiased (313 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 15 (fun d => checkPair 313 orth unbiased (313 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 313 pass both released edge tests. -/
theorem checked : Rows 313 314 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 15)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row313

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
