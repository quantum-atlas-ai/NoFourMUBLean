import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row375
private def orth (j : Nat) : Nat := (if j = 385 then 0x8a200523658d401873015f936752859e67b else 0)
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 386 then (if j = 378 then 0x803ffc252be8a542e11e511bbff612549a0 else 0) else (if j = 386 then 0x803e9a7ced71e1cffc92605025b5a5fea71 else 0)) else (if j < 395 then (if j = 392 then 0x800d8c8633006b137f1c7bd403b25699f28 else 0) else (if j < 398 then (if j = 395 then 0x80001865d992e0b79dd09456d76ecf685f8 else 0) else (if j = 398 then 0x803dbca6e462d73bcc01e7caa4bda878efe else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 375 orth unbiased (375 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 375 orth unbiased (375 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 1 (fun d => checkPair 375 orth unbiased (375 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 375 pass both released edge tests. -/
theorem checked : Rows 375 376 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row375

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
