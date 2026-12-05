import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row382
private def orth (j : Nat) : Nat := (if j < 407 then (if j = 400 then 0x9ca6b00605b1b3cd40a8358ea65f88b4650 else 0) else (if j = 407 then 0x62a196a6e9b798ac1401751fcb074232964 else 0))
private def unbiased (j : Nat) : Nat := (if j < 401 then (if j < 398 then (if j = 388 then 0x8000194e4c6adff65e1f6ba2a67636955ff else 0) else (if j = 398 then 0x803ff4face42b9ea74af57d7ca3fd34b197 else 0)) else (if j < 403 then (if j = 401 then 0x800013f0b3a46aea3a8441d07a2e4f996b4 else 0) else (if j < 405 then (if j = 403 then 0x801aa953f4872300056c5215b71abfae620 else 0) else (if j = 405 then 0x803ff318f5993bd3cf325f59d4df9ba3587 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 382 orth unbiased (382 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 10 (fun d => checkPair 382 orth unbiased (382 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 382 pass both released edge tests. -/
theorem checked : Rows 382 383 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row382

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
