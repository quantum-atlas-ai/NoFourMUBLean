import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row373
private def orth (j : Nat) : Nat := (if j = 397 then 0x70a9739774a5543f38014c70ba5974b48e8 else 0)
private def unbiased (j : Nat) : Nat := (if j < 405 then (if j = 390 then 0x803ffc8572acda4bd021b526666575d0876 else 0) else (if j = 405 then 0x803f05abff685b3595de757db8b129830ef else 0))

private theorem window0 : allNat 16 (fun d => checkPair 373 orth unbiased (373 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 373 orth unbiased (373 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 3 (fun d => checkPair 373 orth unbiased (373 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 373 pass both released edge tests. -/
theorem checked : Rows 373 374 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row373

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
