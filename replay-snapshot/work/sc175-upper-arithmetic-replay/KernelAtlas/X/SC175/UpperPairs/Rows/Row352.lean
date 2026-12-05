import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row352
private def orth (j : Nat) : Nat := (if j = 356 then 0x7680139962f610164b4d668f4dfd653b3a1 else 0)
private def unbiased (j : Nat) : Nat := (if j < 394 then (if j < 392 then (if j = 370 then 0x8000173d588ba089125f78d8494a588d9ba else 0) else (if j = 392 then 0x803ff992653261e527076716dc15baaed7d else 0)) else (if j < 399 then (if j = 394 then 0x803ff70e904825f7ce3bbd5bdbe1985117a else 0) else (if j = 399 then 0x800019d65f52653576339c6527ae19635ac else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 352 orth unbiased (352 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 352 orth unbiased (352 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 352 orth unbiased (352 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 8 (fun d => checkPair 352 orth unbiased (352 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 352 pass both released edge tests. -/
theorem checked : Rows 352 353 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row352

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
