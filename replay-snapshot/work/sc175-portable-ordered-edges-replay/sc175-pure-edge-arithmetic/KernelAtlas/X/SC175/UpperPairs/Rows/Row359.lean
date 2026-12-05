import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row359
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 378 then (if j = 365 then 0x803ff70a753d64745b7786d8ab05b6b7d05 else 0) else (if j = 378 then 0x803ff885c7bb1f37a1528e1b551de1902ab else 0))

private theorem window0 : allNat 16 (fun d => checkPair 359 orth unbiased (359 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 359 orth unbiased (359 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 359 orth unbiased (359 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 1 (fun d => checkPair 359 orth unbiased (359 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 359 pass both released edge tests. -/
theorem checked : Rows 359 360 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row359

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
