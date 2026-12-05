import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row338
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 404 then (if j = 400 then 0x803ff12b6184a27eb46f8474a2e4cec95f9 else 0) else (if j = 404 then 0x800018b4863416ee2f84a0ca62f69fb4aa9 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 338 orth unbiased (338 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 338 orth unbiased (338 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 338 orth unbiased (338 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 338 orth unbiased (338 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 6 (fun d => checkPair 338 orth unbiased (338 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 338 pass both released edge tests. -/
theorem checked : Rows 338 339 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row338

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
