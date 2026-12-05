import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row252
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 407 then (if j = 405 then 0x800017192397d9d5f79e8cdaa6a2897f9f4 else 0) else (if j = 407 then 0x800018f743c68f09a00f972098550a61ef5 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 252 orth unbiased (252 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 252 orth unbiased (252 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 252 orth unbiased (252 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 252 orth unbiased (252 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 252 orth unbiased (252 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 252 orth unbiased (252 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 252 orth unbiased (252 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 252 orth unbiased (252 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 252 orth unbiased (252 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 12 (fun d => checkPair 252 orth unbiased (252 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 252 pass both released edge tests. -/
theorem checked : Rows 252 253 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
end Row252

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
