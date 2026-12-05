import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row201
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 331 then (if j = 327 then 0x80001e4654911c5131c68f62ba45775523c else 0) else (if j = 331 then 0x803ffd493940f238d919ce98f6a3813892b else 0)) else (if j < 398 then (if j = 379 then 0x803a98f3830052ae2d8c3cb107d5efc2113 else 0) else (if j < 406 then (if j = 398 then 0x800017d9c27ae8bc7cb3a1dc171a53705de else 0) else (if j = 406 then 0x8033cbf99a7f001ea1c2585356ee22dda16 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 201 orth unbiased (201 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 201 orth unbiased (201 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 201 orth unbiased (201 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 201 orth unbiased (201 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 201 orth unbiased (201 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 201 orth unbiased (201 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 201 orth unbiased (201 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 201 orth unbiased (201 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 201 orth unbiased (201 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 201 orth unbiased (201 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 201 orth unbiased (201 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 201 orth unbiased (201 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 15 (fun d => checkPair 201 orth unbiased (201 + (192 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 201 pass both released edge tests. -/
theorem checked : Rows 201 202 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 15)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window160
  · exact window176
  · exact window192
end Row201

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
