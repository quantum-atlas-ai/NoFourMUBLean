import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row110
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 375 then (if j < 324 then (if j = 233 then 0x800012d5427ef70ba5b42e55d7ef5db39c4 else 0) else (if j = 324 then 0x8038cac64cbe501007081dce0b8a3ca030b else 0)) else (if j < 403 then (if j = 375 then 0x803ff5bef4405d4c1dc1347556b996e3908 else 0) else (if j = 403 then 0x8005b4ebffcb194161b037a0c83279c0190 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 110 orth unbiased (110 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 10 (fun d => checkPair 110 orth unbiased (110 + (288 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 110 pass both released edge tests. -/
theorem checked : Rows 110 111 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window208
  · exact window224
  · exact window240
  · exact window256
  · exact window272
  · exact window288
end Row110

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
