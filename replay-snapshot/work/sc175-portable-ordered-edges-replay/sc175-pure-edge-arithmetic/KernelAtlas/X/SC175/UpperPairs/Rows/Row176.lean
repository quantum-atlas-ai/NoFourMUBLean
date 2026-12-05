import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row176
private def orth (j : Nat) : Nat := (if j = 215 then 0xa339fdff3e714fa3f986d8b8f3e65270801 else 0)
private def unbiased (j : Nat) : Nat := (if j < 397 then (if j < 386 then (if j = 379 then 0x803dfe0de40071f9751bc41b26534b4ad34 else 0) else (if j = 386 then 0x800015fd26bbe10962036b28f94a208254a else 0)) else (if j < 405 then (if j = 397 then 0x800013a5ff7d651e912f53967ace3f8be2a else 0) else (if j = 405 then 0x800015a1cccb22d1af08b12527e6465315e else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 176 orth unbiased (176 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 176 orth unbiased (176 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 176 orth unbiased (176 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 176 orth unbiased (176 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 176 orth unbiased (176 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 176 orth unbiased (176 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 176 orth unbiased (176 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 176 orth unbiased (176 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 176 orth unbiased (176 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 176 orth unbiased (176 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 176 orth unbiased (176 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 176 orth unbiased (176 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 176 orth unbiased (176 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 176 orth unbiased (176 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 8 (fun d => checkPair 176 orth unbiased (176 + (224 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 176 pass both released edge tests. -/
theorem checked : Rows 176 177 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row176

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
