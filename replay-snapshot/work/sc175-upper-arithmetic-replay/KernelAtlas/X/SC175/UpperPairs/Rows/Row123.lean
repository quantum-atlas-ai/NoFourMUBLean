import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row123
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 389 then (if j < 382 then (if j = 326 then 0x80001b8f95899142d598aef999015434d46 else 0) else (if j = 382 then 0x803ff2eb2665642cbd1a7678c3c500c9186 else 0)) else (if j < 406 then (if j = 389 then 0x803fff648a23efc6be63d55d76b345458cd else 0) else (if j = 406 then 0x800ea9be1987801b46899ba9b5cd4b85a22 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 123 orth unbiased (123 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 123 orth unbiased (123 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 123 orth unbiased (123 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 123 orth unbiased (123 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 123 orth unbiased (123 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 123 orth unbiased (123 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 123 orth unbiased (123 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 123 orth unbiased (123 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 123 orth unbiased (123 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 123 orth unbiased (123 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 123 orth unbiased (123 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 123 orth unbiased (123 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 123 orth unbiased (123 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 123 orth unbiased (123 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 123 orth unbiased (123 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 123 orth unbiased (123 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 123 orth unbiased (123 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 13 (fun d => checkPair 123 orth unbiased (123 + (272 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 123 pass both released edge tests. -/
theorem checked : Rows 123 124 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row123

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
