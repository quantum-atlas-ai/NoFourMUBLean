import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row154
private def orth (j : Nat) : Nat := (if j = 300 then 0x963ffe61642d50575f74dac0e7f63c25bb9 else 0)
private def unbiased (j : Nat) : Nat := (if j < 397 then (if j < 332 then (if j = 331 then 0x803ff4cd72d2d1383eee50d36ce1685df70 else 0) else (if j = 332 then 0x803ffd2d7d8a7a112525dd4ab3c327761f1 else 0)) else (if j < 402 then (if j = 397 then 0x800013b9ec86a39e49405154dad23e8a653 else 0) else (if j < 405 then (if j = 402 then 0x803ff2ee24dd43585b615513acf5835b745 else 0) else (if j = 405 then 0x8000144d1daa60365f8da9593635df82e51 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 154 orth unbiased (154 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 154 orth unbiased (154 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 154 orth unbiased (154 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 154 orth unbiased (154 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 154 orth unbiased (154 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 154 orth unbiased (154 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 154 orth unbiased (154 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 154 orth unbiased (154 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 154 orth unbiased (154 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 154 orth unbiased (154 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 154 orth unbiased (154 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 154 orth unbiased (154 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 154 orth unbiased (154 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 154 orth unbiased (154 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 154 orth unbiased (154 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 14 (fun d => checkPair 154 orth unbiased (154 + (240 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 154 pass both released edge tests. -/
theorem checked : Rows 154 155 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row154

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
