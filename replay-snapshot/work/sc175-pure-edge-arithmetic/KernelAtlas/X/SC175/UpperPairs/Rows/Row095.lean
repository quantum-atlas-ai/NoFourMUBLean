import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row095
private def orth (j : Nat) : Nat := (if j < 256 then (if j = 221 then 0xa3838355c5dff39704ed7f001d038f2a28d else 0) else (if j < 300 then (if j = 256 then 0xb109a3a5e9de7016551f7c401d276b42651 else 0) else (if j = 300 then 0x9af87e396132d136ff75e78016b21434fcd else 0)))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 379 then (if j = 332 then 0x803ffdb572847681d135cf89f4c773685dd else 0) else (if j = 379 then 0x803ffebeb80972484040cc0ae4f764635f5 else 0)) else (if j < 402 then (if j = 386 then 0x800016354cb1e4689df365a439464886176 else 0) else (if j < 405 then (if j = 402 then 0x803cf54684ca8016bb5247cb0c72217cb01 else 0) else (if j = 405 then 0x800014d53dafa055ab61a79bc68dfd7aa1d else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 95 orth unbiased (95 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 9 (fun d => checkPair 95 orth unbiased (95 + (304 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 95 pass both released edge tests. -/
theorem checked : Rows 95 96 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 9)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window304
end Row095

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
