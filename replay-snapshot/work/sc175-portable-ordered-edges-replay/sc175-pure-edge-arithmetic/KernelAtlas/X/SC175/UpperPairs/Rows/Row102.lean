import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row102
private def orth (j : Nat) : Nat := (if j = 403 then 0x6695569be0b913400661c0af4851934d52f else 0)
private def unbiased (j : Nat) : Nat := (if j < 400 then (if j < 391 then (if j = 303 then 0x80001d565c6c0db59a5ee1a3f5dc9b6369c else 0) else (if j < 392 then (if j = 391 then 0x803d5c9a082abff44118d6103592fb685a5 else 0) else (if j = 392 then 0x803ffe80a730b338cd917f1485789ee0b3e else 0))) else (if j < 405 then (if j = 400 then 0x803ff9e1e954fed75889f28ef516d35c9be else 0) else (if j < 407 then (if j = 405 then 0x800077389f7edcb73bff9b92e5129392a43 else 0) else (if j = 407 then 0x8006996f2ec3cfd9a8019be088411b612d9 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 102 orth unbiased (102 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 2 (fun d => checkPair 102 orth unbiased (102 + (304 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 102 pass both released edge tests. -/
theorem checked : Rows 102 103 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 2)] (by decide +kernel)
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
end Row102

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
