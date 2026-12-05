import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row170
private def orth (j : Nat) : Nat := (if j = 407 then 0x5e20265ac2b85b0c58017f239acafb3813e else 0)
private def unbiased (j : Nat) : Nat := (if j < 398 then (if j < 385 then (if j = 375 then 0x803ff3b41ccfe9e66f7f75628ce8813df51 else 0) else (if j < 397 then (if j = 385 then 0x803cd007d8938c2cbde87770440d13c8de6 else 0) else (if j = 397 then 0x803a9006e950585fd65bc2df96192e3ab5d else 0))) else (if j < 401 then (if j = 398 then 0x803a860ea036743f00015922eac3a436141 else 0) else (if j < 406 then (if j = 401 then 0x8002655c01c6274886fb63d908fdf287a91 else 0) else (if j = 406 then 0x800019762ca8c37b0dda86a867097990de1 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 170 orth unbiased (170 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 170 orth unbiased (170 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 170 orth unbiased (170 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 170 orth unbiased (170 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 170 orth unbiased (170 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 170 orth unbiased (170 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 170 orth unbiased (170 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 170 orth unbiased (170 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 170 orth unbiased (170 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 170 orth unbiased (170 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 170 orth unbiased (170 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 170 orth unbiased (170 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 170 orth unbiased (170 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 170 orth unbiased (170 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 14 (fun d => checkPair 170 orth unbiased (170 + (224 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 170 pass both released edge tests. -/
theorem checked : Rows 170 171 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 14)] (by decide +kernel)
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
end Row170

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
