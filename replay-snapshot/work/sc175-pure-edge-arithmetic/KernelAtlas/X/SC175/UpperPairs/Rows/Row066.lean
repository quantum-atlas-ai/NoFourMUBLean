import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row066
private def orth (j : Nat) : Nat := (if j = 240 then 0x600118aee2de19e410da4f730ae80185ac2 else 0)
private def unbiased (j : Nat) : Nat := (if j < 370 then (if j < 327 then (if j = 295 then 0x800018cb76b4d9c38d0697b809ed522f996 else 0) else (if j = 327 then 0x80001cf67e8d1e93654e9ea5884d415d664 else 0)) else (if j < 400 then (if j = 370 then 0x803ff42863c8e258cb1989e58da07e1b72e else 0) else (if j < 404 then (if j = 400 then 0x803ff2333173e11fdc6d5aba256106b85b5 else 0) else (if j = 404 then 0x8000157e0f6c0efd2ea88d5ea81a3b771c4 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 66 orth unbiased (66 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 6 (fun d => checkPair 66 orth unbiased (66 + (336 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 66 pass both released edge tests. -/
theorem checked : Rows 66 67 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window320
  · exact window336
end Row066

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
