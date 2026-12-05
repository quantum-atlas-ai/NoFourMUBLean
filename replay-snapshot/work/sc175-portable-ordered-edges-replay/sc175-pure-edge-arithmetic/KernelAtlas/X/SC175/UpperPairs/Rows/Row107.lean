import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row107
private def orth (j : Nat) : Nat := (if j < 398 then (if j = 145 then 0xb60174239ce0dfd3b0f10af7effc9b8c58d else 0) else (if j = 398 then 0xb0192b2e3e7bd55ecc01aa1f78d92b1879f else 0))
private def unbiased (j : Nat) : Nat := (if j < 393 then (if j = 368 then 0x803ffd04690bb22b5e2fd49cb7af5b294f8 else 0) else (if j < 403 then (if j = 393 then 0x800018e4b47dbe86619d5412e9662f92ab0 else 0) else (if j = 403 then 0x80001313d4de1e5319452be409c2bdb610c else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 107 orth unbiased (107 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 13 (fun d => checkPair 107 orth unbiased (107 + (288 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 107 pass both released edge tests. -/
theorem checked : Rows 107 108 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 13)] (by decide +kernel)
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
end Row107

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
