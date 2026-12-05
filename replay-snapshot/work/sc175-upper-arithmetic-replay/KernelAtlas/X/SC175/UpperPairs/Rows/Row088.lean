import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row088
private def orth (j : Nat) : Nat := (if j < 406 then (if j = 148 then 0x186def1d7830d0867b59ef0016b221277da else 0) else (if j = 406 then 0x5c64578535bd801dfa75770df422ffc1638 else 0))
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j < 332 then (if j = 331 then 0x803ff57b514e119f353353b3d63995d50fe else 0) else (if j < 392 then (if j = 332 then 0x803ff70d72ea56a1a34f44cbcd49d775733 else 0) else (if j = 392 then 0x80386de2970067e3928f3af74b9a4b614ea else 0))) else (if j < 404 then (if j = 402 then 0x803ff367d958032f69e354b3461591d9cfe else 0) else (if j < 407 then (if j = 404 then 0x800017d6206e0b1cae588997273ea7871d6 else 0) else (if j = 407 then 0x800014adc4b5aa8d4c404f4eca7e609a66f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 88 orth unbiased (88 + (304 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 88 pass both released edge tests. -/
theorem checked : Rows 88 89 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16)] (by decide +kernel)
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
end Row088

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
