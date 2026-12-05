import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row082
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 393 then (if j < 382 then (if j = 350 then 0x800011e55c86babb4d9431d367cf54b81db else 0) else (if j < 389 then (if j = 382 then 0x803ffc49e16e3d4218fbd288721b2291242 else 0) else (if j = 389 then 0x803ffa45a2b586026ffc20c98d32248d740 else 0))) else (if j < 403 then (if j = 393 then 0x80001a7527513906c9b6579ac99e4e911fc else 0) else (if j < 407 then (if j = 403 then 0x801f6733deb6d57006236457572e62a6235 else 0) else (if j = 407 then 0x803ffa32be7725b57d20375464cdb8d17ad else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 82 orth unbiased (82 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 6 (fun d => checkPair 82 orth unbiased (82 + (320 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 82 pass both released edge tests. -/
theorem checked : Rows 82 83 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row082

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
