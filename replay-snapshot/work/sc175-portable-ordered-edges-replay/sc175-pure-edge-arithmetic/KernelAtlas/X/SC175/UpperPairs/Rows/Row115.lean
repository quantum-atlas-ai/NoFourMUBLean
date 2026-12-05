import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row115
private def orth (j : Nat) : Nat := (if j < 406 then (if j = 140 then 0xba88767b7ece1cf3c0ed0076ae30c19e1d1 else 0) else (if j = 406 then 0x5a24c7dd49bf801db25674d2338f3cb4e18 else 0))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 332 then (if j = 331 then 0x803ff6f726408fef15582b74c85dc8c4917 else 0) else (if j = 332 then 0x803ff75152e398c1b7522ad46d7d907cf2d else 0)) else (if j < 402 then (if j = 392 then 0x80392d9eb80069435a7627771ca21f61925 else 0) else (if j < 407 then (if j = 402 then 0x803ff51fae49c16f22063672d7c1c5cbd16 else 0) else (if j = 407 then 0x8000152dc6b5297d4c314292ba96449d26f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 115 orth unbiased (115 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 5 (fun d => checkPair 115 orth unbiased (115 + (288 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 115 pass both released edge tests. -/
theorem checked : Rows 115 116 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 5)] (by decide +kernel)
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
end Row115

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
