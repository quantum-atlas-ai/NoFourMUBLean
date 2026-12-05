import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row091
private def orth (j : Nat) : Nat := (if j < 325 then (if j = 105 then 0x833ece55883f0e06af5ce58017ba1e253c8 else 0) else (if j < 398 then (if j = 325 then 0xc2c882bdaee6b8469cdf7c401ecba02063b else 0) else (if j = 398 then 0xbadd6af22b8355aea808b059b8f971007f4 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j = 393 then 0x80001a10d9847e1565576614689e1984acf else 0) else (if j < 405 then (if j = 403 then 0x8000175b98b1d721d1e560e086e215af9ea else 0) else (if j = 405 then 0x803ffac94f8acd88a2d5f38fc5595867ae9 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 91 orth unbiased (91 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 13 (fun d => checkPair 91 orth unbiased (91 + (304 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 91 pass both released edge tests. -/
theorem checked : Rows 91 92 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 13)] (by decide +kernel)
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
end Row091

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
