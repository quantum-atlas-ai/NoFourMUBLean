import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row055
private def orth (j : Nat) : Nat := (if j = 169 then 0x4887538d1e73340e8153626373dfc6e0801 else 0)
private def unbiased (j : Nat) : Nat := (if j < 401 then (if j < 389 then (if j = 382 then 0x803ff3792fc9a3549f716156ee75204cf1d else 0) else (if j = 389 then 0x803ffa5ac509c68d9ab035f6a7b9ecd2c9a else 0)) else (if j < 403 then (if j = 401 then 0x8000173c9fb49f85f34c789e2aedb162648 else 0) else (if j < 404 then (if j = 403 then 0x800019d76c8719a275cb66a1c71a26a1dd6 else 0) else (if j = 404 then 0x803e8cd82f9d401b4754da3598f13d4d890 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 55 orth unbiased (55 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 1 (fun d => checkPair 55 orth unbiased (55 + (352 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 55 pass both released edge tests. -/
theorem checked : Rows 55 56 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window352
end Row055

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
