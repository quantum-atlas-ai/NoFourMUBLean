import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row036
private def orth (j : Nat) : Nat := (if j < 240 then (if j = 39 then 0x8977f6c1294f12edfb3f4c1f84b833de3ff else 0) else (if j = 240 then 0x4308086f2be095d388fb4eb69bac016b6c4 else 0))
private def unbiased (j : Nat) : Nat := (if j < 400 then (if j < 391 then (if j = 327 then 0x80001d5aa3889cd34d45a8a6a8154c54e50 else 0) else (if j = 391 then 0x803ff46760456b9ccc8581b4e2ccbcc6e23 else 0)) else (if j < 404 then (if j = 400 then 0x803ff16b2f89630f205b857672d8cfb9619 else 0) else (if j = 404 then 0x80001695484dd1ce5f299bd54526639a228 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 36 orth unbiased (36 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 4 (fun d => checkPair 36 orth unbiased (36 + (368 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 36 pass both released edge tests. -/
theorem checked : Rows 36 37 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window368
end Row036

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
