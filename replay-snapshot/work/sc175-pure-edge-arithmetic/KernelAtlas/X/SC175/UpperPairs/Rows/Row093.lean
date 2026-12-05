import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row093
private def orth (j : Nat) : Nat := (if j = 407 then 0x5c63f6cb03ab9b6b98017b1c2a3b4542974 else 0)
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 324 then (if j < 305 then (if j = 233 then 0x800014d8d557e85e9e6a678c456a35d96a9 else 0) else (if j = 305 then 0x80001a36e67417f5b5d2909965658198eea else 0)) else (if j < 348 then (if j = 324 then 0x803dbf22187e31100515c3c892c3368a65a else 0) else (if j = 348 then 0x80001729e23df0282653a117a5a22181e72 else 0))) else (if j < 405 then (if j < 401 then (if j = 385 then 0x80390007d096cf2be9e87d6d34490ec85f8 else 0) else (if j = 401 then 0x8008636c01c0ea5a2ef14a5189765f9ae98 else 0)) else (if j < 406 then (if j = 405 then 0x803a82a90bda6f7007ea6754937f18c5e0a else 0) else (if j = 406 then 0x800019b62da1035a12298e64a6d56490a22 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 93 orth unbiased (93 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 11 (fun d => checkPair 93 orth unbiased (93 + (304 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 93 pass both released edge tests. -/
theorem checked : Rows 93 94 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 11)] (by decide +kernel)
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
end Row093

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
