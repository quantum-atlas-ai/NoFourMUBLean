import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row112
private def orth (j : Nat) : Nat := (if j < 278 then (if j = 153 then 0x72bcbd9b6b3bd3f38221fdafb005929f4ff else 0) else (if j < 347 then (if j = 278 then 0x4549939d2941385dcdf4905470077ffe100 else 0) else (if j = 347 then 0x5df96bf75f5ed1842209db6ff005aaa5554 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 397 then (if j < 345 then (if j = 180 then 0x800015e6519c17fb1582919fe5a531a4e90 else 0) else (if j = 345 then 0x80001a7e9e8913655a14a7e0656d457eec2 else 0)) else (if j < 398 then (if j = 397 then 0x8000172b0fa111ac4c778bded7d9536cee8 else 0) else (if j < 403 then (if j = 398 then 0x80001a3e227e9cebe08f7e5947dab0815c8 else 0) else (if j = 403 then 0x80332747ff86a1c151a58536686574531ad else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 112 orth unbiased (112 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 8 (fun d => checkPair 112 orth unbiased (112 + (288 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 112 pass both released edge tests. -/
theorem checked : Rows 112 113 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 8)] (by decide +kernel)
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
end Row112

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
