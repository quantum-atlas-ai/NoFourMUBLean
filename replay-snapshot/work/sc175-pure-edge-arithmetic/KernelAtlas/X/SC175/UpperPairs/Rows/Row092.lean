import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row092
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 379 then (if j = 332 then 0x803ffdd9a89a374020fec889e19f5c95628 else 0) else (if j = 379 then 0x803d7e5f052af0b6b401bd0af2b7408e239 else 0)) else (if j < 402 then (if j = 386 then 0x800016d96fa1204981f37466a701c29c5d2 else 0) else (if j < 405 then (if j = 402 then 0x803a96127ccd00165f34334eec0a1e8570f else 0) else (if j = 405 then 0x80001499129d1c97e3929799e529e598e72 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 92 orth unbiased (92 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 12 (fun d => checkPair 92 orth unbiased (92 + (304 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 92 pass both released edge tests. -/
theorem checked : Rows 92 93 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 12)] (by decide +kernel)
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
end Row092

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
