import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row212
private def orth (j : Nat) : Nat := (if j = 406 then 0x466478052ac2401e66327c8ea2efc4b55d0 else 0)
private def unbiased (j : Nat) : Nat := (if j < 404 then (if j < 392 then (if j = 332 then 0x803ff5ed21dfdb93435c5856ade56e4d719 else 0) else (if j = 392 then 0x80392d5abc0067b3ba8433b75c9a235192e else 0)) else (if j < 407 then (if j = 404 then 0x800017deb67f0dcb7d9c8de0497ecb56941 else 0) else (if j = 407 then 0x8000163248aba49cac095dd66a8e1c8664b else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 212 orth unbiased (212 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 212 orth unbiased (212 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 212 orth unbiased (212 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 212 orth unbiased (212 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 212 orth unbiased (212 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 212 orth unbiased (212 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 212 orth unbiased (212 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 212 orth unbiased (212 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 212 orth unbiased (212 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 212 orth unbiased (212 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 212 orth unbiased (212 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 212 orth unbiased (212 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 4 (fun d => checkPair 212 orth unbiased (212 + (192 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 212 pass both released edge tests. -/
theorem checked : Rows 212 213 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row212

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
