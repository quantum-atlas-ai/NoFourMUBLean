import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row269
private def orth (j : Nat) : Nat := (if j < 347 then (if j = 334 then 0x12ebb2d73b9b5813c7315cfff3d5a836318 else 0) else (if j < 363 then (if j = 347 then 0x126bd4234e8d9682078b483ff4a56e36f6e else 0) else (if j = 363 then 0x6d0273532664124f657a5cfff3cd69c1d2b else 0)))
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j = 378 then 0x80001aa9dd836327a152a556f7d26584193 else 0) else (if j = 402 then 0x800013b31b8a8bbc95ee7c1d885e5b81dbe else 0))

private theorem window0 : allNat 16 (fun d => checkPair 269 orth unbiased (269 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 269 orth unbiased (269 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 269 orth unbiased (269 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 269 orth unbiased (269 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 269 orth unbiased (269 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 269 orth unbiased (269 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 269 orth unbiased (269 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 269 orth unbiased (269 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 11 (fun d => checkPair 269 orth unbiased (269 + (128 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 269 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 269 270 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
end Row269

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
