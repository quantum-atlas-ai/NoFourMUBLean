import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row239
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 332 then (if j < 327 then (if j = 290 then 0x8000166e749852cb199e82dcf60d17afecc else 0) else (if j = 327 then 0x80001e8696a315f06dc296a73a350749a78 else 0)) else (if j < 379 then (if j = 332 then 0x803ff38355819f8b44fb79b203087ee5a24 else 0) else (if j = 379 then 0x803f55b3ff14610f7c567630640cb7d1a22 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 239 orth unbiased (239 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 239 orth unbiased (239 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 239 orth unbiased (239 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 239 orth unbiased (239 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 239 orth unbiased (239 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 239 orth unbiased (239 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 239 orth unbiased (239 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 239 orth unbiased (239 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 239 orth unbiased (239 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 239 orth unbiased (239 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 9 (fun d => checkPair 239 orth unbiased (239 + (160 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 239 pass both released edge tests. -/
theorem checked : Rows 239 240 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 9)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row239

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
