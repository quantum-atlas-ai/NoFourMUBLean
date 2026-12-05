import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row214
private def orth (j : Nat) : Nat := (if j = 385 then 0x6ed8f7074f9540168ef8a22d799561491b7 else 0)
private def unbiased (j : Nat) : Nat := (if j < 400 then (if j = 391 then 0x803ff65b8619a49c591f597445914bd1163 else 0) else (if j < 404 then (if j = 400 then 0x803ff243546fdf5ed0b46434b54d5ac5165 else 0) else (if j = 404 then 0x80001814c742d26e8b619a8f73d2a1a8669 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 214 orth unbiased (214 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 214 orth unbiased (214 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 214 orth unbiased (214 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 214 orth unbiased (214 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 214 orth unbiased (214 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 214 orth unbiased (214 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 214 orth unbiased (214 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 214 orth unbiased (214 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 214 orth unbiased (214 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 214 orth unbiased (214 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 214 orth unbiased (214 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 214 orth unbiased (214 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 2 (fun d => checkPair 214 orth unbiased (214 + (192 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 214 pass both released edge tests. -/
theorem checked : Rows 214 215 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 2)] (by decide +kernel)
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
end Row214

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
