import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row187
private def orth (j : Nat) : Nat := (if j < 285 then (if j = 194 then 0x73bffe35df2d4fa60b62e780f98e081af7d else 0) else (if j = 285 then 0x3d46c291aff138e5cce985401f7fd8145e2 else 0))
private def unbiased (j : Nat) : Nat := (if j < 400 then (if j = 327 then 0x80001c19fe9f6363ed4e869d98b58a6aeab else 0) else (if j < 404 then (if j = 400 then 0x803ff1476476218f90786e76c478e9cb1a8 else 0) else (if j = 404 then 0x800017652b42131e4333a08f752e839a251 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 187 orth unbiased (187 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 187 orth unbiased (187 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 187 orth unbiased (187 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 187 orth unbiased (187 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 187 orth unbiased (187 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 187 orth unbiased (187 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 187 orth unbiased (187 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 187 orth unbiased (187 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 187 orth unbiased (187 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 187 orth unbiased (187 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 187 orth unbiased (187 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 187 orth unbiased (187 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 187 orth unbiased (187 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 13 (fun d => checkPair 187 orth unbiased (187 + (208 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 187 pass both released edge tests. -/
theorem checked : Rows 187 188 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row187

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
