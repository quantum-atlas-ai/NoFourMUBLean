import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row234
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 389 then (if j = 382 then 0x803ffc35073b7c554de6cf9fe8073a40c86 else 0) else (if j = 389 then 0x803d084d1f9f1234bfff55161e3d6c616cc else 0)) else (if j < 393 then (if j = 392 then 0x80001915747a267686575eab08c21995d35 else 0) else (if j < 405 then (if j = 393 then 0x80001c6d9658b3730df2785f5b25c865606 else 0) else (if j = 405 then 0x803ff3c64c4e6f95473f4e9cfd179b41d11 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 234 orth unbiased (234 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 234 orth unbiased (234 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 234 orth unbiased (234 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 234 orth unbiased (234 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 234 orth unbiased (234 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 234 orth unbiased (234 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 234 orth unbiased (234 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 234 orth unbiased (234 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 234 orth unbiased (234 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 234 orth unbiased (234 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 14 (fun d => checkPair 234 orth unbiased (234 + (160 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 234 pass both released edge tests. -/
theorem checked : Rows 234 235 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 14)] (by decide +kernel)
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
end Row234

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
