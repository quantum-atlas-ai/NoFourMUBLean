import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row185
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 404 then (if j < 394 then (if j = 389 then 0x803e6ffc832aec871247b99cd6b7943e912 else 0) else (if j = 394 then 0x80001816a989d7c829a688e0b8ee53649b1 else 0)) else (if j < 405 then (if j = 404 then 0x803d841ad700696f25c245a0bc6bcf31531 else 0) else (if j < 406 then (if j = 405 then 0x80375bc413cecca3dfffd42d098d9f464c5 else 0) else (if j = 406 then 0x8002b829ebadc01c3646832c380989795c1 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 185 orth unbiased (185 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 185 orth unbiased (185 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 185 orth unbiased (185 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 185 orth unbiased (185 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 185 orth unbiased (185 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 185 orth unbiased (185 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 185 orth unbiased (185 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 185 orth unbiased (185 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 185 orth unbiased (185 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 185 orth unbiased (185 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 185 orth unbiased (185 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 185 orth unbiased (185 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 185 orth unbiased (185 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 15 (fun d => checkPair 185 orth unbiased (185 + (208 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 185 pass both released edge tests. -/
theorem checked : Rows 185 186 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 15)] (by decide +kernel)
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
end Row185

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
