import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row206
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 397 then (if j < 393 then (if j = 329 then 0x800013458d88b56a758e2ed5b9cb8e9b57d else 0) else (if j = 393 then 0x8035de896149b6c0066a3956073225b7aeb else 0)) else (if j < 398 then (if j = 397 then 0x8000155a5e8ee28d389b6e1557862898e88 else 0) else (if j = 398 then 0x80077a9e5d8c9e7b8801791df8eed76e173 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 206 orth unbiased (206 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 206 orth unbiased (206 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 206 orth unbiased (206 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 206 orth unbiased (206 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 206 orth unbiased (206 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 206 orth unbiased (206 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 206 orth unbiased (206 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 206 orth unbiased (206 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 206 orth unbiased (206 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 206 orth unbiased (206 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 206 orth unbiased (206 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 206 orth unbiased (206 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 10 (fun d => checkPair 206 orth unbiased (206 + (192 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 206 pass both released edge tests. -/
theorem checked : Rows 206 207 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 10)] (by decide +kernel)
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
end Row206

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
