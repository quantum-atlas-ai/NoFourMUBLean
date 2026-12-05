import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row165
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 345 then (if j = 199 then 0x80001992c47a54f5ce2e8a1c84e987a1ec8 else 0) else (if j = 345 then 0x803dbec653a72d20048dbcc73167539e676 else 0)) else (if j < 392 then (if j = 385 then 0x803dd35e88e28015b7a947508c65e068740 else 0) else (if j = 392 then 0x80001e71d70ed135f3c2a7660314dcacab0 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 165 orth unbiased (165 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 165 orth unbiased (165 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 165 orth unbiased (165 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 165 orth unbiased (165 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 165 orth unbiased (165 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 165 orth unbiased (165 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 165 orth unbiased (165 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 165 orth unbiased (165 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 165 orth unbiased (165 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 165 orth unbiased (165 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 165 orth unbiased (165 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 165 orth unbiased (165 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 165 orth unbiased (165 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 165 orth unbiased (165 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 165 orth unbiased (165 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 3 (fun d => checkPair 165 orth unbiased (165 + (240 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 165 pass both released edge tests. -/
theorem checked : Rows 165 166 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row165

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
