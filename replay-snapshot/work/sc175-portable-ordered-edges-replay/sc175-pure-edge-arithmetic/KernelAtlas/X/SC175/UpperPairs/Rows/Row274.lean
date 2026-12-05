import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row274
private def orth (j : Nat) : Nat := (if j = 407 then 0x54e146bed2b25c4bc4018c5ffa37453d50a else 0)
private def unbiased (j : Nat) : Nat := (if j < 401 then (if j < 385 then (if j = 375 then 0x803ff3c42fd6e9d5778c689ced4cac4db5b else 0) else (if j = 385 then 0x803ce007dd914c7c56027e2de3e537ccdc7 else 0)) else (if j < 406 then (if j = 401 then 0x8004941801c12929b6f65855b9463090a81 else 0) else (if j = 406 then 0x8000193a26a6c3bb55e186e8f7117792dcf else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 274 orth unbiased (274 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 274 orth unbiased (274 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 274 orth unbiased (274 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 274 orth unbiased (274 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 274 orth unbiased (274 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 274 orth unbiased (274 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 274 orth unbiased (274 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 274 orth unbiased (274 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 6 (fun d => checkPair 274 orth unbiased (274 + (128 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 274 pass both released edge tests. -/
theorem checked : Rows 274 275 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 6)] (by decide +kernel)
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
end Row274

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
