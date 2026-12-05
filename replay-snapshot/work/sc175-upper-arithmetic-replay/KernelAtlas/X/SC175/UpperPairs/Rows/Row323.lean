import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row323
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 397 then (if j < 386 then (if j = 331 then 0x803ff45963cfd33807145315bdad4d5a33a else 0) else (if j = 386 then 0x800016852bab5e2a3219742af84dac88d9f else 0)) else (if j < 402 then (if j = 397 then 0x800014120a7ce1edcd6f54d77b1a1f87a33 else 0) else (if j < 405 then (if j = 402 then 0x803ff2d204d707380b7759950d4d545cf30 else 0) else (if j = 405 then 0x8000155d90b9a1c40b15ad9f875a1267dca else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 323 orth unbiased (323 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 323 orth unbiased (323 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 323 orth unbiased (323 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 323 orth unbiased (323 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 323 orth unbiased (323 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 5 (fun d => checkPair 323 orth unbiased (323 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 323 pass both released edge tests. -/
theorem checked : Rows 323 324 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 5)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row323

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
