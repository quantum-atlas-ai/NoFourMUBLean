import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row337
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j = 373 then 0x8000160e8f5e6439a5ca4e66763e718fe21 else 0) else (if j < 389 then (if j = 379 then 0x803ff59281557b18b4e932e813efbd95da6 else 0) else (if j = 389 then 0x80001d69a3571be57a8b5d61d9eea255df9 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 337 orth unbiased (337 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 337 orth unbiased (337 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 337 orth unbiased (337 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 337 orth unbiased (337 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 7 (fun d => checkPair 337 orth unbiased (337 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 337 pass both released edge tests. -/
theorem checked : Rows 337 338 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 7)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row337

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
