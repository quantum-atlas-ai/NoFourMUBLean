import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row340
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 365 then (if j = 342 then 0x803ffbc648ba39612401cf04408755a6e70 else 0) else (if j = 365 then 0x80001745d3296f88de8855584876699f226 else 0)) else (if j < 406 then (if j = 379 then 0x803da6bfff039c1f1cbd6670a4dd37d35a2 else 0) else (if j = 406 then 0x80366c29a887401ed97a4fd27665f6dea92 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 340 orth unbiased (340 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 340 orth unbiased (340 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 340 orth unbiased (340 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 340 orth unbiased (340 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 4 (fun d => checkPair 340 orth unbiased (340 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 340 pass both released edge tests. -/
theorem checked : Rows 340 341 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row340

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
