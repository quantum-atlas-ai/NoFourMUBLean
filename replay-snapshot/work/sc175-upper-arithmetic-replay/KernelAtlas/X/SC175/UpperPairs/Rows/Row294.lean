import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row294
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 401 then (if j < 389 then (if j = 382 then 0x803ff2d4d2d1e5e5a36c6cdefd80c239b55 else 0) else (if j = 389 then 0x803ff9b2831cca8daa8d51f8955585c653c else 0)) else (if j < 403 then (if j = 401 then 0x800017a4debf1a55334c81a27a6d6857e72 else 0) else (if j = 403 then 0x80001b8faf66d282d1f6766554edaeace37 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 294 orth unbiased (294 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 294 orth unbiased (294 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 294 orth unbiased (294 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 294 orth unbiased (294 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 294 orth unbiased (294 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 294 orth unbiased (294 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 294 orth unbiased (294 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 2 (fun d => checkPair 294 orth unbiased (294 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 294 pass both released edge tests. -/
theorem checked : Rows 294 295 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 2)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
end Row294

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
