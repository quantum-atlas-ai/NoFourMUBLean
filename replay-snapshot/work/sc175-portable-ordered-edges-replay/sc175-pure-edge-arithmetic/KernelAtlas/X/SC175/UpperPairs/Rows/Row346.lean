import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row346
private def orth (j : Nat) : Nat := (if j = 380 then 0x58430ffd6440b21608f8ca0fb58bf93dd8b else 0)
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 373 then (if j < 369 then (if j = 349 then 0x80001a81f67f5746ba4aac576a8d396ce49 else 0) else (if j = 369 then 0x8000191a43695a5826249a6189795787daa else 0)) else (if j < 379 then (if j = 373 then 0x803ff3da8762e769123ec599ec4d72435b9 else 0) else (if j = 379 then 0x80001a9a7f4b249881468022f92a2d62dcf else 0))) else (if j < 400 then (if j < 396 then (if j = 391 then 0x80001a559934b1f7d5ec9295d67a1c8ea64 else 0) else (if j = 396 then 0x800019e62fa3955911308f20a9d56a8a5b3 else 0)) else (if j < 403 then (if j = 400 then 0x8000173da66b2da9c19599d607c5b689e6b else 0) else (if j = 403 then 0x803ff4ff688ce233b615bed2c7359db1da8 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 346 orth unbiased (346 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 346 orth unbiased (346 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 346 orth unbiased (346 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 14 (fun d => checkPair 346 orth unbiased (346 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 346 pass both released edge tests. -/
theorem checked : Rows 346 347 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row346

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
