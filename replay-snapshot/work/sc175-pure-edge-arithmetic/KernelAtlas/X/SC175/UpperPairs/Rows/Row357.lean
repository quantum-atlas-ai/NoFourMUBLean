import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row357
private def orth (j : Nat) : Nat := (if j = 397 then 0xc625b6bab68398ae686b97593a47ff0097e else 0)
private def unbiased (j : Nat) : Nat := (if j < 373 then (if j < 368 then (if j = 365 then 0x803ff55e2fa3184a55d64413ae9ad373171 else 0) else (if j = 368 then 0x803ff5ed30acd2a78f962453edf1ca7ab01 else 0)) else (if j < 392 then (if j = 373 then 0x8000172ed87adaa905875cdd4879f68ba78 else 0) else (if j < 407 then (if j = 392 then 0x80001a6a0654dca64ab17ba3c67da3a0213 else 0) else (if j = 407 then 0x80378b6173f71f179c0156638e85c570548 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 357 orth unbiased (357 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 357 orth unbiased (357 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 357 orth unbiased (357 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 3 (fun d => checkPair 357 orth unbiased (357 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 357 pass both released edge tests. -/
theorem checked : Rows 357 358 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row357

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
