import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row328
private def orth (j : Nat) : Nat := (if j < 363 then (if j = 356 then 0x6bc01f595be41575b879d6d07e2e333f4e4 else 0) else (if j = 363 then 0x1eb6fffd2143d5fed8bbf1c2a5edaae1965 else 0))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 372 then (if j = 365 then 0x800016d6452da96796d57ade2701c989684 else 0) else (if j < 376 then (if j = 372 then 0x80001b8db73ea397c242ad1e282146995b7 else 0) else (if j = 376 then 0x800019714a9b9c5a9183a695c9414993a22 else 0))) else (if j < 393 then (if j = 392 then 0x803ffca4f36054a54bc88dadb736325ed75 else 0) else (if j < 401 then (if j = 393 then 0x803c887d7c627ff31219b5d6fb857c7099a else 0) else (if j = 401 then 0x803ff464a7e298f9d2b395d0563a0d7732d else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 328 orth unbiased (328 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 328 orth unbiased (328 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 328 orth unbiased (328 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 328 orth unbiased (328 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 328 orth unbiased (328 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 328 pass both released edge tests. -/
theorem checked : Rows 328 329 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row328

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
