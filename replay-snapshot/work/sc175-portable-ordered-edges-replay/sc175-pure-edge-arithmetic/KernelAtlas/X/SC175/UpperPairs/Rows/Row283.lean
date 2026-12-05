import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row283
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 327 then (if j = 295 then 0x800015a64abda647b106525aa97ea49e991 else 0) else (if j < 365 then (if j = 327 then 0x80001d6dfb88e3d261b27d1fda0dc16e213 else 0) else (if j = 365 then 0x800017c9be1e3257eab950180a4e9a8edd8 else 0))) else (if j < 398 then (if j = 379 then 0x803af8a3810055cdc58840af8815bdc7527 else 0) else (if j < 406 then (if j = 398 then 0x800018857564686d1d0ca75645ea5086a1b else 0) else (if j = 406 then 0x8034ec3d907c401ed5b9511117521fdea3e else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 283 orth unbiased (283 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 283 orth unbiased (283 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 283 orth unbiased (283 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 283 orth unbiased (283 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 283 orth unbiased (283 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 283 orth unbiased (283 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 283 orth unbiased (283 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 13 (fun d => checkPair 283 orth unbiased (283 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 283 pass both released edge tests. -/
theorem checked : Rows 283 284 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 13)] (by decide +kernel)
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
end Row283

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
