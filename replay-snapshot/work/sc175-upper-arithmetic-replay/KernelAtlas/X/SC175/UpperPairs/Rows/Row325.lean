import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row325
private def orth (j : Nat) : Nat := (if j < 364 then (if j = 330 then 0xd939f55ff9418d2ecd263f3b049942ffced else 0) else (if j < 381 then (if j = 364 then 0xd8fa64e3f73a906f750446bd3430cfffd39 else 0) else (if j = 381 then 0x7ffff4eb9639d40463f22f386309798bf53 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 395 then (if j = 381 then 0x80001a52069fdd67194b70dd7af6286ddca else 0) else (if j < 407 then (if j = 395 then 0x800016393c98286696ac549d19ee7774a19 else 0) else (if j = 407 then 0x80376945d8c3612ae0016c6806b5a877a9c else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 325 orth unbiased (325 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 325 orth unbiased (325 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 325 orth unbiased (325 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 325 orth unbiased (325 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 325 orth unbiased (325 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 3 (fun d => checkPair 325 orth unbiased (325 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 325 pass both released edge tests. -/
theorem checked : Rows 325 326 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row325

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
