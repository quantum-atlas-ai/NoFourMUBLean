import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row381
private def orth (j : Nat) : Nat := (if j = 384 then 0xc5fbb5188ae9d80507c83e95cffce75af59 else 0)
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 384 then (if j = 382 then 0x800017d61296df150e6b98667881745ce31 else 0) else (if j < 388 then (if j = 384 then 0x80001a42017a23773d81aba6b6d9f168d9c else 0) else (if j = 388 then 0x80001972f3572a93c5ba9beca7bdeb5e573 else 0))) else (if j < 402 then (if j = 391 then 0x803ff611ff1ae638f373899b437eac277fe else 0) else (if j < 404 then (if j = 402 then 0x803ff74ddc70ccd873a53d2cf61d1094356 else 0) else (if j = 404 then 0x803f13ffff50d60a09dd8cbba9453c5f509 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 381 orth unbiased (381 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 11 (fun d => checkPair 381 orth unbiased (381 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 381 pass both released edge tests. -/
theorem checked : Rows 381 382 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row381

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
