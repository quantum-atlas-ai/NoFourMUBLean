import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row334
private def orth (j : Nat) : Nat := (if j < 386 then (if j < 341 then (if j = 335 then 0x86bffe3cdde6a09464d7e2d49fc4d5638d9 else 0) else (if j = 341 then 0x857ff5b8b7e6944fe50448ccdd0cf4e4e45 else 0)) else (if j < 387 then (if j = 386 then 0x8cffc50943ebd1bfc0c1508ceffcdce2d8a else 0) else (if j = 387 then 0x963ffce48fde62c54940cb9aff5cb36d8e2 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 355 then (if j = 341 then 0x800018fa3c6a28e8493e7b2c0859ed83943 else 0) else (if j < 377 then (if j = 355 then 0x8000181ea42b5f8b25e75428376e08a11c6 else 0) else (if j = 377 then 0x800015a6d070e098fdbd5fe6472642965b9 else 0))) else (if j < 402 then (if j = 391 then 0x80001926493b6b95da5383685859967bdd3 else 0) else (if j < 406 then (if j = 402 then 0x8000132e5ca8ca3c1a8e6d9b784a31969f5 else 0) else (if j = 406 then 0x803ff9e1f0b8c03d9d4b732f884d355da7f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 334 orth unbiased (334 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 334 orth unbiased (334 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 334 orth unbiased (334 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 334 orth unbiased (334 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 10 (fun d => checkPair 334 orth unbiased (334 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 334 pass both released edge tests. -/
theorem checked : Rows 334 335 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row334

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
