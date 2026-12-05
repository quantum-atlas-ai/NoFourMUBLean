import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row354
private def orth (j : Nat) : Nat := (if j = 384 then 0x7cffde2905ffcb25b554f98ece2d7b4d4f3 else 0)
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 376 then (if j < 365 then (if j = 363 then 0x803ffa8e4c52dc188de26522a8e67345281 else 0) else (if j = 365 then 0x803ffa25be6ce1966a53719196c68678b09 else 0)) else (if j < 379 then (if j = 376 then 0x803ff5aa708c2df9dc9f8dd0f8219da4a82 else 0) else (if j < 382 then (if j = 379 then 0x803f375a050078dc0d954913ca835e28aff else 0) else (if j = 382 then 0x800018856e60afc77e139753a701fe83e9a else 0)))) else (if j < 400 then (if j < 394 then (if j = 386 then 0x803c64615afe1e37e5ba5a9a0ffdd23c235 else 0) else (if j = 394 then 0x803ff71f7d5f49091a69232967f61751386 else 0)) else (if j < 406 then (if j = 400 then 0x803d7319c9a6bff7510449e4f387e6769e9 else 0) else (if j < 407 then (if j = 406 then 0x80001aee56a184a87203a9e6d8e8fe60e31 else 0) else (if j = 407 then 0x803db6a6498395cf44d249d6a4d611ffe2a else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 354 orth unbiased (354 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 354 orth unbiased (354 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 354 orth unbiased (354 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 6 (fun d => checkPair 354 orth unbiased (354 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 354 pass both released edge tests. -/
theorem checked : Rows 354 355 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row354

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
