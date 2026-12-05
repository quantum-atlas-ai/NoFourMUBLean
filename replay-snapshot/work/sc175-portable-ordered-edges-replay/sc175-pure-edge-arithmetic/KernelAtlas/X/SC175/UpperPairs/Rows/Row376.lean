import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row376
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 387 then (if j = 377 then 0x803ff89ebd6ae4a8910386e236d272c2493 else 0) else (if j < 389 then (if j = 387 then 0x803ff6dde94e330889d583e3d74a74d102b else 0) else (if j = 389 then 0x803ffd174921d4e556481aba6961a2526ac else 0))) else (if j < 395 then (if j = 391 then 0x800015aa8e76654a1d545525f926689394e else 0) else (if j < 400 then (if j = 395 then 0x803ff6528f632c15ce1d9cda77757cd7931 else 0) else (if j = 400 then 0x800012cab79c281b6ccb42a9a9c29da34c2 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 376 orth unbiased (376 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 376 orth unbiased (376 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 376 pass both released edge tests. -/
theorem checked : Rows 376 377 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row376

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
