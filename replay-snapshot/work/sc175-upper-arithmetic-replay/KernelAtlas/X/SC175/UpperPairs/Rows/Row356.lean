import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row356
private def orth (j : Nat) : Nat := (if j = 361 then 0x658315dd1ff393c49b3a45d4cc555a4bfff else 0)
private def unbiased (j : Nat) : Nat := (if j < 387 then (if j < 385 then (if j = 377 then 0x800016669ca4dae8a561716629e587a2d4f else 0) else (if j < 386 then (if j = 385 then 0x803803af1fd800186e7b9e106d4a527a0f6 else 0) else (if j = 386 then 0x800018352da663f99d8984dd683204a0984 else 0))) else (if j < 403 then (if j < 392 then (if j = 387 then 0x800014a5cdb1a4579a1961e58a8d8cae53a else 0) else (if j = 392 then 0x803dda218e34fff2fa5a4bd8194fdf938d0 else 0)) else (if j < 407 then (if j = 403 then 0x803ff9fbd558de21222147167b29f3bbdd1 else 0) else (if j = 407 then 0x803aba5eaf67de1ce8019bded8d5a3c8caa else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 356 orth unbiased (356 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 356 orth unbiased (356 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 356 orth unbiased (356 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 4 (fun d => checkPair 356 orth unbiased (356 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 356 pass both released edge tests. -/
theorem checked : Rows 356 357 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row356

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
