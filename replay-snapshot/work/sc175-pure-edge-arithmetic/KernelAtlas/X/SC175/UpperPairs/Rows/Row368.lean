import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row368
private def orth (j : Nat) : Nat := (if j = 397 then 0x9cc067cac0a22f361c4bcd001c8ed350993 else 0)
private def unbiased (j : Nat) : Nat := (if j < 394 then (if j < 388 then (if j < 383 then (if j = 373 then 0x800015bda78ca449f9f65bd3396a239867f else 0) else (if j = 383 then 0x803ffd9d3c2eec8789f8c70fb36f218cdbb else 0)) else (if j < 393 then (if j = 388 then 0x800015969e8ea6c661c0521e363a21cfde7 else 0) else (if j = 393 then 0x80298b54d58ebff5a0b57315d4322db76c1 else 0))) else (if j < 403 then (if j < 396 then (if j = 394 then 0x80001975824fe19a1e42a55104767c9a658 else 0) else (if j = 396 then 0x803ff80abff280eb04a662cc6cb6d29415f else 0)) else (if j < 406 then (if j = 403 then 0x802997b39a879510070a730ee4be3bb92f8 else 0) else (if j < 407 then (if j = 406 then 0x800019be3563870aaeb29debf4e51196627 else 0) else (if j = 407 then 0x803ff69b8fd1036b547d60cbad52e48357f else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 368 orth unbiased (368 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 368 orth unbiased (368 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 8 (fun d => checkPair 368 orth unbiased (368 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 368 pass both released edge tests. -/
theorem checked : Rows 368 369 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row368

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
