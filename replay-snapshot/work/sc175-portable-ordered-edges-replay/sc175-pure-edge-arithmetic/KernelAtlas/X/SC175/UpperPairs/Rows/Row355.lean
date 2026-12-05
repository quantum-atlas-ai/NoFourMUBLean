import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row355
private def orth (j : Nat) : Nat := (if j < 385 then (if j = 363 then 0xffeb5173f063b9242d89727eb15fdf4dcdf else 0) else (if j = 385 then 0x75d138677565c0189ab5bb6475f4e3e3cdd else 0))
private def unbiased (j : Nat) : Nat := (if j < 382 then (if j < 370 then (if j < 360 then (if j = 356 then 0x800018fe5e799849a1929de7c5e177aad73 else 0) else (if j = 360 then 0x80001632176d254912127364e4ca3d99a0f else 0)) else (if j < 371 then (if j = 370 then 0x80001935bf766bf799759de7e6fdc580d84 else 0) else (if j < 373 then (if j = 371 then 0x803ff407188e6892e66bd1d99265a7c8dbe else 0) else (if j = 373 then 0x803ba3fe595999affda96de092c5d4f71df else 0)))) else (if j < 397 then (if j < 390 then (if j = 382 then 0x803fffa52c4f9ad59a99e02bd2e524cd0b3 else 0) else (if j = 390 then 0x803ffb75cad41915352c80a14212698aed3 else 0)) else (if j < 402 then (if j = 397 then 0x800015d6938c243ad8d067dc5ade4783591 else 0) else (if j < 406 then (if j = 402 then 0x800019f1895e61b93a198ad7f532569ae49 else 0) else (if j = 406 then 0x803ff55a01a14b3747a18798441d6a853da else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 355 orth unbiased (355 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 355 orth unbiased (355 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 355 orth unbiased (355 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 5 (fun d => checkPair 355 orth unbiased (355 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 355 pass both released edge tests. -/
theorem checked : Rows 355 356 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 5)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row355

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
