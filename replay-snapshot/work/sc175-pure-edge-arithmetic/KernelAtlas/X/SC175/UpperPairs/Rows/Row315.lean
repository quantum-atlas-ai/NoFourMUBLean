import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row315
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 397 then (if j < 379 then (if j = 332 then 0x803ffc4d838078c25549e24eb39f00761cd else 0) else (if j < 393 then (if j = 379 then 0x803ffd6672337476588bd14be48b30711e8 else 0) else (if j = 393 then 0x803ff50a7d3d30143f3dbc5734915b4b3f1 else 0))) else (if j < 405 then (if j = 397 then 0x8000167e38795e9b6582749c09f1f872631 else 0) else (if j < 406 then (if j = 405 then 0x8000150d6da4a3260b09addb1699f475629 else 0) else (if j = 406 then 0x803e229fb3d1801666c6c47772213965223 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 315 orth unbiased (315 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 315 orth unbiased (315 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 315 orth unbiased (315 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 315 orth unbiased (315 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 315 orth unbiased (315 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 13 (fun d => checkPair 315 orth unbiased (315 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 315 pass both released edge tests. -/
theorem checked : Rows 315 316 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row315

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
