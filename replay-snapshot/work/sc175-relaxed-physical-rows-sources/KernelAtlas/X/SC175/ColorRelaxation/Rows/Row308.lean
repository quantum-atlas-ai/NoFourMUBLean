import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row308
private def orth (j : Nat) : Nat := (if j < 346 then (if j = 343 then 0x78c01ec50a4614bf8501f3963488e4f58f3 else 0) else (if j < 356 then (if j = 346 then 0x79401e4d1a4ecf4f9141f39c83cd00e08f5 else 0) else (if j = 356 then 0x1e722458f5de4faeb9d45811ce5920ffcd0 else 0)))
private def unbiased (j : Nat) : Nat := (if j = 379 then 0x80001702c453a14b354d64a278ca418e19b else 0)

private theorem window0 : allNat 16 (fun d => checkPair 308 orth unbiased (308 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 308 orth unbiased (308 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 308 orth unbiased (308 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 308 orth unbiased (308 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 308 orth unbiased (308 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 308 orth unbiased (308 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 4 (fun d => checkPair 308 orth unbiased (308 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 308 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 308 309 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
end Row308

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
