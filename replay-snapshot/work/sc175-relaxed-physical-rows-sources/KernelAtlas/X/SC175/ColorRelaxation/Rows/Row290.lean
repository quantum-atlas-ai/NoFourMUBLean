import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row290
private def orth (j : Nat) : Nat := (if j < 304 then (if j = 297 then 0x23b384212be3910ffd2f6c063eacf0cee17 else 0) else (if j < 359 then (if j = 304 then 0x80001e0157dc55c4a134e0521cd0da621c9 else 0) else (if j = 359 then 0x2578f5d4b4eb14effcdf3a0f6d84d5ed238 else 0)))
private def unbiased (_ : Nat) : Nat := 0

private theorem window0 : allNat 16 (fun d => checkPair 290 orth unbiased (290 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 290 orth unbiased (290 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 290 orth unbiased (290 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 290 orth unbiased (290 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 290 orth unbiased (290 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 290 orth unbiased (290 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 290 orth unbiased (290 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 6 (fun d => checkPair 290 orth unbiased (290 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 290 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 290 291 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
end Row290

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
