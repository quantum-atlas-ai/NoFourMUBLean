import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row336
private def orth (j : Nat) : Nat := (if j < 374 then (if j < 364 then (if j = 359 then 0x53c4be1d7e670a5f14f5ffd2643d4ce10fd else 0) else (if j = 364 then 0x7fc0944bff44fae534e27db9f30b9321d8f else 0)) else (if j < 381 then (if j = 374 then 0x62453d050657fe448955ffd584971b51d22 else 0) else (if j < 395 then (if j = 381 then 0x12b7bf1d0df309552d80ffcd3e995f540da else 0) else (if j = 395 then 0x69001e648c61bea43d5df759f2eba749cfc else 0))))
private def unbiased (_ : Nat) : Nat := 0

private theorem window0 : allNat 16 (fun d => checkPair 336 orth unbiased (336 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 336 orth unbiased (336 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 336 orth unbiased (336 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 336 orth unbiased (336 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 8 (fun d => checkPair 336 orth unbiased (336 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 336 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 336 337 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row336

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
