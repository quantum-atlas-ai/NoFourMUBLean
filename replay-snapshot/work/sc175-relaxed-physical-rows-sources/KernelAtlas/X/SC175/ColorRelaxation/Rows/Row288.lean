import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row288
private def orth (j : Nat) : Nat := (if j < 339 then (if j < 337 then (if j = 302 then 0x6dd37104f88b1f95a7598b1fad41ffcbe else 0) else (if j = 337 then 0xb70396c3535e3db0c579643b9297ff42909 else 0)) else (if j < 388 then (if j = 339 then 0x83264395bf0c71ffd6450d53ed5aae387d else 0) else (if j = 388 then 0xa78665e2f152544f9525483ff4e543b7987 else 0)))
private def unbiased (_ : Nat) : Nat := 0

private theorem window0 : allNat 16 (fun d => checkPair 288 orth unbiased (288 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 288 orth unbiased (288 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 288 orth unbiased (288 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 288 orth unbiased (288 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 288 orth unbiased (288 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 288 orth unbiased (288 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 288 orth unbiased (288 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 8 (fun d => checkPair 288 orth unbiased (288 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 288 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 288 289 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 8)] (by decide +kernel)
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
end Row288

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
