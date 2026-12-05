import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row223
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j < 282 then (if j = 246 then 0x800015e1759527b69a9eb1a148215350a89 else 0) else (if j = 282 then 0x800015dea95b66da5d70aae7e57d6680611 else 0)) else (if j < 405 then (if j = 403 then 0x800018e34b9e95029e0c761f6655daa2a3a else 0) else (if j = 405 then 0x803aec549f778fb9fef4ffddd6e8ea50a3e else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 223 orth unbiased (223 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 223 orth unbiased (223 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 223 orth unbiased (223 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 223 orth unbiased (223 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 223 orth unbiased (223 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 223 orth unbiased (223 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 223 orth unbiased (223 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 223 orth unbiased (223 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 223 orth unbiased (223 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 223 orth unbiased (223 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 223 orth unbiased (223 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 9 (fun d => checkPair 223 orth unbiased (223 + (176 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 223 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 223 224 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 9)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
  · exact window160
  · exact window176
end Row223

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
