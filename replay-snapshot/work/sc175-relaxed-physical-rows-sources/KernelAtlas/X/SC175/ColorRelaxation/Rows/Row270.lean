import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row270
private def orth (j : Nat) : Nat := (if j < 325 then (if j < 290 then (if j = 279 then 0xe5fa4f5d25373e73f145ec105443ff508fa else 0) else (if j < 299 then (if j = 290 then 0xa4822d454dffcc76e4e3d38d7de6404590d else 0) else (if j = 299 then 0x6a7ff4f38122f937fd2747b43673c51f5c0 else 0))) else (if j < 358 then (if j < 337 then (if j = 325 then 0x7c3ff40fa042f9f6192d5eb854a3ac2d179 else 0) else (if j = 337 then 0xc8f89ed53d417805c118cd12e4a7ff43569 else 0)) else (if j < 390 then (if j = 358 then 0xc0bf9e399f28bff58ccefe8ce72b8f2594a else 0) else (if j = 390 then 0x92c28d8961ffc7b5b955e9ca9ee18d4ed30 else 0))))
private def unbiased (j : Nat) : Nat := (if j < 327 then (if j = 279 then 0x8000163de1aa1bd63e9c599cfafdd967296 else 0) else (if j = 327 then 0x803ff93e547be0848e438edd4c2e1c459b4 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 270 orth unbiased (270 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 270 orth unbiased (270 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 270 orth unbiased (270 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 270 orth unbiased (270 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 270 orth unbiased (270 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 270 orth unbiased (270 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 270 orth unbiased (270 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 270 orth unbiased (270 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 10 (fun d => checkPair 270 orth unbiased (270 + (128 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 270 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 270 271 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
end Row270

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
