import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row265
private def orth (j : Nat) : Nat := (if j < 325 then (if j < 289 then (if j = 279 then 0xf134e5ed2d39bd13a7b83a14f4c3a03ebff else 0) else (if j < 290 then (if j = 289 then 0x65c01469fde2940e009f5554ef40f9f44c3 else 0) else (if j = 290 then 0x8840135d50df0fc67fc363cf9f097133379 else 0))) else (if j < 344 then (if j < 337 then (if j = 325 then 0x6b80140dafe012beb0f7680dbed8f1df162 else 0) else (if j = 337 then 0xdff6e4f126327c05bba752d2d50bff2ef8c else 0)) else (if j < 390 then (if j = 344 then 0x890013194bee92c5f78d5e12bd9543357e0 else 0) else (if j = 390 then 0x8441c3fd5fdcd3a4e3bc5a4f5ffd2351f3a else 0))))
private def unbiased (j : Nat) : Nat := (if j < 337 then (if j = 299 then 0x800019cdb65c251899f0a1e296464e5122d else 0) else (if j = 337 then 0x800015ee2391a3b849cf9d2357d1ae7e9bb else 0))

private theorem window0 : allNat 16 (fun d => checkPair 265 orth unbiased (265 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 265 orth unbiased (265 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 265 orth unbiased (265 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 265 orth unbiased (265 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 265 orth unbiased (265 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 265 orth unbiased (265 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 265 orth unbiased (265 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 265 orth unbiased (265 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 15 (fun d => checkPair 265 orth unbiased (265 + (128 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 265 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 265 266 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 15)] (by decide +kernel)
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
end Row265

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
