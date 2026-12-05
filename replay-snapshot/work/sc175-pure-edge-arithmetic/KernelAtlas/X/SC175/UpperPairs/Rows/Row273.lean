import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row273
private def orth (j : Nat) : Nat := (if j < 407 then (if j = 384 then 0x75f94d8adb7a9344c973cdb7b5ba4d64801 else 0) else (if j = 407 then 0x601df6d2a9b79b2c440184634b3ae635d2f else 0))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 368 then (if j = 298 then 0x800019338da91911f97493b7da718839d2a else 0) else (if j < 375 then (if j = 368 then 0x803cd71e7f2f911ffded4a37f789e5adcdc else 0) else (if j = 375 then 0x803ff3b04ec8a895afb06c5c5e34c844324 else 0))) else (if j < 401 then (if j < 398 then (if j = 385 then 0x803df3c7c162001d12814b715679ffd00e1 else 0) else (if j = 398 then 0x803f25f6bb23364f60015e9f3d0794314f9 else 0)) else (if j < 406 then (if j = 401 then 0x8001e40401be29996f1257161996219127a else 0) else (if j = 406 then 0x800016a256c74b8d2ce35aee09860d974eb else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 273 orth unbiased (273 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 273 orth unbiased (273 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 273 orth unbiased (273 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 273 orth unbiased (273 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 273 orth unbiased (273 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 273 orth unbiased (273 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 273 orth unbiased (273 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 273 orth unbiased (273 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 7 (fun d => checkPair 273 orth unbiased (273 + (128 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 273 pass both released edge tests. -/
theorem checked : Rows 273 274 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 7)] (by decide +kernel)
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
end Row273

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
