import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row276
private def orth (j : Nat) : Nat := (if j = 285 then 0x4bc8e335bfe26ed7293479401c1b4450291 else 0)
private def unbiased (j : Nat) : Nat := (if j < 400 then (if j = 327 then 0x800019e8feacad95f97f565069661998ecd else 0) else (if j < 404 then (if j = 400 then 0x803ff27775609e3ec8d75773964d4ed6531 else 0) else (if j = 404 then 0x8000188ca82e161e9b77a347738699b26b8 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 276 orth unbiased (276 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 276 orth unbiased (276 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 276 orth unbiased (276 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 276 orth unbiased (276 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 276 orth unbiased (276 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 276 orth unbiased (276 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 276 orth unbiased (276 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 276 orth unbiased (276 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 4 (fun d => checkPair 276 orth unbiased (276 + (128 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 276 pass both released edge tests. -/
theorem checked : Rows 276 277 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 4)] (by decide +kernel)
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
end Row276

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
