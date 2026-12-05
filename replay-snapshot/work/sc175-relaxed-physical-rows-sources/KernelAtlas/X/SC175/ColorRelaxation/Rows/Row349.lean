import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row349
private def orth (j : Nat) : Nat := (if j < 376 then (if j < 362 then (if j = 356 then 0xd8f6d2d7a1759723bb75503ff395364c376 else 0) else (if j = 362 then 0x7341765fca4db7c3391f4d7823efff4f512 else 0)) else (if j < 399 then (if j = 376 then 0xd7b3d44bfb4a562d5d125474e4fce7ffd3c else 0) else (if j = 399 then 0xe739b39bf63dd30fbd0d3dfff4d506f60f8 else 0)))
private def unbiased (j : Nat) : Nat := (if j = 393 then 0x803ffb0d1ba4eab6ed2a73abb6491d752f4 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 349 orth unbiased (349 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 349 orth unbiased (349 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 349 orth unbiased (349 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 11 (fun d => checkPair 349 orth unbiased (349 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 349 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 349 350 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row349

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
