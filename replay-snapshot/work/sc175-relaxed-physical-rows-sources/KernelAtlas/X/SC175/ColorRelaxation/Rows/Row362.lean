import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row362
private def orth (j : Nat) : Nat := (if j < 380 then (if j = 369 then 0x15afa43cfa5afff48f69585114237c447f9 else 0) else (if j = 380 then 0x7f419d6d543fbff4613ceed0b4cb8e4795d else 0))
private def unbiased (j : Nat) : Nat := (if j = 379 then 0x80001a8a7f506707655584e4b8ea455b5b7 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 362 orth unbiased (362 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 362 orth unbiased (362 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 14 (fun d => checkPair 362 orth unbiased (362 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 362 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 362 363 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row362

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
