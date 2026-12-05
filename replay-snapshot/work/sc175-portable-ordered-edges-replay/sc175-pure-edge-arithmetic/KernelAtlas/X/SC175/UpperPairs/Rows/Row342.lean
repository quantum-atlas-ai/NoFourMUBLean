import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row342
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 378 then (if j < 370 then (if j = 355 then 0x80001955da551eaa02138c9ba8fa60711b2 else 0) else (if j < 377 then (if j = 370 then 0x803ffd84ef3e3537c972c9de88635d2bccd else 0) else (if j = 377 then 0x800016b640961b37ea0e80e3ca4a4a5bd75 else 0))) else (if j < 401 then (if j < 398 then (if j = 378 then 0x80001755f87d22985a0055dc5bfa0f73e07 else 0) else (if j = 398 then 0x80001a26c3a4e3d71c1e93256a4edc408ed else 0)) else (if j < 403 then (if j = 401 then 0x803ef4312bffd06bc9d26bdd0f7a814211b else 0) else (if j = 403 then 0x803ffb6bc62de53299b03db79d4da24dd65 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 342 orth unbiased (342 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 342 orth unbiased (342 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 342 orth unbiased (342 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 342 orth unbiased (342 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 2 (fun d => checkPair 342 orth unbiased (342 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 342 pass both released edge tests. -/
theorem checked : Rows 342 343 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 2)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row342

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
