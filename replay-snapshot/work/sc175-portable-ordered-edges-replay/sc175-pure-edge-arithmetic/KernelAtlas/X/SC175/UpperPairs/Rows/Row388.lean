import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row388
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 397 then (if j = 396 then 0x803ffa12a19cd0b65dc662e09b023684167 else 0) else (if j < 404 then (if j = 397 then 0x803ff5cd53c5df5bf53168ec0575f253b00 else 0) else (if j = 404 then 0x803ffa80f681cf0c2e68622fd6e6f75cd57 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 388 orth unbiased (388 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 4 (fun d => checkPair 388 orth unbiased (388 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 388 pass both released edge tests. -/
theorem checked : Rows 388 389 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row388

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
