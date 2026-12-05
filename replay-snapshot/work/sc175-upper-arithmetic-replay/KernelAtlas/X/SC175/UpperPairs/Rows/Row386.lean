import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row386
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 405 then (if j = 404 then 0x8000186a4b775048ae8fa65e990dd375993 else 0) else (if j < 406 then (if j = 405 then 0x800014bcfb97244a3ea74a0ff952cdab20c else 0) else (if j = 406 then 0x8007786116e5801d49e98182cb9a5bb1dc5 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 386 orth unbiased (386 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 6 (fun d => checkPair 386 orth unbiased (386 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 386 pass both released edge tests. -/
theorem checked : Rows 386 387 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row386

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
