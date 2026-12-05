import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row350
private def orth (j : Nat) : Nat := (if j = 406 then 0x602966a506c3401e82a4570f551abdcfa6f else 0)
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j < 402 then (if j = 392 then 0x803bde4e86006774824f18f58c2a8463529 else 0) else (if j = 402 then 0x803ff52f9c4e05be2dfc44b35731becf4f2 else 0)) else (if j < 404 then (if j = 403 then 0x8038961bff9e5510de799b77b58197509df else 0) else (if j < 407 then (if j = 404 then 0x8000181a086ecf0bb25c7e19960a95975fc else 0) else (if j = 407 then 0x8000136d1eb1efbcd111308c8a52a2ae687 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 350 orth unbiased (350 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 350 orth unbiased (350 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 350 orth unbiased (350 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 10 (fun d => checkPair 350 orth unbiased (350 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 350 pass both released edge tests. -/
theorem checked : Rows 350 351 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row350

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
