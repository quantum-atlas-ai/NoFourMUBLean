import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row362
private def orth (j : Nat) : Nat := (if j < 380 then (if j = 369 then 0x15afa43cfa5afff48f69585114237c447f9 else 0) else (if j = 380 then 0x7f419d6d543fbff4613ceed0b4cb8e4795d else 0))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 379 then (if j = 373 then 0x803ff5226e57a2195e758a5adb9a794b59e else 0) else (if j < 389 then (if j = 379 then 0x80001a8a7f506707655584e4b8ea455b5b7 else 0) else (if j = 389 then 0x803ff6d17e85b904eded3eeeb21bd09b558 else 0))) else (if j < 400 then (if j < 392 then (if j = 391 then 0x80001ad97b31b077e609939574fe6e96654 else 0) else (if j = 392 then 0x803928098f72566507ff755706d1bb6c79a else 0)) else (if j < 403 then (if j = 400 then 0x800018a5a05ae9d975d29056f5c25791e42 else 0) else (if j = 403 then 0x803ff64710971d73a2439cd7448248c05b0 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 362 orth unbiased (362 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 362 orth unbiased (362 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 14 (fun d => checkPair 362 orth unbiased (362 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 362 pass both released edge tests. -/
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

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
