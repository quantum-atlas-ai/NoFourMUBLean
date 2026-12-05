import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row374
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 390 then (if j < 378 then (if j < 376 then (if j = 375 then 0x80001911a182eda6699da0a2a8bdf075d5d else 0) else (if j = 376 then 0x803ff991a173988c3d97926d763a525cd8c else 0)) else (if j < 384 then (if j = 378 then 0x803ff6199c7a28e69ac2c3d35ba57a7cd66 else 0) else (if j = 384 then 0x80001b4dca7b1e67e199c25c27f1419c188 else 0))) else (if j < 397 then (if j < 394 then (if j = 390 then 0x803ffa5541c4248351ffc6c969863959e4d else 0) else (if j = 394 then 0x803ff3e301b7156ab129a1d1ac1cbec1197 else 0)) else (if j < 399 then (if j = 397 then 0x803f04c2356f595ffd4a67d7e4c1e6f55f8 else 0) else (if j < 407 then (if j = 399 then 0x803ffbf20c4198c86e4aa468d702306b545 else 0) else (if j = 407 then 0x803e958ffd74194924f28c3ff7894261129 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 374 orth unbiased (374 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 374 orth unbiased (374 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 2 (fun d => checkPair 374 orth unbiased (374 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 374 pass both released edge tests. -/
theorem checked : Rows 374 375 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 2)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row374

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
