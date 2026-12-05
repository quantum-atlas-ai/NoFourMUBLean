import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row322
private def orth (j : Nat) : Nat := (if j < 366 then (if j < 358 then (if j = 337 then 0xa441e6d3a84e7d11e123533b6317ff48d16 else 0) else (if j = 358 then 0xb00367fb8e2779c3f53d337ff5037243d73 else 0)) else (if j < 388 then (if j = 366 then 0xdf799553ca40cd6427ff20f7435162783f3 else 0) else (if j = 388 then 0xa10065c3aa3c128f1909317ff44536dd182 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 348 then (if j < 339 then (if j = 333 then 0x803ffe8ddb639ee850f2a06a93aea79c8d3 else 0) else (if j = 339 then 0x800019568a74dd45821a776576ea5e6262a else 0)) else (if j < 358 then (if j = 348 then 0x800015ea106b2af6be6b6260287a866a628 else 0) else (if j = 358 then 0x800016be2469dafb65fe60d999b5ed99625 else 0))) else (if j < 391 then (if j < 385 then (if j = 379 then 0x803c47fe752820affce23416fb7d3fd963e else 0) else (if j = 385 then 0x800014db4274865a66b88ce205ed6f9626c else 0)) else (if j < 398 then (if j = 391 then 0x803f5b7bc90065b471e01bbe99099a3cedb else 0) else (if j = 398 then 0x803ffcb4fb7e60eb3d024ea7a6fb1e709ae else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 322 orth unbiased (322 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 322 orth unbiased (322 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 322 orth unbiased (322 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 322 orth unbiased (322 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 322 orth unbiased (322 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 6 (fun d => checkPair 322 orth unbiased (322 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 322 pass both released edge tests. -/
theorem checked : Rows 322 323 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row322

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
