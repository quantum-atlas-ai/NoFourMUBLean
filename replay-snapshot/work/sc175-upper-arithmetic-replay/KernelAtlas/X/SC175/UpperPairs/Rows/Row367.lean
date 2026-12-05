import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row367
private def orth (j : Nat) : Nat := (if j = 379 then 0x78192b9ea4005a4aca1eace2c6193f7827c else 0)
private def unbiased (j : Nat) : Nat := (if j < 405 then (if j < 389 then (if j = 383 then 0x803ffd30dc15f1091a2adb17671748460f9 else 0) else (if j < 394 then (if j = 389 then 0x803ffef0ee3aef0621f3ca56c6276652134 else 0) else (if j = 394 then 0x8000182e43701d6905daa15b373a4a771d3 else 0))) else (if j < 406 then (if j = 405 then 0x803ffe784dd18902bf90edad780572554ab else 0) else (if j < 407 then (if j = 406 then 0x8000196a0b81049b328292ac960d3e8e5f2 else 0) else (if j = 407 then 0x803995e708ea4cbc280169160dbaaf65949 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 367 orth unbiased (367 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 367 orth unbiased (367 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 9 (fun d => checkPair 367 orth unbiased (367 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 367 pass both released edge tests. -/
theorem checked : Rows 367 368 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 9)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row367

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
