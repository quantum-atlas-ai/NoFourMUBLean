import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row339
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 377 then (if j < 368 then (if j = 359 then 0x80001a195783e459a56596dc3801f58b9be else 0) else (if j = 368 then 0x80001831d57c97282ab293e659b5396720a else 0)) else (if j < 379 then (if j = 377 then 0x803ff8ca69b89b3754fc6b1be77e44622ec else 0) else (if j = 379 then 0x803fd62e222118aaa39d7f5a9476a4267ff else 0))) else (if j < 398 then (if j < 387 then (if j = 385 then 0x8000178696b248a4c3069ba89a88e03f28a else 0) else (if j = 387 then 0x803ff82590b2ea754da273e336f61c5a2be else 0)) else (if j < 405 then (if j = 398 then 0x803ff55fda66a1d994b387bc98aced6456f else 0) else (if j = 405 then 0x803ff55d976daf85d2f1ca1f9921375f1e5 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 339 orth unbiased (339 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 339 orth unbiased (339 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 339 orth unbiased (339 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 339 orth unbiased (339 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 5 (fun d => checkPair 339 orth unbiased (339 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 339 pass both released edge tests. -/
theorem checked : Rows 339 340 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 5)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row339

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
