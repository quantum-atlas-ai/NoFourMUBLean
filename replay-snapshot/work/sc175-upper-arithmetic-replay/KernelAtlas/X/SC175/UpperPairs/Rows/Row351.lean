import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row351
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 401 then (if j < 398 then (if j = 382 then 0x803ff44527d35dc55f4963d68cd15e4276e else 0) else (if j = 398 then 0x8038ed867465d6fc9001e5d2d4c97e6aae3 else 0)) else (if j < 403 then (if j = 401 then 0x8000180555a49b4642d27b5f1a699f5d274 else 0) else (if j < 404 then (if j = 403 then 0x80001b8726565364f62d8425949182ab245 else 0) else (if j = 404 then 0x803d9f80c4a38019fa4ffe2c4665374216c else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 351 orth unbiased (351 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 351 orth unbiased (351 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 351 orth unbiased (351 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 9 (fun d => checkPair 351 orth unbiased (351 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 351 pass both released edge tests. -/
theorem checked : Rows 351 352 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 9)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row351

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
