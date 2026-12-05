import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row358
private def orth (j : Nat) : Nat := (if j = 364 then 0x8b3ffe39615c4defc0d2eacda47985eb52a else 0)
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 383 then (if j = 373 then 0x800015caad629e0a05f66e26d53de49ea2e else 0) else (if j = 383 then 0x80001751694b234b46928069865956a31ee else 0)) else (if j < 389 then (if j = 385 then 0x8000184a0a7157c8a67a759d85b2499c22d else 0) else (if j < 407 then (if j = 389 then 0x80001ad5816160d7366a7565d7f5ec7e1ed else 0) else (if j = 407 then 0x8015b726b7b21ceba80187e2c6220091de7 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 358 orth unbiased (358 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 358 orth unbiased (358 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 358 orth unbiased (358 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 2 (fun d => checkPair 358 orth unbiased (358 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 358 pass both released edge tests. -/
theorem checked : Rows 358 359 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 2)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row358

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
