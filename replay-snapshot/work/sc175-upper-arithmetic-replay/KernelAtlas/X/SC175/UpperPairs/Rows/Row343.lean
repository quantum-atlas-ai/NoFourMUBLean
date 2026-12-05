import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row343
private def orth (j : Nat) : Nat := (if j < 380 then (if j = 349 then 0x5f4012ebc54376f639765b3c23ab9a49d26 else 0) else (if j = 380 then 0x5b01bfbd344a74b4dd32ced1748fff4b95e else 0))
private def unbiased (j : Nat) : Nat := (if j < 396 then (if j < 386 then (if j < 380 then (if j = 379 then 0x80001ad6fa1466ba3d06832548a20e6adbf else 0) else (if j = 380 then 0x8000152ec0811e9925bf802748b156939bc else 0)) else (if j < 391 then (if j = 386 then 0x8000178d0faf1e0a31e57d1d88a18ca31f4 else 0) else (if j = 391 then 0x80001b25b60b7b1769c991d716122696a45 else 0))) else (if j < 401 then (if j < 400 then (if j = 396 then 0x80001ad250a4d0c931119d63a8b95696574 else 0) else (if j = 400 then 0x80001619bd6caebb494e99188701c39962d else 0)) else (if j < 403 then (if j = 401 then 0x803f5276c38a9df73ac8a0fff7c8bb7a8e7 else 0) else (if j < 407 then (if j = 403 then 0x803ff59fd59bde40d23ec5d5c569b0b49b0 else 0) else (if j = 407 then 0x800018de9aa458eacc5d81e3a9619590991 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 343 orth unbiased (343 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 343 orth unbiased (343 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 343 orth unbiased (343 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 343 orth unbiased (343 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 1 (fun d => checkPair 343 orth unbiased (343 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 343 pass both released edge tests. -/
theorem checked : Rows 343 344 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row343

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
