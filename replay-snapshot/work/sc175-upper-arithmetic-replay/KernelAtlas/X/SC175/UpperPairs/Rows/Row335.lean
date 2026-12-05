import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row335
private def orth (j : Nat) : Nat := (if j < 363 then (if j < 356 then (if j = 347 then 0x7efe7e2518ffcf459507eb4e9dae175a07f else 0) else (if j < 360 then (if j = 356 then 0xb940145dbc147845bfe9aa1323d35327343 else 0) else (if j = 360 then 0x873ffe84afec0df545cff9932e61584f0bb else 0))) else (if j < 378 then (if j < 365 then (if j = 363 then 0xeaf32053a248bb77619948fe63a3ff568b7 else 0) else (if j = 365 then 0x87401239624efbf56bbc5c1034d7e82a3c8 else 0)) else (if j < 398 then (if j = 378 then 0x81fcee2d20facab53971ffcd5ddd9556cc5 else 0) else (if j = 398 then 0xc6baae552049fff594c0f28ad583993dd98 else 0))))
private def unbiased (j : Nat) : Nat := (if j < 393 then (if j = 360 then 0x8000173d9361ac8822486d22580a4273615 else 0) else (if j = 393 then 0x803ffc9d2885f3f451477c1666fe6c62af5 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 335 orth unbiased (335 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 335 orth unbiased (335 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 335 orth unbiased (335 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 335 orth unbiased (335 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 9 (fun d => checkPair 335 orth unbiased (335 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 335 pass both released edge tests. -/
theorem checked : Rows 335 336 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 9)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row335

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
