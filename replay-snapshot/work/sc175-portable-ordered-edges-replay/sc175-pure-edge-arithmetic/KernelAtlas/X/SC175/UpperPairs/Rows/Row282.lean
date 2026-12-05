import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row282
private def orth (j : Nat) : Nat := (if j < 347 then (if j < 334 then (if j = 293 then 0x87fd0ca0ed64ce7ffd71d6cf862632d589b else 0) else (if j = 334 then 0x6d7ffced92d3c9a561f2d84ffe61315c565 else 0)) else (if j < 356 then (if j = 347 then 0x76bffd114fdfcd44f1dee0109d95736d4eb else 0) else (if j < 363 then (if j = 356 then 0xa24015215a4fba0433747196c2b78854b48 else 0) else (if j = 363 then 0xf66b92fbff4abb035594727ad363c742ce0 else 0))))
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j = 393 then 0x803ffca14da47261fd5557601566497c310 else 0) else (if j = 402 then 0x8000177a55650e9c224977dc75924ca4e17 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 282 orth unbiased (282 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 282 orth unbiased (282 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 282 orth unbiased (282 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 282 orth unbiased (282 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 282 orth unbiased (282 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 282 orth unbiased (282 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 282 orth unbiased (282 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 14 (fun d => checkPair 282 orth unbiased (282 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 282 pass both released edge tests. -/
theorem checked : Rows 282 283 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
end Row282

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
