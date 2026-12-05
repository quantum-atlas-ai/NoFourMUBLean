import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row268
private def orth (j : Nat) : Nat := (if j < 336 then (if j < 290 then (if j = 287 then 0x7e401e248b51606dcd2fe14af63d37fd112 else 0) else (if j < 302 then (if j = 290 then 0xecb0261cc7ffcd8e654246d86e00fafd4f0 else 0) else (if j = 302 then 0x7a3ce3a7675c5493e3ff417a82918b7634b else 0))) else (if j < 344 then (if j < 339 then (if j = 336 then 0x89401d85144aa30d7cd1cf4bc784f1f3567 else 0) else (if j = 339 then 0x7d3bb4fb5e4f9363c7ff3436f3119e82357 else 0)) else (if j < 390 then (if j = 344 then 0xe82de57517ffcf5df51c64df7c90f3ec0af else 0) else (if j = 390 then 0xf7b0b5fcafffd29e9d033d593f88d4e8922 else 0))))
private def unbiased (j : Nat) : Nat := (if j < 365 then (if j < 327 then (if j = 312 then 0x80001516f5860f6b91d4445e2b6141822eb else 0) else (if j = 327 then 0x803ffc5a356def10ade3289b5b75fdbedd4 else 0)) else (if j < 401 then (if j = 365 then 0x803ff736690a30d48b74321cfc519ab4de7 else 0) else (if j = 401 then 0x803bd8dc01c0ea04a6fd35e48b94cd9c2c0 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 268 orth unbiased (268 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 268 orth unbiased (268 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 268 orth unbiased (268 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 268 orth unbiased (268 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 268 orth unbiased (268 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 268 orth unbiased (268 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 268 orth unbiased (268 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 268 orth unbiased (268 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 12 (fun d => checkPair 268 orth unbiased (268 + (128 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 268 pass both released edge tests. -/
theorem checked : Rows 268 269 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
end Row268

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
