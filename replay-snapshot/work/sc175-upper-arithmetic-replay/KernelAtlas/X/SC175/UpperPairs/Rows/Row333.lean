import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row333
private def orth (j : Nat) : Nat := (if j < 381 then (if j < 374 then (if j = 359 then 0x70001fdd9a420f3e80d3fc0d247144f1d17 else 0) else (if j = 374 then 0x7e401fdd11477b0504ebf41014bfe146904 else 0)) else (if j < 395 then (if j = 381 then 0x17b2dffcf8f99553d4d9f38e8ebe054fc57 else 0) else (if j = 395 then 0x89c41ffd0352b395a113d455a473e64ad27 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 376 then (if j < 357 then (if j < 345 then (if j = 341 then 0x803ff58aba74afb8d4e3ce91f84d4aad197 else 0) else (if j < 349 then (if j = 345 then 0x80001945bb83e73725a9a7d89769e582e0e else 0) else (if j = 349 then 0x803ff5232b65aa6635c4dc0df8695aaed82 else 0))) else (if j < 372 then (if j < 369 then (if j = 357 then 0x800017b5de896d878556c51f6995a26e137 else 0) else (if j = 369 then 0x803ff44de9516de6d72ce4945b517d6e120 else 0)) else (if j < 375 then (if j = 372 then 0x803e04cd8626643ffe6c9117c68d7bf0162 else 0) else (if j = 375 then 0x80001988cd5030496235b54b85ca1795e92 else 0)))) else (if j < 396 then (if j < 386 then (if j = 376 then 0x803e3479ecfba0f66d5e8513cffd8c4f1e9 else 0) else (if j < 392 then (if j = 386 then 0x803ff3b2808b6e0761aec195b6b183af1b4 else 0) else (if j = 392 then 0x8000181d2f6e64c80ec27a1c38662ca7573 else 0))) else (if j < 401 then (if j < 398 then (if j = 396 then 0x803ff5a59a88e9178a67c197eb417e6cd7c else 0) else (if j = 398 then 0x801c3ca9ba9013fe7001d5977a7cf27e5a9 else 0)) else (if j < 402 then (if j = 401 then 0x8000152dadb0e7d7c9d66a584a769387985 else 0) else (if j = 402 then 0x803ffce2d67ad0674d2dec095ae53c64a35 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 333 orth unbiased (333 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 333 orth unbiased (333 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 333 orth unbiased (333 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 333 orth unbiased (333 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 11 (fun d => checkPair 333 orth unbiased (333 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 333 pass both released edge tests. -/
theorem checked : Rows 333 334 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row333

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
