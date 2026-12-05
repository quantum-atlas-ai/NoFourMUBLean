import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row333

private def orth (j : Nat) : Nat := (if j < 193 then (if j < 104 then (if j < 72 then (if j < 57 then (if j = 22 then 0x8e82dffd33517394b522de92b4cbd35290b else 0) else (if j = 57 then 0x18ef4ffce8dbd4148148e5945ed994410d7 else 0)) else (if j < 94 then (if j = 72 then 0x78001ff19241136dccc5f10b150d59e7952 else 0) else (if j = 94 then 0x8a80cffd424ad2cd750be90e63f995ec930 else 0))) else (if j < 151 then (if j < 122 then (if j = 104 then 0x97c31ffd0f3ad8eea8cfec81558dfee0d55 else 0) else (if j = 122 then 0xa1099ffd4059aca5952cba95a4e3e74e963 else 0)) else (if j < 158 then (if j = 151 then 0x7ec01ffd513792aea8fef148d54d87f64fb else 0) else (if j = 158 then 0x9805bffd5a4d2fe55120cd50d57be649d54 else 0)))) else (if j < 359 then (if j < 263 then (if j < 259 then (if j = 193 then 0xaad8fe4d5f2d213b559ffd06ee57d51c7e else 0) else (if j = 259 then 0x95026ffd32523664f8e3ea8ef507d046d3b else 0)) else (if j < 275 then (if j = 263 then 0x146e6ffcffea92a3d13bea8fbfa59b488b4 else 0) else (if j = 275 then 0x7e823ffd444af3e56cf8e111059bc043d38 else 0))) else (if j < 381 then (if j < 374 then (if j = 359 then 0x70001fdd9a420f3e80d3fc0d247144f1d17 else 0) else (if j = 374 then 0x7e401fdd11477b0504ebf41014bfe146904 else 0)) else (if j < 395 then (if j = 381 then 0x17b2dffcf8f99553d4d9f38e8ebe054fc57 else 0) else (if j = 395 then 0x89c41ffd0352b395a113d455a473e64ad27 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 330 then (if j < 218 then (if j < 180 then (if j < 157 then (if j < 105 then (if j = 83 then 0x80001a39e8801df8a980b95b1945448f598 else 0) else (if j = 105 then 0x80001ac9997fdac7ce17d1d2ba3d1c791ff else 0)) else (if j < 168 then (if j = 157 then 0x80001b4a00701ed711bdcc19989d25921a3 else 0) else (if j = 168 then 0x80001aa60c709c775decc51af8954493189 else 0))) else (if j < 197 then (if j < 184 then (if j = 180 then 0x800018962a941959856baf5cb9c15b8c57c else 0) else (if j = 184 then 0x800019c5b7859ae79e2dc0d24a1d477a623 else 0)) else (if j < 211 then (if j = 197 then 0x800019158e9818183a3fbad09a314e80e2e else 0) else (if j = 211 then 0x80001b49dd775e1689f2cc93ca613a709fd else 0)))) else (if j < 308 then (if j < 224 then (if j < 222 then (if j = 218 then 0x803ff9921a721847be46d89fc879c961137 else 0) else (if j = 222 then 0x800019113e9b953a2e32bf0fea012d8fa1c else 0)) else (if j < 261 then (if j = 224 then 0x80001a123388162889a5c15bd9293d91572 else 0) else (if j = 261 then 0x80001592655c9f795a79991a5749a18a25c else 0))) else (if j < 317 then (if j < 314 then (if j = 308 then 0x803ffa8d6e6198ecc1aa9f29e71a364d5b5 else 0) else (if j = 314 then 0x803ffb9a0956d4094a24b4639826305795f else 0)) else (if j < 322 then (if j = 317 then 0x803d33a21b611b3ffdc78653e551a2f9dcb else 0) else (if j = 322 then 0x803ffa06a93aea79c8d3e8ddb639ee850f2 else 0))))) else (if j < 375 then (if j < 349 then (if j < 341 then (if j < 331 then (if j = 330 then 0x80001a29af8dd517f244a5d5e9b96f7e635 else 0) else (if j = 331 then 0x803ffe4eb77b9286f4e3f7c74b88fa5d65b else 0)) else (if j < 345 then (if j = 341 then 0x803ff58aba74afb8d4e3ce91f84d4aad197 else 0) else (if j = 345 then 0x80001945bb83e73725a9a7d89769e582e0e else 0))) else (if j < 369 then (if j < 357 then (if j = 349 then 0x803ff5232b65aa6635c4dc0df8695aaed82 else 0) else (if j = 357 then 0x800017b5de896d878556c51f6995a26e137 else 0)) else (if j < 372 then (if j = 369 then 0x803ff44de9516de6d72ce4945b517d6e120 else 0) else (if j = 372 then 0x803e04cd8626643ffe6c9117c68d7bf0162 else 0)))) else (if j < 396 then (if j < 386 then (if j < 376 then (if j = 375 then 0x80001988cd5030496235b54b85ca1795e92 else 0) else (if j = 376 then 0x803e3479ecfba0f66d5e8513cffd8c4f1e9 else 0)) else (if j < 392 then (if j = 386 then 0x803ff3b2808b6e0761aec195b6b183af1b4 else 0) else (if j = 392 then 0x8000181d2f6e64c80ec27a1c38662ca7573 else 0))) else (if j < 401 then (if j < 398 then (if j = 396 then 0x803ff5a59a88e9178a67c197eb417e6cd7c else 0) else (if j = 398 then 0x801c3ca9ba9013fe7001d5977a7cf27e5a9 else 0)) else (if j < 402 then (if j = 401 then 0x8000152dadb0e7d7c9d66a584a769387985 else 0) else (if j = 402 then 0x803ffce2d67ad0674d2dec095ae53c64a35 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 333 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 333 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 333 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 333 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 333 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 333 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 333 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 333 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 333 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 333 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 333 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 333 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 333 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 333 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 333 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 333 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 333 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 333 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 333 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 333 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 333 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 333 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 333 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 333 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 333 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 333 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 333. -/
theorem checked : Rows 333 334 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row333

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
