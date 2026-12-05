import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row377

private def orth (j : Nat) : Nat := (if j < 143 then (if j < 108 then (if j < 74 then (if j = 61 then 0xd4fbaf4cf632bb95b149dd511457ff3e16d else 0) else (if j < 89 then (if j = 74 then 0xe76e136fff4035958d6a6077a3d3dc33168 else 0) else (if j = 89 then 0x743ffe0d05f507455dd9ee913f29264dd0b else 0))) else (if j < 133 then (if j = 108 then 0xd275ecd50d48bf04e974ffd485a71b4b508 else 0) else (if j < 137 then (if j = 133 then 0xed34f26bfe29ba97215245fe7447ff3e4f9 else 0) else (if j = 137 then 0xedb1f3a7ff3df8b50156653c54079f30d44 else 0)))) else (if j < 246 then (if j < 219 then (if j = 143 then 0xdcfe0fb0ed32bee4954af59184c3ff38901 else 0) else (if j < 241 then (if j = 219 then 0xeb354e18ae4d7ff49174fe55140f804d8fe else 0) else (if j = 241 then 0xdcb98e4cf9373ff4c168fe10949f9c4851c else 0))) else (if j < 363 then (if j = 246 then 0xeeb74fb0a250fc14894be9d7f3afff404f0 else 0) else (if j < 385 then (if j = 363 then 0xf2adf247ff40f935a1715c3c03bbea40cf4 else 0) else (if j = 385 then 0x939538df725f8019f65bc2e796c8c3d30bb else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 249 then (if j < 106 then (if j < 50 then (if j < 8 then (if j = 3 then 0x800018b21e8c5c18c99275aa09e5928915b else 0) else (if j < 28 then (if j = 8 then 0x800015965364a5f90e1455ac57261a8a5d9 else 0) else (if j = 28 then 0x800019264e7c1798d1cd7eead9498b8f53e else 0))) else (if j < 73 then (if j < 52 then (if j = 50 then 0x8000160281915ec6064c5f6e19bdc9619e4 else 0) else (if j = 52 then 0x8000178e278adae985bc6c69ea09b388d5a else 0)) else (if j < 81 then (if j = 73 then 0x80001716068566b719ee5bab390a0c6c5e0 else 0) else (if j = 81 then 0x8000194d77919d092dd5786359597698dbb else 0)))) else (if j < 198 then (if j < 148 then (if j < 146 then (if j = 106 then 0x80001602187c63d97ddb5a6c071a1c8f1ba else 0) else (if j = 146 then 0x800016326e9cdcb70e0469aaa9f16f83db6 else 0)) else (if j < 153 then (if j = 148 then 0x800019ad798b59c88e317de2b9a96b8d1d5 else 0) else (if j = 153 then 0x8000170a485464383a5557aa3799f48560f else 0))) else (if j < 232 then (if j < 207 then (if j = 198 then 0x80001851c680ebf7bd7556aaf816557d9a7 else 0) else (if j = 207 then 0x8000180e64a9d4e9b1386cab9a69928ad3e else 0)) else (if j < 244 then (if j = 232 then 0x80001622a589e3d4c63f54afd961f2639d8 else 0) else (if j = 244 then 0x8000179e137726f60e3857ed08c1ff70de0 else 0))))) else (if j < 347 then (if j < 299 then (if j < 293 then (if j < 262 then (if j = 249 then 0x800017a1309e593a5e46715f78cd84a59f7 else 0) else (if j = 262 then 0x8000174dbc89e5876a185e69b93df76d5f1 else 0)) else (if j < 298 then (if j = 293 then 0x800016b26f8a1d35d67662ad7969b8671f1 else 0) else (if j = 298 then 0x8000191691a161e4457656a95949e67e5df else 0))) else (if j < 339 then (if j < 334 then (if j = 299 then 0x803ff705d36c6f9ac5118c61081db18b9d9 else 0) else (if j = 334 then 0x800015fe6472642965b95a6d070e098fdbd else 0)) else (if j < 342 then (if j = 339 then 0x803ff6b1be77e44622ec8ca69b89b3754fc else 0) else (if j = 342 then 0x8000180e3ca4a4a5bd756b640961b37ea0e else 0)))) else (if j < 376 then (if j < 370 then (if j < 356 then (if j = 347 then 0x80001682755c62089e335beb2749e289a04 else 0) else (if j = 356 then 0x80001716629e587a2d4f6669ca4dae8a561 else 0)) else (if j < 371 then (if j = 370 then 0x800019da0b7fa8c675578d28195a0c60d65 else 0) else (if j = 371 then 0x803ff54ed77cab43b244b75a069dc89bda6 else 0))) else (if j < 397 then (if j < 390 then (if j = 376 then 0x803ff86e236d272c249389ebd6ae4a89103 else 0) else (if j = 390 then 0x803ffc4d9ac2d7e6254065e114eadb7b256 else 0)) else (if j < 403 then (if j = 397 then 0x800013ce819e67bbd8a14621cb66ae7b558 else 0) else (if j = 403 then 0x803ff799fbffd1351dc75021cf06035d56b else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 377 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 377 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 377 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 377 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 377 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 377 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 377 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 377 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 377 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 377 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 377 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 377 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 377 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 377 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 377 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 377 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 377 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 377 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 377 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 377 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 377 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 377 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 377 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 377 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 377 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 377 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 377. -/
theorem checked : Rows 377 378 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row377

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
