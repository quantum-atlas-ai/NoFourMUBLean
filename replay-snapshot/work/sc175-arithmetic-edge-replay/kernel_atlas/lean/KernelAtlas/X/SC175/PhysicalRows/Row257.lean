import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row257

private def orth (j : Nat) : Nat := (if j < 189 then (if j < 126 then (if j < 42 then (if j < 24 then (if j < 23 then (if j = 18 then 0x83bff4dbca40d0e4ffb03aba472973243a6 else 0) else (if j = 23 then 0x60c01f4d35d998a64c74ec0b5f9d134f963 else 0)) else (if j < 33 then (if j = 24 then 0x867ff477834192460bb34afb75ed4436b85 else 0) else (if j = 33 then 0x7cfda65d04407c046b8a2bd9e57b72397ff else 0))) else (if j < 86 then (if j < 79 then (if j = 42 then 0xab7b6756ae694ef144c4a10dffca1ed576 else 0) else (if j = 79 then 0x2cb9945522d95374b7ff4795bf11333a3a8 else 0)) else (if j < 120 then (if j = 86 then 0x5a001eb0d1df5a5660c9df912efce04e598 else 0) else (if j = 120 then 0x7fc01e151bda5cf66490f3d02ebd543c939 else 0)))) else (if j < 139 then (if j < 131 then (if j < 130 then (if j = 126 then 0x877ff3c14a4bfa759f8a3a1557cf8c3d74f else 0) else (if j = 130 then 0x823ff6610c3e7ad3bbca37d31573d244baf else 0)) else (if j < 134 then (if j = 131 then 0x2b373530f0d793f4a3ff33956f65454ef84 else 0) else (if j = 134 then 0x2db8a6a5e9d3102d34d4688fdffd11c4141 else 0))) else (if j < 174 then (if j < 159 then (if j = 139 then 0x3af9e4055cd94e057fff47d08f4d8d3a791 else 0) else (if j = 159 then 0x88ff93dfa943d086bf9a44f6a5a5b01abff else 0)) else (if j < 183 then (if j = 174 then 0x6b801d7d4fcfd677a8c1d610be5948401bf else 0) else (if j = 183 then 0x87fff45541363b05a3ba4a90b65fd133f95 else 0))))) else (if j < 280 then (if j < 240 then (if j < 217 then (if j < 205 then (if j = 189 then 0x373893a94bdbcff57fff55d33f6d582b397 else 0) else (if j = 205 then 0x8c7ff2b3794350f83bb153f9343d7927bf7 else 0)) else (if j < 218 then (if j = 217 then 0x8c3ff46d0242fde4a7d02954581fca39760 else 0) else (if j = 218 then 0x843ed3e37332d228239f44bc231d45483ff else 0))) else (if j < 264 then (if j < 253 then (if j = 240 then 0x7ebff651154b39b3d39c2d9805c3844bbaa else 0) else (if j = 253 then 0x3675a4b926ca53d53bf955152ffd3941f1a else 0)) else (if j < 272 then (if j = 264 then 0x1bb77625f1ded81ddc133cda0fe0c7ffcaf else 0) else (if j = 272 then 0x7f3ff503ad2591c66bc739bfa46d154c3c0 else 0)))) else (if j < 313 then (if j < 296 then (if j < 284 then (if j = 280 then 0x20f5063deee1d12dd4764b922ffcf9e5123 else 0) else (if j = 284 then 0x7e032e013ad41d46f465e44f1ffd633f51e else 0)) else (if j < 311 then (if j = 296 then 0x8d7ff5f4d72fbee4d3cc399544ffea2dfe6 else 0) else (if j = 311 then 0x69801ee560dd53f70c71eecddde13b351e0 else 0))) else (if j < 328 then (if j < 314 then (if j = 313 then 0x7f7ff3d11d54fd6433bb18d68963794b737 else 0) else (if j = 314 then 0x8bbff41fcb340d472bbf3b3d05097729be4 else 0)) else (if j < 369 then (if j = 328 then 0x813ff5acb24dbf439fd20f1a77ab89423a2 else 0) else (if j < 396 then (if j = 369 then 0x3539244531e5904537d73f948df17233bff else 0) else (if j = 396 then 0x3c36655540c8d1053fe848d26ffd6854afe else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j < 379 then (if j = 355 then 0x803d6ca1b82f1eca3de8afd4586ac000721 else 0) else (if j = 379 then 0x800017e65b28e16b7615739808be6e84a04 else 0)) else (if j < 406 then (if j = 403 then 0x803ffb136ca0549514c16daeb615ab5eab5 else 0) else (if j = 406 then 0x8036f862d19cc01a560e689bd89206a2dec else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 257 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 257 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 257 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 257 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 257 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 257 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 257 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 257 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 257 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 257 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 257 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 257 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 257 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 257 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 257 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 257 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 257 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 257 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 257 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 257 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 257 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 257 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 257 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 257 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 257 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 257 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 257. -/
theorem checked : Rows 257 258 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row257

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
