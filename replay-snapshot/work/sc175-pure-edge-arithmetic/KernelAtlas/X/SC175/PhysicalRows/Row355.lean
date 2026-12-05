import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row355

private def orth (j : Nat) : Nat := (if j < 146 then (if j < 89 then (if j < 73 then (if j < 61 then (if j = 50 then 0x86bfdf24df5fd02ffcd8f289f351f2ee519 else 0) else (if j = 61 then 0xdcf54ffd0d5ff693e514de12e387fb48d5a else 0)) else (if j < 74 then (if j = 73 then 0x7dbffefd54594cefc4cafb4d23d96ef3510 else 0) else (if j = 74 then 0xf4ac12c3ff5b357419877839514bce42d60 else 0))) else (if j < 133 then (if j < 108 then (if j = 89 then 0x7d3ffec14ccf4cd425f1e2d25f310353d33 else 0) else (if j = 108 then 0xe0721e3116677b538d2affd764534d564d1 else 0)) else (if j < 143 then (if j = 133 then 0xf9f201dbe04efa05c55e633ff203e4498eb else 0) else (if j = 143 then 0xdff63ffd166177635d18ebd5d3dfe14a4f2 else 0)))) else (if j < 246 then (if j < 241 then (if j < 219 then (if j = 146 then 0xe6723ffcfd697542fd4bd996b2d3fc5851e else 0) else (if j = 219 then 0xf8309f78cb6c3d12a92cffd7428fc156cce else 0)) else (if j < 244 then (if j = 241 then 0xea34ef6d035d3cc2e929ffd20373ca50cf8 else 0) else (if j = 244 then 0x833d2ded1b5f0f0ffcfffe0bb5459adccef else 0))) else (if j < 293 then (if j < 262 then (if j = 246 then 0xeb704ffcdc73f5c35d23df9b92c3eb508eb else 0) else (if j = 262 then 0x8e3eeea8f4640bdff918ffcf23719aec0e9 else 0)) else (if j < 363 then (if j = 293 then 0x89bd0e04ae6352cffd19ee4a04c217dc0f0 else 0) else (if j < 385 then (if j = 363 then 0xffeb5173f063b9242d89727eb15fdf4dcdf else 0) else (if j = 385 then 0x75d138677565c0189ab5bb6475f4e3e3cdd else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 257 then (if j < 137 then (if j < 81 then (if j < 28 then (if j < 8 then (if j = 3 then 0x80001a620d6edde7d1ceaf2764bd66ae97f else 0) else (if j = 8 then 0x800014b66e6762b9b2317f28f2ca06ae206 else 0)) else (if j < 52 then (if j = 28 then 0x80001ac65457d8782e0bb92884015db5d60 else 0) else (if j = 52 then 0x80001992196c9ba8b9e9a72785057faf170 else 0))) else (if j < 98 then (if j < 89 then (if j = 81 then 0x8000195552919cca2dbc981fd5c96fb91df else 0) else (if j = 89 then 0x800016a63a83608921c08328236e0aa91e9 else 0)) else (if j < 106 then (if j = 98 then 0x803ffc0869b77031f638c1a0d1f209a69ce else 0) else (if j = 106 then 0x80001522417e600a25f5802932c20bb21ea else 0)))) else (if j < 198 then (if j < 148 then (if j < 147 then (if j = 137 then 0x800018159d9418698627915f45e594b09f9 else 0) else (if j = 147 then 0x803ff476286426774ef1c9a196498ea2119 else 0)) else (if j < 153 then (if j = 148 then 0x800019c95587995986249e9eb60d62af1fa else 0) else (if j = 153 then 0x800016626156e058da7280669379dba8a3a else 0))) else (if j < 232 then (if j < 207 then (if j = 198 then 0x800017cde485a8b82d7d7d66e4264f9edca else 0) else (if j = 207 then 0x8000198a668715390987aaa895255cb0966 else 0)) else (if j < 249 then (if j = 232 then 0x800016b6968024552a2e7a2e2545d58c5e0 else 0) else (if j < 251 then (if j = 249 then 0x8000177d0b9c59cb5235825d76cd8eb3a11 else 0) else (if j = 251 then 0x803ff6e06178b2c75f01ba65073d29b5cf8 else 0)))))) else (if j < 360 then (if j < 342 then (if j < 331 then (if j < 302 then (if j = 257 then 0x803d6afd4586ac000721ca1b82f1eca3de8 else 0) else (if j = 302 then 0x803ff455c49ae9875e4dc8e3761541a953b else 0)) else (if j < 334 then (if j = 331 then 0x80001a453651e6d9c6149c16547231a4e4b else 0) else (if j = 334 then 0x800015428376e08a11c681ea42b5f8b25e7 else 0))) else (if j < 347 then (if j < 344 then (if j = 342 then 0x800018c9ba8fa60711b2955da551eaa0213 else 0) else (if j = 344 then 0x803ff8e5e1a95976b9fb8661828a268e6ce else 0)) else (if j < 356 then (if j = 347 then 0x800015e28c609e093e4b82e81341ccab62b else 0) else (if j = 356 then 0x800018fe5e799849a1929de7c5e177aad73 else 0)))) else (if j < 382 then (if j < 371 then (if j < 370 then (if j = 360 then 0x80001632176d254912127364e4ca3d99a0f else 0) else (if j = 370 then 0x80001935bf766bf799759de7e6fdc580d84 else 0)) else (if j < 373 then (if j = 371 then 0x803ff407188e6892e66bd1d99265a7c8dbe else 0) else (if j = 373 then 0x803ba3fe595999affda96de092c5d4f71df else 0))) else (if j < 397 then (if j < 390 then (if j = 382 then 0x803fffa52c4f9ad59a99e02bd2e524cd0b3 else 0) else (if j = 390 then 0x803ffb75cad41915352c80a14212698aed3 else 0)) else (if j < 402 then (if j = 397 then 0x800015d6938c243ad8d067dc5ade4783591 else 0) else (if j < 406 then (if j = 402 then 0x800019f1895e61b93a198ad7f532569ae49 else 0) else (if j = 406 then 0x803ff55a01a14b3747a18798441d6a853da else 0)))))))

private theorem window0 : allNat 16 (fun d => checkPair 355 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 355 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 355 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 355 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 355 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 355 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 355 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 355 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 355 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 355 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 355 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 355 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 355 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 355 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 355 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 355 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 355 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 355 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 355 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 355 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 355 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 355 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 355 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 355 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 355 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 355 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 355. -/
theorem checked : Rows 355 356 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row355

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
