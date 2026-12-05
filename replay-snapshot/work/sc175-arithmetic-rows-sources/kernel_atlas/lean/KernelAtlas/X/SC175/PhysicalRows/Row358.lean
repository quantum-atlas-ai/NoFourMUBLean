import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row358

private def orth (j : Nat) : Nat := (if j < 184 then (if j < 105 then (if j < 45 then (if j < 6 then (if j = 4 then 0x247c81ad189ef893cb8822d484efd148bff else 0) else (if j < 12 then (if j = 6 then 0x38fc4e710e61fcf2e946ffd3d3937c5c4f2 else 0) else (if j = 12 then 0x3c3e4f48cb717c823d47ffda837ba156081 else 0))) else (if j < 70 then (if j = 45 then 0x55c2735bff4bf474ed7965f612bfdc3f580 else 0) else (if j < 100 then (if j = 70 then 0x590013c3e948b7048972787a432f7341139 else 0) else (if j = 100 then 0x3539f2b54fa673836758291a2433ff52b64 else 0)))) else (if j < 157 then (if j < 118 then (if j = 105 then 0x873bbd71445d4dfffd0cf50dc56986dbd00 else 0) else (if j < 145 then (if j = 118 then 0x31bd3ffcfa69b873011ae7d8e3cbf34a0c6 else 0) else (if j = 145 then 0x38ba2f750f6535e37944d194d32bff57149 else 0))) else (if j < 168 then (if j = 157 then 0x8a7ffd451bd6cd143e59f8551d609973910 else 0) else (if j < 172 then (if j = 168 then 0x93fffde8ebd61363c21ddf17cdc1186e0c9 else 0) else (if j = 172 then 0x7600120bec66b62459805c3d3217c057919 else 0))))) else (if j < 225 then (if j < 211 then (if j < 197 then (if j = 184 then 0x8afd9d14f86411dffd16e1cba5d1ddd810e else 0) else (if j < 203 then (if j = 197 then 0x81fedd388d7192fffd30d94c24524fd3d27 else 0) else (if j = 203 then 0x16f7f2192f7bf8f3b7df4e9762e3ff3c3a9 else 0))) else (if j < 222 then (if j = 211 then 0x7f7d6d75645d904ffcc6f34ad5b985d7934 else 0) else (if j < 224 then (if j = 222 then 0x8fbdce00e5660d6ffd2fe19023d1dcea101 else 0) else (if j = 224 then 0x847ffe552edd4f3435c9df52fea9445b4f8 else 0)))) else (if j < 304 then (if j < 270 then (if j = 225 then 0x2dfa9e6d20643c33ecf6ffd594b7564acf9 else 0) else (if j < 292 then (if j = 270 then 0x3fbf9fe8ce72b8f2594ae399f28bff58cce else 0) else (if j = 292 then 0x53403383ff61f5a2919c927b52133e48120 else 0))) else (if j < 322 then (if j = 304 then 0x27fc6ffd2f4e79d35927eacf648ff348129 else 0) else (if j < 364 then (if j = 322 then 0x50036337ff5037243d737fb8e2779c3f53d else 0) else (if j = 364 then 0x8b3ffe39615c4defc0d2eacda47985eb52a else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 327 then (if j < 225 then (if j < 145 then (if j = 118 then 0x800015c21e6a9f5a2e466f25e5e16db3a33 else 0) else (if j < 203 then (if j = 145 then 0x80001552838aa1182de377e806a549ad9f8 else 0) else (if j = 203 then 0x80001846207ddc99c59e8867d6bd6bae98e else 0))) else (if j < 265 then (if j = 225 then 0x800017465c6f97aabded6328959197b6618 else 0) else (if j < 322 then (if j = 265 then 0x80001b6651565ba741f2ab67e54133b218a else 0) else (if j = 322 then 0x8000160d999b5ed996256be2469dafb65fe else 0)))) else (if j < 385 then (if j < 373 then (if j = 327 then 0x803d4957d873d8f48d5276bff5e1578f11c else 0) else (if j < 383 then (if j = 373 then 0x800015caad629e0a05f66e26d53de49ea2e else 0) else (if j = 383 then 0x80001751694b234b46928069865956a31ee else 0))) else (if j < 389 then (if j = 385 then 0x8000184a0a7157c8a67a759d85b2499c22d else 0) else (if j < 407 then (if j = 389 then 0x80001ad5816160d7366a7565d7f5ec7e1ed else 0) else (if j = 407 then 0x8015b726b7b21ceba80187e2c6220091de7 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 358 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 358 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 358 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 358 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 358 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 358 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 358 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 358 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 358 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 358 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 358 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 358 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 358 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 358 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 358 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 358 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 358 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 358 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 358 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 358 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 358 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 358 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 358 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 358 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 358 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 358 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 358. -/
theorem checked : Rows 358 359 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row358

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
