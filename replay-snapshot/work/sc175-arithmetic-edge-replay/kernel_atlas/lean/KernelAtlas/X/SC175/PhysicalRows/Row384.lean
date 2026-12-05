import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row384

private def orth (j : Nat) : Nat := (if j < 236 then (if j < 141 then (if j < 62 then (if j < 46 then (if j < 22 then (if j = 7 then 0x917dcffd28ee512510caf40e4e1cef429cc else 0) else (if j = 22 then 0x5280157db02a7e33cf723c5256e77132ff4 else 0)) else (if j < 57 then (if j = 46 then 0x803d1ffcebe716e4bcdde28fcfcca853591 else 0) else (if j = 57 then 0x2fbbb39519ffcea5cba75b4eefc50e383c6 else 0))) else (if j < 105 then (if j < 70 then (if j = 62 then 0x3bb9d33d5effced61b61598b9e1165407f6 else 0) else (if j = 70 then 0x297a43d75d205729077a47f873bd64423ff else 0)) else (if j < 122 then (if j = 105 then 0x873ff44ddee8d2ec991856526da15ceb90f else 0) else (if j = 122 then 0x7900155d9e107e55a77d58cc65aff42abcd else 0)))) else (if j < 193 then (if j < 178 then (if j < 158 then (if j = 141 then 0x7dbceffd0eded054f137cf103ee07165a03 else 0) else (if j = 158 then 0x5b001411c925bdd51b7a498ce8af9632384 else 0)) else (if j < 184 then (if j = 178 then 0x83ffffbcf9e98fe55d1de5d22dfca64b1f6 else 0) else (if j = 184 then 0x90fff38a28df10fd2d21724d0f0549df8df else 0))) else (if j < 211 then (if j < 197 then (if j = 193 then 0x2e39548120ffd2b4df5f4d8f2eb11c553bd else 0) else (if j = 197 then 0x84fc64aa60d590cc5cfd6f10affd4cd00b1 else 0)) else (if j < 222 then (if j = 211 then 0x8e3ff3e185ec513da5566447bd6d65df5b6 else 0) else (if j = 222 then 0x85bff3ce5ee6d16d6ca45c14cff122f4854 else 0))))) else (if j < 292 then (if j < 267 then (if j < 261 then (if j < 259 then (if j = 236 then 0x8afd9ffd4fd8c8f5915bd60f5cc48a5e67f else 0) else (if j = 259 then 0x53801495bf3bfc04c73c4392d8776b3bb4f else 0)) else (if j < 263 then (if j = 261 then 0x463d72b575ffce26ab53684c9dbd77313ec else 0) else (if j = 263 then 0x34f903e93ff78f859b8c584b2ffd334d786 else 0))) else (if j < 275 then (if j < 273 then (if j = 267 then 0x847fffe51ceb92653cc9f00defe8f443967 else 0) else (if j = 273 then 0x8a794cdb7b5ba4d64801d8adb7a9344c973 else 0)) else (if j < 291 then (if j = 275 then 0x3ec50345c4323ff55b4f3f14e9373a25b98 else 0) else (if j = 291 then 0x37b7248130fb90762b3152122c956742fff else 0)))) else (if j < 354 then (if j < 321 then (if j < 312 then (if j = 292 then 0x417893e6f72998aaff20543461a18e5dbff else 0) else (if j = 312 then 0x49fe32698bffcc26d36667464e95ab3a3c8 else 0)) else (if j < 353 then (if j = 321 then 0x873fffb964e048a62119de8ecdb0d448e36 else 0) else (if j = 353 then 0x8c7e5ffd33e6d174bcede0cd1ee0a0579f6 else 0))) else (if j < 381 then (if j < 364 then (if j = 354 then 0x837fdf98ece2d7b4d4f3e2905ffcb25b554 else 0) else (if j = 364 then 0x8c7ff321dfef91ce38f15d8bfe7919f4d42 else 0)) else (if j < 395 then (if j = 381 then 0x3a7bb3e95cffce75af595188ae9d80507c8 else 0) else (if j = 395 then 0x5082d58161267ff4e36f3d16867b97253db else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 381 then (if j < 364 then (if j = 330 then 0x800019cdf96f57b76a81979c56ee5363243 else 0) else (if j < 374 then (if j = 364 then 0x8000186a197266981994a0ddd7f65a5d1d6 else 0) else (if j = 374 then 0x80001c25c27f1419c188b4dca7b1e67e199 else 0))) else (if j < 404 then (if j < 391 then (if j = 381 then 0x80001aba6b6d9f168d9ca42017a23773d81 else 0) else (if j = 391 then 0x803ff66e9db2e7f53d2fc088df36684c50b else 0)) else (if j < 405 then (if j = 404 then 0x803ff3aeec2616ddbeb4b7dc9c0dc2389b2 else 0) else (if j = 405 then 0x803ff7f109ad95c6335d7bce388f1d6f232 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 384 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 384 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 384 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 384 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 384 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 384 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 384 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 384 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 384 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 384 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 384 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 384 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 384 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 384 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 384 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 384 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 384 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 384 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 384 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 384 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 384 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 384 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 384 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 384 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 384 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 384 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 384. -/
theorem checked : Rows 384 385 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row384

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
