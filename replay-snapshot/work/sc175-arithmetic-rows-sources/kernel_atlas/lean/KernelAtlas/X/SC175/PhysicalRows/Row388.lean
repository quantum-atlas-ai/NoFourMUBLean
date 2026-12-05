import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row388

private def orth (j : Nat) : Nat := (if j < 178 then (if j < 70 then (if j < 45 then (if j < 12 then (if j = 7 then 0xe1f03463cf2e7ff5f4e406f9b5b762751a7 else 0) else (if j = 12 then 0x2fbacffc8667918d9960f15f548921dfc85 else 0)) else (if j < 46 then (if j = 45 then 0x5fc254dfff45145c69574cf515111ff0d55 else 0) else (if j < 57 then (if j = 46 then 0xd4b5e253a8453ff6152c13b7147b7f8b179 else 0) else (if j = 57 then 0x4c0015dc33f651ae11df4ad4ff00d0f990f else 0)))) else (if j < 141 then (if j < 71 then (if j = 70 then 0x6e0193d7ff46520d258952b6f4a545f8cf6 else 0) else (if j = 71 then 0x5b040473ff590fec3d725c73f3a563f8d20 else 0)) else (if j < 168 then (if j = 141 then 0xe7b16383c144fff4014c357e13c3b365d11 else 0) else (if j < 172 then (if j = 168 then 0x690013fbeb50cda55ba44fb6226959667d4 else 0) else (if j = 172 then 0x7c401473ba4d90ce11654d3de3c963d6d3e else 0))))) else (if j < 236 then (if j < 182 then (if j < 180 then (if j = 178 then 0xf5f25483ff2b3fe48517243d2503d658925 else 0) else (if j = 180 then 0x8e0012bbb67d0f6587516d7b22a1a53c35c else 0)) else (if j < 224 then (if j = 182 then 0x854013bbd073ce543b8152fae3b1533cbd6 else 0) else (if j < 225 then (if j = 224 then 0x7940137bde5a8a35dfc154b950f9b266f8f else 0) else (if j = 225 then 0x1eb45f687265d98d6d2ae2d5d4d12dffcb9 else 0)))) else (if j < 292 then (if j < 288 then (if j = 236 then 0xf16b455bc42cffa45525247ff4db9258d44 else 0) else (if j = 288 then 0x58866483ff4e543b79875e2f152544f9525 else 0)) else (if j < 321 then (if j = 292 then 0x6e001303fe540ecd99a16239c32d7af10d3 else 0) else (if j < 322 then (if j = 321 then 0xeeef54dbbe2a7ee4d1421dbff57b575d562 else 0) else (if j = 322 then 0x5f006317ff44536dd1825c3aa3c128f1909 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 224 then (if j < 168 then (if j = 45 then 0x800019c95885e84755c595a2c776aa459e0 else 0) else (if j < 178 then (if j = 168 then 0x800019a5838a6526adef91e4785a9c53173 else 0) else (if j = 178 then 0x8000182d9e7e9db9163c9ea3174a2e5a1ed else 0))) else (if j < 288 then (if j = 224 then 0x800019c9b89b5e27d9918f23d8be8653186 else 0) else (if j < 368 then (if j = 288 then 0x8000192cfb92a4a8cdf38f24e7a6a33b9fc else 0) else (if j = 368 then 0x80001521e363a21cfde75969e8ea6c661c0 else 0)))) else (if j < 385 then (if j < 381 then (if j = 379 then 0x803b8bf77f005bf829ba31b58a05d23f692 else 0) else (if j < 382 then (if j = 381 then 0x800019beca7bdeb5e573972f3572a93c5ba else 0) else (if j = 382 then 0x800016ba2a67636955ff94e4c6adff65e1f else 0))) else (if j < 397 then (if j < 396 then (if j = 385 then 0x80001416eb8f9669521876dfb892488c98c else 0) else (if j = 396 then 0x803ffa12a19cd0b65dc662e09b023684167 else 0)) else (if j < 404 then (if j = 397 then 0x803ff5cd53c5df5bf53168ec0575f253b00 else 0) else (if j = 404 then 0x803ffa80f681cf0c2e68622fd6e6f75cd57 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 388 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 388 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 388 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 388 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 388 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 388 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 388 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 388 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 388 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 388 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 388 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 388 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 388 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 388 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 388 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 388 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 388 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 388 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 388 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 388 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 388 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 388 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 388 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 388 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 388 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 388 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 388. -/
theorem checked : Rows 388 389 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row388

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
