import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row265

private def orth (j : Nat) : Nat := (if j < 155 then (if j < 97 then (if j < 43 then (if j < 31 then (if j = 16 then 0x77001499d6dd117d552460d0edbd49dd144 else 0) else (if j < 35 then (if j = 31 then 0xb5467273663c56d9574b5a35c2e1873ffff else 0) else (if j = 35 then 0xa8c0131d51edd075fbac580e4e05753bfd6 else 0))) else (if j < 75 then (if j < 59 then (if j = 43 then 0x8dc014d530e214ae792b584e5cd0fbdea11 else 0) else (if j = 59 then 0x14701ffd20e29815f059f7cdef4d4035d58 else 0)) else (if j < 78 then (if j = 75 then 0x27f67ffd08d9d0b628fedc91fd989d50e2a else 0) else (if j = 78 then 0xb2c38367cd2d5317ef7a45fa53cd8433bff else 0)))) else (if j < 124 then (if j < 99 then (if j = 97 then 0xd3bf523d523afef633b94acff82bff2473c else 0) else (if j < 117 then (if j = 99 then 0xb0833447a21b97d7937e427b6398ff577ff else 0) else (if j = 117 then 0x3b2dfc499e5dd3560b4f7116ffcdb47916 else 0))) else (if j < 144 then (if j < 136 then (if j = 124 then 0x1c704ffcc9d8d745a0f8cfd26f946a63dbd else 0) else (if j = 136 then 0xac80c2afb13e54e7a3755336f425a4267ff else 0)) else (if j < 149 then (if j = 144 then 0x920013ffb637157613944d3bb5f53539b79 else 0) else (if j = 149 then 0x9c80146d14e2d61513a150518eed2c5576c else 0))))) else (if j < 258 then (if j < 208 then (if j < 177 then (if j = 155 then 0xe17a839d24453ff443d230935827b434b7a else 0) else (if j < 200 then (if j = 177 then 0xf4fce4e50444bf42fbff3052b5f7eb45f96 else 0) else (if j = 200 then 0x11eadf089ed45fa5ace9d913cffcba5f12b else 0))) else (if j < 230 then (if j < 210 then (if j = 208 then 0x84c012dbde4e54851ba55b7537e1840b797 else 0) else (if j = 210 then 0x934073ecfff394954f9c4d158db90640bff else 0)) else (if j < 247 then (if j = 230 then 0x7d001420fce053d593da56530ff10a42368 else 0) else (if j = 247 then 0x1f306ffd0ed7573534d6e08eced0b2615a6 else 0)))) else (if j < 325 then (if j < 289 then (if j < 279 then (if j = 258 then 0x172a8f00f8d6dd65e89ce2104ffd2c49125 else 0) else (if j = 279 then 0xf134e5ed2d39bd13a7b83a14f4c3a03ebff else 0)) else (if j < 290 then (if j = 289 then 0x65c01469fde2940e009f5554ef40f9f44c3 else 0) else (if j = 290 then 0x8840135d50df0fc67fc363cf9f097133379 else 0))) else (if j < 344 then (if j < 337 then (if j = 325 then 0x6b80140dafe012beb0f7680dbed8f1df162 else 0) else (if j = 337 then 0xdff6e4f126327c05bba752d2d50bff2ef8c else 0)) else (if j < 390 then (if j = 344 then 0x890013194bee92c5f78d5e12bd9543357e0 else 0) else (if j = 390 then 0x8441c3fd5fdcd3a4e3bc5a4f5ffd2351f3a else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 358 then (if j < 290 then (if j < 255 then (if j = 162 then 0x80001741faa5a4e671b5a25c092a2a6c591 else 0) else (if j = 255 then 0x803ff61de497adf799727e17a5d2806d6e4 else 0)) else (if j < 299 then (if j = 290 then 0x8000186a60751bd99d8fa46695e200715c9 else 0) else (if j < 337 then (if j = 299 then 0x800019cdb65c251899f0a1e296464e5122d else 0) else (if j = 337 then 0x800015ee2391a3b849cf9d2357d1ae7e9bb else 0)))) else (if j < 394 then (if j < 371 then (if j = 358 then 0x80001ab67e54133b218ab6651565ba741f2 else 0) else (if j = 371 then 0x8000186e9d7263538669966755f21b5f21f else 0)) else (if j < 402 then (if j = 394 then 0x80001a268d7e14e9195ea1a416a5b0825d7 else 0) else (if j < 404 then (if j = 402 then 0x803ff3aec6ea005ac1f2c20d6d82933bd3f else 0) else (if j = 404 then 0x80382685f05ad1fffde65b9bf519d3f21f1 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 265 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 265 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 265 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 265 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 265 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 265 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 265 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 265 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 265 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 265 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 265 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 265 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 265 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 265 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 265 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 265 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 265 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 265 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 265 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 265 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 265 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 265 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 265 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 265 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 265 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 265 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 265. -/
theorem checked : Rows 265 266 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row265

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
