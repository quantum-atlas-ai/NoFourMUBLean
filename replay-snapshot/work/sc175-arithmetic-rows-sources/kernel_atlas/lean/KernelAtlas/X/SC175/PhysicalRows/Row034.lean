import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row034

private def orth (j : Nat) : Nat := (if j < 194 then (if j < 120 then (if j < 60 then (if j < 30 then (if j < 23 then (if j = 11 then 0x7cbff3cf5c8fd1354b0d6bf603a1bd4034c else 0) else (if j = 23 then 0xe343ffcdc66cf0d1d52ebdca51119df4ae else 0)) else (if j < 33 then (if j = 30 then 0x9b4165946cccd31cfa8d5d44ede13bffd8a else 0) else (if j = 33 then 0x7d7ee23b19587ff4e1c133b2f3f7479a158 else 0))) else (if j < 96 then (if j < 86 then (if j = 60 then 0x844015793cc28badbe3360d02d05b5ddd0f else 0) else (if j = 86 then 0x14304ffd155e506d9509d8a3359cd5d64d7 else 0)) else (if j < 103 then (if j = 96 then 0x6bc01580ccd8cedd9a1e68d09ce544fd8e2 else 0) else (if j = 103 then 0x1f35843f78580d2ea59e5dbff28585ccd32 else 0)))) else (if j < 135 then (if j < 126 then (if j < 125 then (if j = 120 then 0x10ebcffcc45f508d9553e95d85111dde4a8 else 0) else (if j = 125 then 0x6fc0155cfadb112da9c85f96cdc557d94e9 else 0)) else (if j < 130 then (if j = 126 then 0x833b64d33e4cfff3f55f377c537b5166198 else 0) else (if j = 130 then 0x7c3c3447674bfff399743836c39b7f82546 else 0))) else (if j < 174 then (if j < 152 then (if j = 135 then 0x80fff3cb71958cc4536959fa82cdd63c777 else 0) else (if j = 152 then 0x28720477ca5dccad09975f7103f571ffd06 else 0)) else (if j < 181 then (if j = 174 then 0x172e1ffcea6410bd452bcf9c55dcf7f3cc0 else 0) else (if j < 183 then (if j = 181 then 0xb748327f85ec68e79bf65b9f20d90ffcba else 0) else (if j = 183 then 0x7a3bb46b5b537ff3157a47bc836b816113c else 0)))))) else (if j < 278 then (if j < 240 then (if j < 217 then (if j < 215 then (if j = 194 then 0x137b33cbf939ce9fb5583fff341d32ffcd6 else 0) else (if j = 215 then 0x82bff533686a52b44f654c76e3899f5fb62 else 0)) else (if j < 221 then (if j = 217 then 0x897de5b37639fff39d5035fa4427a06394e else 0) else (if j = 221 then 0x17f8f407ee454d3ed1755cfff1b526ec14c else 0))) else (if j < 254 then (if j < 248 then (if j = 240 then 0x823ba3bf3e4d7ff4d16a2a3583af389099b else 0) else (if j = 248 then 0x89fff49354a80e62d34e527de511b71039e else 0)) else (if j < 256 then (if j = 254 then 0x9580458500b6ca7cc6ed7142fc899dffd4f else 0) else (if j = 256 then 0xeb46337ed58886f099c617ff1315bf1510 else 0)))) else (if j < 311 then (if j < 296 then (if j < 284 then (if j = 278 then 0x85bff4d3699cd2832aff58ba45fd671e79b else 0) else (if j = 284 then 0x66e9ffcaa738a0d9184e961638d3be14a2 else 0)) else (if j < 307 then (if j = 296 then 0x7f7ff3eb6d53bf7371774276336fb47951f else 0) else (if j = 307 then 0x8abff4f79682cf62838d453ae439713e3c8 else 0))) else (if j < 328 then (if j < 313 then (if j = 311 then 0x13f09ffcb95bd5bde106ec55c4cd15f58d5 else 0) else (if j = 313 then 0x89fc15bf5b373ff4554725fa44774b71996 else 0)) else (if j < 341 then (if j = 328 then 0x8c7da4873f3dfff4f56d24f3c4a3588998a else 0) else (if j < 349 then (if j = 341 then 0x29f6a467e44e10fdad514fb5a43d1bffd3e else 0) else (if j = 349 then 0x15f75427d95708ff4561437ff32570f3cec else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 405 then (if j = 391 then 0x800016dedc303518853b652298927e87185 else 0) else (if j = 405 then 0x800015816295a29677217e17e7ea9e78a10 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 34 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 34 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 34 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 34 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 34 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 34 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 34 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 34 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 34 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 34 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 34 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 34 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 34 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 34 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 34 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 34 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 34 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 34 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 34 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 34 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 34 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 34 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 34 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 34 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 34 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 34 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 34. -/
theorem checked : Rows 34 35 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row034

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
