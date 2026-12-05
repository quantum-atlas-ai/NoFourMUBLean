import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row402

private def orth (j : Nat) : Nat := (if j = 406 then 0x6cc01a80c13e2b1d11b29b56b4423deed1e else 0)
private def unbiased (j : Nat) : Nat := (if j < 215 then (if j < 115 then (if j < 74 then (if j < 41 then (if j < 29 then (if j < 11 then (if j = 8 then 0x800016257f8ca4d92e2d27e4fa70a1c6abc else 0) else (if j = 11 then 0x800018da609397666a0c4b2d3a7c02a1ed8 else 0)) else (if j < 40 then (if j = 29 then 0x800016c60496a13841ce337278d886dd1dc else 0) else (if j = 40 then 0x803ff6f7443e91dcedad143d57e49ffbd54 else 0))) else (if j < 61 then (if j < 42 then (if j = 41 then 0x803ff89314300d6c9a0c02bba904faf7523 else 0) else (if j = 42 then 0x8000167a1b8ee578fd762335793c8fdd1cb else 0)) else (if j < 64 then (if j = 61 then 0x800018326193e415d18f65af28dd13991cb else 0) else (if j = 64 then 0x803ff7a199d51113f31e0f9d6cfcb39df83 else 0)))) else (if j < 92 then (if j < 88 then (if j < 85 then (if j = 74 then 0x8000194225625948ae434a7506b40fdf24f else 0) else (if j = 85 then 0x8000192a3d861b467e0f4b2c3a803ca22ad else 0)) else (if j < 89 then (if j = 88 then 0x803ff54b3461591d9cfe367d958032f69e3 else 0) else (if j = 89 then 0x800016fd7f8fa418fa062ca55a788fc3abe else 0))) else (if j < 106 then (if j < 95 then (if j = 92 then 0x803a9334eec0a1e8570f6127ccd00165f34 else 0) else (if j = 95 then 0x803cf47cb0c72217cb0154684ca8016bb52 else 0)) else (if j < 113 then (if j = 106 then 0x800016014397a4199a3820e37ae49ccbec2 else 0) else (if j = 113 then 0x800017a9b75764e9b6466e25e67cfebe255 else 0))))) else (if j < 154 then (if j < 134 then (if j < 124 then (if j < 116 then (if j = 115 then 0x803ff3672d7c1c5cbd1651fae49c16f2206 else 0) else (if j = 116 then 0x800018e9716161b942656724167d1fc5250 else 0)) else (if j < 132 then (if j = 124 then 0x803ff342b03a3b29d17015269a164c9f1f7 else 0) else (if j = 132 then 0x800017260b8ce2d815c83232b8a896d85ed else 0))) else (if j < 146 then (if j < 143 then (if j = 134 then 0x800016423298e2b7e9b624f2d90892e15e7 else 0) else (if j = 143 then 0x800017f2508ce0a6b9c8666c188528a01de else 0)) else (if j < 153 then (if j = 146 then 0x800017ce439e24d521bd6eaec8c8e79d9cb else 0) else (if j = 153 then 0x800017098884e478da252a26ea2097c1ac4 else 0)))) else (if j < 169 then (if j < 161 then (if j < 156 then (if j = 154 then 0x803ff5513acf5835b7452ee24dd43585b61 else 0) else (if j = 156 then 0x80001885a6612289a224716436910ac2641 else 0)) else (if j < 162 then (if j = 161 then 0x800017e5b56ba108d25f66a636fd34b6638 else 0) else (if j = 162 then 0x803ff1f3c194db43c6caa43e2440bd7c1d1 else 0))) else (if j < 196 then (if j < 192 then (if j = 169 then 0x803ff4228bde8f7b692131646f14ee9e9c7 else 0) else (if j = 192 then 0x803ff6ff423a56bcc17b1dfb27b882fa57e else 0)) else (if j < 198 then (if j = 196 then 0x800016c62b8a650851972274c8e496dcde9 else 0) else (if j < 209 then (if j = 198 then 0x800017755e91a78869ed2d6579c08ac5ee3 else 0) else (if j = 209 then 0x8000192d494ee639de5771a295c917ca25f else 0))))))) else (if j < 323 then (if j < 265 then (if j < 241 then (if j < 220 then (if j < 219 then (if j = 215 then 0x8002896a5993d705ae2351ae2a90019e2bb else 0) else (if j = 219 then 0x80001846259d63d591b4722c68b8efa1dcf else 0)) else (if j < 231 then (if j = 220 then 0x803ff6872152540d556129bbb6c8b7e719a else 0) else (if j = 231 then 0x803ff44e83e8cbabf511435f5f5d8b8099a else 0))) else (if j < 249 then (if j < 246 then (if j = 241 then 0x800018ce55946365998b6eecd8c12e9a1b2 else 0) else (if j = 246 then 0x8000175e179d228651e2726ad86d089d9f0 else 0)) else (if j < 264 then (if j = 249 then 0x8000191a2c591489ca706c7066048bbfe3f else 0) else (if j = 264 then 0x800016e9ed8f6408fd9d2e35092478dbdc9 else 0)))) else (if j < 282 then (if j < 278 then (if j < 269 then (if j = 265 then 0x803ffc20d6d82933bd3f3aec6ea005ac1f2 else 0) else (if j = 269 then 0x800017c1d885e5b81dbe3b31b8a8bbc95ee else 0)) else (if j < 280 then (if j = 278 then 0x800018ba5d8799b672204aad6a2820a1ecf else 0) else (if j = 280 then 0x8000162a419722c8d578416d28ed4ebe9a5 else 0))) else (if j < 307 then (if j < 299 then (if j = 282 then 0x8000177dc75924ca4e1777a55650e9c2249 else 0) else (if j = 299 then 0x803e2b112c62e98d449c4c1e069449fff02 else 0)) else (if j < 318 then (if j = 307 then 0x8000196e719b94047e675ced4aa81587eda else 0) else (if j < 321 then (if j = 318 then 0x803ff4db4f585a0cd54539faa63825fe5c3 else 0) else (if j = 321 then 0x803ffe5695490f8baccfcd1dd6b4608a6b9 else 0)))))) else (if j < 353 then (if j < 334 then (if j < 327 then (if j < 326 then (if j = 323 then 0x803ff59950d4d545cf302d204d707380b77 else 0) else (if j = 326 then 0x803ff85f352c4d9c5e130fb899052bf2504 else 0)) else (if j < 333 then (if j = 327 then 0x803ffc41ec4f203875aa76eb98dd22b5d3c else 0) else (if j = 333 then 0x803ffec095ae53c64a35ce2d67ad0674d2d else 0))) else (if j < 347 then (if j < 344 then (if j = 334 then 0x800016d9b784a31969f532e5ca8ca3c1a8e else 0) else (if j = 344 then 0x803ff8cd5b4c6ad3d79f22674788bbb4396 else 0)) else (if j < 350 then (if j = 347 then 0x80001741c07ee34905ff3ae5ba24c0b7695 else 0) else (if j = 350 then 0x803ff44b35731becf4f252f9c4e05be2dfc else 0)))) else (if j < 364 then (if j < 360 then (if j < 355 then (if j = 353 then 0x803fff6e2f66103ae0a2df5cc6cc9a78a88 else 0) else (if j = 355 then 0x800018ad7f532569ae499f1895e61b93a19 else 0)) else (if j < 363 then (if j = 360 then 0x8000163d489465a91e383e1e09dd63a52b9 else 0) else (if j = 363 then 0x8000190e485757e8f65d5bb1462877caa53 else 0))) else (if j < 387 then (if j < 381 then (if j = 364 then 0x803bd88b5748ac66410f37fff9c8fc839a6 else 0) else (if j = 381 then 0x803ff3d2cf61d109435674ddc70ccd873a5 else 0)) else (if j < 395 then (if j = 387 then 0x800018617f5a64a99e4f8e1da591fc99628 else 0) else (if j < 405 then (if j = 395 then 0x803ff4f4dca1b7a3870548a2744edeb75e9 else 0) else (if j = 405 then 0x800316160da1684007657bb3d7bd176164a else 0))))))))

private theorem window0 : allNat 16 (fun d => checkPair 402 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 402 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 402 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 402 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 402 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 402 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 402 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 402 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 402 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 402 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 402 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 402 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 402 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 402 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 402 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 402 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 402 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 402 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 402 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 402 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 402 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 402 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 402 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 402 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 402 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 402 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 402. -/
theorem checked : Rows 402 403 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row402

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
