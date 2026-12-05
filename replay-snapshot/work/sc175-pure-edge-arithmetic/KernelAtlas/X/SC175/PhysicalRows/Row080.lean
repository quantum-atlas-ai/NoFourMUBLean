import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row080

private def orth (j : Nat) : Nat := (if j < 162 then (if j < 97 then (if j < 59 then (if j < 35 then (if j < 31 then (if j = 16 then 0x87c014bd3ee70eff353c590cdd9d32de5bd else 0) else (if j = 31 then 0xb28582abc535d757e74c4bb6b4496b3afff else 0)) else (if j < 43 then (if j = 35 then 0xad40146d1bf4d2f4f78a41122dc143513e3 else 0) else (if j = 43 then 0x9e80d4fca9e852bffd4c558acc98ecd7e8d else 0))) else (if j < 77 then (if j < 75 then (if j = 59 then 0x4ef1f7903eddcd5005cffd00fe948404bd else 0) else (if j = 75 then 0x13b90ffccbf151c4d91fe9551e444356ddc else 0)) else (if j < 78 then (if j = 77 then 0xf9fab834f8413c22e37e241fa3ab594cfff else 0) else (if j = 78 then 0xac44d403ff2ed4d67b5a3bf8a5897e377ca else 0)))) else (if j < 136 then (if j < 117 then (if j < 99 then (if j = 97 then 0xde7cf5e943257a7613825812f4cfff34f6c else 0) else (if j = 99 then 0xabc2d4cfff1999e58769357b5564ef523e6 else 0)) else (if j < 124 then (if j = 117 then 0x70ae447ae8a2949107ed57dfb4dc5d491 else 0) else (if j = 124 then 0x10300f18a7e55b349526d0563ffc416fd5d else 0))) else (if j < 149 then (if j < 144 then (if j = 136 then 0xa8410363ff3a57261b49427655fd982a3d2 else 0) else (if j = 144 then 0x8e8034dfff30d8e493553cbac7c1323f346 else 0)) else (if j < 155 then (if j = 149 then 0x9f4015e0dae8d993fb7439166e94f76b36e else 0) else (if j = 155 then 0xfcfc967901263ff3a7e22e94f4b7fa373f3 else 0))))) else (if j < 258 then (if j < 208 then (if j < 190 then (if j < 177 then (if j = 162 then 0xaa401327ce2d17f70376437b04951346ff0 else 0) else (if j = 177 then 0xfffad8b4fe3df8e273b33b57c277cd583ce else 0)) else (if j < 200 then (if j = 190 then 0x9680157cbed855ef2d58590f1bd503dda3c else 0) else (if j = 200 then 0xc692dc882d8e4a4e925d3188ffcbb6f8b5 else 0))) else (if j < 230 then (if j < 210 then (if j = 208 then 0x820203ebff4957f44b514cb299758d1eb41 else 0) else (if j = 210 then 0x9681b580c0f81734a76440994d0ce94fbff else 0)) else (if j < 247 then (if j = 230 then 0x7ec0159caeeb9634eb9f4796ff74e45136f else 0) else (if j = 247 then 0xb711ffce7e85ac3c0deec109fb48269d31 else 0)))) else (if j < 299 then (if j < 289 then (if j < 279 then (if j = 258 then 0x11e80de4f4d7e29564b2e052effd59558a4 else 0) else (if j = 279 then 0xecb0195152337433ff4c5099823b5a4fbff else 0)) else (if j < 290 then (if j = 289 then 0x7800149552ec90efb8da4c50eedcf3f354a else 0) else (if j = 290 then 0x8a4014ad13e95195db8e53932ead4843b80 else 0))) else (if j < 337 then (if j < 325 then (if j = 299 then 0x91c014ecdee5173f61074a524c58d2f69f2 else 0) else (if j = 325 then 0x7cc0f3ed26e810effd31648a6e5cf2d8ddc else 0)) else (if j < 344 then (if j = 337 then 0xeab458191f1af955bb6d641561bfff377d0 else 0) else (if j < 390 then (if j = 344 then 0x8c80144d0df894a57b5753558d11213ebfc else 0) else (if j = 390 then 0x87c014fd1debd5a3ff9b4a913fdd055a35f else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 344 then (if j < 258 then (if j < 255 then (if j = 162 then 0x800016c9e6a8e586edb2941fa91de08ed54 else 0) else (if j = 255 then 0x803ff5c9ef807476dda06b1e06726383e66 else 0)) else (if j < 299 then (if j = 258 then 0x800018e59e965357daa572e9b6698a91e2f else 0) else (if j = 299 then 0x800019c1d15da68921998ca957bddc7918a else 0))) else (if j < 394 then (if j < 348 then (if j = 344 then 0x800015ea5e4fe3da66128a27174dd59855e else 0) else (if j = 348 then 0x8000161247356cb97a366ba366ca5a8a9e4 else 0)) else (if j < 401 then (if j = 394 then 0x8000195ed78b135931249165d8617291d8c else 0) else (if j = 401 then 0x803f29703d5ea44a4f16c02029d55ccb001 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 80 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 80 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 80 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 80 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 80 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 80 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 80 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 80 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 80 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 80 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 80 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 80 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 80 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 80 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 80 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 80 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 80 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 80 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 80 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 80 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 80 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 80 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 80 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 80 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 80 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 80 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 80. -/
theorem checked : Rows 80 81 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row080

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
