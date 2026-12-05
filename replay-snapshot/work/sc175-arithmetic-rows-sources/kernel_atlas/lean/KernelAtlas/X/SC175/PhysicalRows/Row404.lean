import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row404

private def orth (j : Nat) : Nat := (if j < 148 then (if j < 81 then (if j = 20 then 0x163aeff1145c7f82b8d9ffcbe3abdd51936 else 0) else (if j = 81 then 0x10f19ee99b4e0c7ff8aff6cfd3a92effd11 else 0)) else (if j < 308 then (if j = 148 then 0x16694de5315292fffcdef1cad481a0ead20 else 0) else (if j < 324 then (if j = 308 then 0x9822a7f5389fdddb918b6d9d069801f82f4 else 0) else (if j = 324 then 0x8c60fc2e7b711563129daea8f51801f35a3 else 0))))
private def unbiased (j : Nat) : Nat := (if j < 210 then (if j < 121 then (if j < 58 then (if j < 52 then (if j < 36 then (if j < 14 then (if j = 2 then 0x803ff622fd5f2e06a1778c11877c6cef6b0 else 0) else (if j = 14 then 0x803ffbdddeaf9c047d8d3e2b329d87dfaa9 else 0)) else (if j < 40 then (if j = 36 then 0x800019bd54526639a228695484dd1ce5f29 else 0) else (if j = 40 then 0x80001849786b284906057860b6accfc9674 else 0))) else (if j < 54 then (if j < 53 then (if j = 52 then 0x800015aa5d5e1fa95a725424152179bd6ba else 0) else (if j = 53 then 0x803a6fc2156311c49e2cdc1854d001e6a3c else 0)) else (if j < 55 then (if j = 54 then 0x800019358268a798b1eb6ad84600f6dc2eb else 0) else (if j = 55 then 0x803e8da3598f13d4d890cd82f9d401b4754 else 0)))) else (if j < 73 then (if j < 66 then (if j < 65 then (if j = 58 then 0x803ffba5ee949be45e02386a63b162e0aaa else 0) else (if j = 65 then 0x80001949185e29f9123a759444fce6e5b2b else 0)) else (if j < 71 then (if j = 66 then 0x800018d5ea81a3b771c457e0f6c0efd2ea8 else 0) else (if j = 71 then 0x803ff4ca4cf82003c5b269d39fbc4ea5e4b else 0))) else (if j < 87 then (if j < 78 then (if j = 73 then 0x803ffbd22444ed7abc4f76cfd7a50ab6b5c else 0) else (if j = 78 then 0x803ffcba0f629657fdd552d9e7eddfa12ba else 0)) else (if j < 88 then (if j = 87 then 0x8035339aa16fa77596de89e6071c01b92ce else 0) else (if j = 88 then 0x800018997273ea7871d67d6206e0b1cae58 else 0))))) else (if j < 185 then (if j < 160 then (if j < 138 then (if j < 136 then (if j = 121 then 0x800018e96b9019a9921d77192854f0c3a7f else 0) else (if j = 136 then 0x803ffbc1a96e17fa01b14b9fa765d598ac8 else 0)) else (if j < 144 then (if j = 138 then 0x80356272d16e270702ac9026873801b2abe else 0) else (if j = 144 then 0x803ffc063b425d1911a64c1be7e575a0f21 else 0))) else (if j < 171 then (if j < 169 then (if j = 160 then 0x803ff5a2bd6fedb61dba8d93569878eeebc else 0) else (if j = 169 then 0x803ffa95c8bcda56396d4c6742f56dd3ee1 else 0)) else (if j < 172 then (if j = 171 then 0x803c559a3fce7761b53f48eba00644fe9e4 else 0) else (if j = 172 then 0x803cc5026cffe22209b178d0bed064ae642 else 0)))) else (if j < 198 then (if j < 192 then (if j < 187 then (if j = 185 then 0x803d845a0bc6bcf3153141ad700696f25c2 else 0) else (if j = 187 then 0x80001a08f752e839a2517652b42131e4333 else 0)) else (if j < 193 then (if j = 192 then 0x800018d5ce816b6729777fe72720dfbc1f8 else 0) else (if j = 193 then 0x803fa91bee98d963c4e12cfff430c9c4668 else 0))) else (if j < 204 then (if j < 203 then (if j = 198 then 0x803ffc108da431520a48786de35d4ce8d7b else 0) else (if j = 203 then 0x803914c5d95b618d82116fe19564ddffdf3 else 0)) else (if j < 208 then (if j = 204 then 0x803ffc56168c9804f1e637e89385a8de297 else 0) else (if j = 208 then 0x803ffc71a3481eaa619e43dcc7e1b193330 else 0)))))) else (if j < 300 then (if j < 237 then (if j < 220 then (if j < 214 then (if j < 212 then (if j = 210 then 0x803ff681426fb235eac39e62f778b1cd195 else 0) else (if j = 212 then 0x800018de0497ecb569417deb67f0dcb7d9c else 0)) else (if j < 216 then (if j = 214 then 0x800019a8f73d2a1a8669814c742d26e8b61 else 0) else (if j = 216 then 0x800019e22c741a98bdb47ba2b790f9bce17 else 0))) else (if j < 232 then (if j < 230 then (if j = 220 then 0x800017855256a6eaaa5b7c1d0660bdcbabd else 0) else (if j = 230 then 0x803ff6e8f88933b6864e9da3c6a89bd19c3 else 0)) else (if j < 235 then (if j = 232 then 0x803ffbaeb335ecc85ca7635367e113b6b58 else 0) else (if j = 235 then 0x803ffb8ddbac5e82820935efe2fd45e02a6 else 0)))) else (if j < 266 then (if j < 250 then (if j < 244 then (if j = 237 then 0x803ff642937bb14784fa83d307ec4be5ee4 else 0) else (if j = 244 then 0x803ffc3e561a6f192cf5661058c0d7bc36c else 0)) else (if j < 265 then (if j = 250 then 0x803ff6da9b6aafe805068c940868e0c2a8a else 0) else (if j = 265 then 0x803825b9bf519d3f21f1685f05ad1fffde6 else 0))) else (if j < 292 then (if j < 276 then (if j = 266 then 0x803ff4f2c26f70d645a69cd146a86ae76c8 else 0) else (if j = 276 then 0x80001a347738699b26b888ca82e161e9b77 else 0)) else (if j < 295 then (if j = 292 then 0x803d33564fffdd03de1575950f5870a1210 else 0) else (if j = 295 then 0x803deffdcd6990f57622e39c14984ad0200 else 0))))) else (if j < 361 then (if j < 338 then (if j < 318 then (if j < 303 then (if j = 300 then 0x80001915628dda2972247a998838e3c2683 else 0) else (if j = 303 then 0x803cff818b641184dab6d660e4d001e85c2 else 0)) else (if j < 320 then (if j = 318 then 0x8000192a409deb5505097aad883d0ba917f else 0) else (if j = 320 then 0x800018a97a8e1a09622b7119e86d03bbe92 else 0))) else (if j < 350 then (if j < 345 then (if j = 338 then 0x80001a0ca62f69fb4aa98b4863416ee2f84 else 0) else (if j = 345 then 0x803ffd9b4971536564fddfc8d9b8a197a87 else 0)) else (if j < 351 then (if j = 350 then 0x800017e19960a95975fc81a086ecf0bb25c else 0) else (if j = 351 then 0x803d9fe2c4665374216cf80c4a38019fa4f else 0)))) else (if j < 386 then (if j < 381 then (if j < 366 then (if j = 361 then 0x8000175a208ce7b6cda951de98d99dbca0b else 0) else (if j = 366 then 0x803ffbb9fb9cd8a3ee1f48aad4021eb0e50 else 0)) else (if j < 384 then (if j = 381 then 0x803f18cbba9453c5f5093ffff50d60a09dd else 0) else (if j = 384 then 0x803ffb7dc9c0dc2389b23aeec2616ddbeb4 else 0))) else (if j < 391 then (if j < 388 then (if j = 386 then 0x80001a65e990dd37599386a4b775048ae8f else 0) else (if j = 388 then 0x803ff622fd6e6f75cd57a80f681cf0c2e68 else 0)) else (if j < 400 then (if j = 391 then 0x803ff725ec78e4a95dc6591e1b08e7c4201 else 0) else (if j < 407 then (if j = 400 then 0x803662fde9b3a43b9163899b2bb801c4627 else 0) else (if j = 407 then 0x80001abe1464d3b8d63a97a565d11094677 else 0))))))))

private theorem window0 : allNat 16 (fun d => checkPair 404 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 404 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 404 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 404 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 404 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 404 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 404 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 404 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 404 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 404 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 404 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 404 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 404 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 404 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 404 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 404 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 404 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 404 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 404 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 404 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 404 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 404 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 404 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 404 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 404 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 404 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 404. -/
theorem checked : Rows 404 405 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row404

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
