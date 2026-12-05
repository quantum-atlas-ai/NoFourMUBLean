import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row193

private def orth (j : Nat) : Nat := (if j < 200 then (if j < 109 then (if j < 43 then (if j < 16 then (if j < 14 then (if j = 2 then 0x7b0014d9e7dad11c415765114d0d93d512d else 0) else (if j = 14 then 0xebb7b35d53f60ef557b8558c8ffd493cfa7 else 0)) else (if j < 25 then (if j = 16 then 0x7a3ff4375e2c9309af484a3842a1ae457e9 else 0) else (if j = 25 then 0xe6b18ffcc4e3d3a55120db523e3c93575f1 else 0))) else (if j < 67 then (if j < 58 then (if j = 43 then 0x77bff4c71e3cd558c33956f773c5875336a else 0) else (if j = 58 then 0xe073837179f410b5f7525c51dcb97334fff else 0)) else (if j < 75 then (if j = 67 then 0x73c014421ae5117d8cc85c11ded134ed8d6 else 0) else (if j = 75 then 0x88fff221aa43bf0633444293ca876c2f2f1 else 0)))) else (if j < 160 then (if j < 124 then (if j < 117 then (if j = 109 then 0x75bff43f542593c94b79517d22b94357b9a else 0) else (if j = 117 then 0x84bd44994c39bff4e77136d77833632fb81 else 0)) else (if j < 150 then (if j = 124 then 0x86bff49d7a2f7d25936c4fd1e653b231398 else 0) else (if j = 150 then 0xf1aa6ffd23e3cf862ccce58f1de4eb3fe16 else 0))) else (if j < 169 then (if j < 163 then (if j = 160 then 0x6980154683d7cdfb451d6a54af8987cc871 else 0) else (if j = 163 then 0xe8af3f90fedd56460cc2e24f2ffcfc48d66 else 0)) else (if j < 190 then (if j = 169 then 0xee77e2d56ff1cce5cfd56a8f4ffd3d20ba5 else 0) else (if j = 190 then 0x7ffff497672f55e79b744bf7f55d663d7a0 else 0))))) else (if j < 287 then (if j < 237 then (if j < 231 then (if j < 204 then (if j = 200 then 0x7d3f15c937303ff487763d96a57fa3313da else 0) else (if j = 204 then 0xf0b5d31d70fd0bc6338e568abe31ac313ff else 0)) else (if j < 235 then (if j = 231 then 0xf97332798df6c8b64fdc694adffd7c20fb0 else 0) else (if j = 235 then 0xdb39a43d0dfd1274b79d45535e451a433ff else 0))) else (if j < 247 then (if j < 245 then (if j = 237 then 0x8dc014fd91df158dacf15e503e1510df173 else 0) else (if j = 245 then 0xea6a4ffd2fda0ff51526d58ddde4b46460f else 0)) else (if j < 266 then (if j = 247 then 0x843ff4ad8a3f7c146b724111d8077b44b51 else 0) else (if j = 266 then 0x8d40142a24db8f5d2926744d6f0157d34f5 else 0)))) else (if j < 336 then (if j < 325 then (if j < 289 then (if j = 287 then 0xf772affd2fe44ff61cbbf6cd9eb51339da4 else 0) else (if j = 289 then 0x83bff33b334453aa4b215a32d2bdff35fe6 else 0)) else (if j < 333 then (if j = 325 then 0x81bff336f03d155b13365c76214d98593de else 0) else (if j = 333 then 0xf5ad8ffd06ee57d51c7efe4d5f2d213b559 else 0))) else (if j < 366 then (if j < 348 then (if j = 336 then 0xf02f8ffd42d3cc66311edc0edd28bc5863c else 0) else (if j = 348 then 0x873ff50d3e313d7553903e52883fb52f35e else 0)) else (if j < 384 then (if j = 366 then 0xe07814b112facd057fa83ccffe8965423ff else 0) else (if j < 401 then (if j = 384 then 0xd23954d8f2eb11c553bd48120ffd2b4df5f else 0) else (if j = 401 then 0xeab632dcd4ffd0c5cff74fd52f84df2dff8 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 394 then (if j = 393 then 0x803c3b19ff65bff5205d746a31ff3f5a664 else 0) else (if j < 404 then (if j = 394 then 0x803ffa532f61d90918dfc7c89a0f1a1825b else 0) else (if j = 404 then 0x803fa2cfff430c9c466891bee98d963c4e1 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 193 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 193 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 193 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 193 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 193 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 193 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 193 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 193 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 193 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 193 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 193 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 193 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 193 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 193 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 193 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 193 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 193 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 193 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 193 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 193 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 193 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 193 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 193 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 193 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 193 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 193 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 193. -/
theorem checked : Rows 193 194 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row193

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
