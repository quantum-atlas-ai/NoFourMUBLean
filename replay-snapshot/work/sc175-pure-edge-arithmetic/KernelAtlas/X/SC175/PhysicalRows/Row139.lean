import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row139

private def orth (j : Nat) : Nat := (if j < 140 then (if j < 81 then (if j < 48 then (if j < 39 then (if j < 20 then (if j = 15 then 0xdd7ff8211a3373149bba5413f2d3e5447c7 else 0) else (if j = 20 then 0x7d3ffee0feeae174cc55fb901fb50e49cef else 0)) else (if j < 41 then (if j = 39 then 0x817ffd40fee422657c9df3933ef562410dc else 0) else (if j = 41 then 0x57c67e070e005e09912dc5b696c9043e1d3 else 0))) else (if j < 73 then (if j < 50 then (if j = 48 then 0xd5b7c30933f59594bfab4850edf1294b7ff else 0) else (if j = 50 then 0x7d3ff4a95cea91af18f0540dce58dae69ca else 0)) else (if j < 74 then (if j = 73 then 0x6ffff534d5e7579f48f74cd07ca8a5ec645 else 0) else (if j = 74 then 0x8fc0143ba52e5a45ff7240fa35e8f2473d3 else 0)))) else (if j < 129 then (if j < 98 then (if j < 87 then (if j = 81 then 0xb740e3bfff3bd8048783413937e54722f9f else 0) else (if j = 87 then 0xe63987bd282c7673f3d540536403c6413ff else 0)) else (if j < 101 then (if j = 98 then 0xc5bd44d0bff259136fd94295effc885aba6 else 0) else (if j = 101 then 0x73bffdb0cedea1b504efe194af34ba6291e else 0))) else (if j < 137 then (if j < 133 then (if j = 129 then 0xe47b3434a7fd9254d3fd45142ffcd137ffb else 0) else (if j = 133 then 0xa2018443ff1d1924fbac393bf790d3397c1 else 0)) else (if j < 138 then (if j = 137 then 0x998113bfde281626c780383c250d323abff else 0) else (if j = 138 then 0xf93b25914e1cb825d7e54d4fa4ffff2a7e9 else 0))))) else (if j < 244 then (if j < 216 then (if j < 173 then (if j < 148 then (if j = 140 then 0x79fffed50de05cb4c8bfe34f9f8c9d65d63 else 0) else (if j = 148 then 0xbdc5b41bff369764b77e373617ad6025be3 else 0)) else (if j < 192 then (if j = 173 then 0xf63de608ae3efe73bbff1a1a062bcb32bd9 else 0) else (if j = 192 then 0x52c34e1b93006408b879d6783754c03c59e else 0))) else (if j < 232 then (if j < 227 then (if j = 216 then 0xd3bb34b4d1ec9464a3e33891effd00583a1 else 0) else (if j = 227 then 0x7ffcbd2d07d32355b0c1d8921ffd125f4f0 else 0)) else (if j < 242 then (if j = 232 then 0x7dfff4d0f4e5137f5d355f4b7d00ced426e else 0) else (if j = 242 then 0x78bffe3d0ce3586564fae394ad8ca2575c6 else 0)))) else (if j < 293 then (if j < 257 then (if j < 249 then (if j = 244 then 0x76bff630d0d3da4e2d2653534c6ccdd9a32 else 0) else (if j = 249 then 0xb383b297c33898768b8c48f5569154247ff else 0)) else (if j < 262 then (if j = 257 then 0xc579e47d08f4d8d3a7914055cd94e057fff else 0) else (if j = 262 then 0x777ff5ad03e6194ea0be42d52e48aaef1ac else 0))) else (if j < 362 then (if j < 317 then (if j = 293 then 0x7dbff54989dc938dc90a57125e60fbe056b else 0) else (if j = 317 then 0xd23853d91fe69524cbce558feffd124cb69 else 0)) else (if j < 363 then (if j = 362 then 0xdc737709332c3555bf985bd1b46fff42354 else 0) else (if j < 372 then (if j = 363 then 0x8041041fc018d9c68f963cfcb528b4513ff else 0) else (if j = 372 then 0xc73a8534c9f65664838b3f5a1d5cd64d7ff else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 327 then (if j = 129 then 0x8000179a21692079fdcf88e8d7297d8f9cb else 0) else (if j = 327 then 0x803fffadbe3427f64577ced909a15cc3863 else 0)) else (if j < 385 then (if j = 379 then 0x800019eefb2216a9aa2d8ee889b91b68a12 else 0) else (if j = 385 then 0x803a220673ffd076f6495aa1aeb8e3b1924 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 139 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 139 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 139 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 139 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 139 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 139 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 139 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 139 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 139 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 139 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 139 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 139 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 139 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 139 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 139 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 139 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 139 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 139 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 139 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 139 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 139 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 139 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 139 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 139 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 139 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 139 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 139. -/
theorem checked : Rows 139 140 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row139

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
