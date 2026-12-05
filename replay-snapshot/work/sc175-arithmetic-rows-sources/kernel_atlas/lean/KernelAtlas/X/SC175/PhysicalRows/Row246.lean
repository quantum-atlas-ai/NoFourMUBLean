import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row246

private def orth (j : Nat) : Nat := (if j < 205 then (if j < 113 then (if j < 30 then (if j < 24 then (if j < 18 then (if j = 11 then 0x837e14d5483f3b634bff7f95e17bb34ef59 else 0) else (if j = 18 then 0x6f7ff533263579e7a5323835d66b9843585 else 0)) else (if j < 29 then (if j = 24 then 0x757ff45377403b16b91546b874ffc237d7e else 0) else (if j = 29 then 0x88001d21e05ec31e9986e715c4d548f40bb else 0))) else (if j < 85 then (if j < 60 then (if j = 30 then 0x131dda5b2fd04b63518e9851ffdb03ed5f else 0) else (if j = 60 then 0x12ae0dad28ffcc854157e1cacdbe03608d9 else 0)) else (if j < 96 then (if j = 85 then 0x7bfca3b54e51b9d3b3f65e9552cfff4536c else 0) else (if j = 96 then 0x3bafe0535ffc986192def08cf21d746cfd else 0)))) else (if j < 135 then (if j < 125 then (if j < 116 then (if j = 113 then 0x1c747ec994383a746919d10ea5cbff42958 else 0) else (if j = 116 then 0x27361d257846ffa3b13fffd095eb4652ced else 0)) else (if j < 132 then (if j = 125 then 0xd375e0cfaffc944c5bffc49ff7555560e6 else 0) else (if j = 132 then 0x6ac01d55f253878f2d28f68d964558e60cc else 0))) else (if j < 161 then (if j < 156 then (if j = 135 then 0x88bff5297331fc12fffb88d251ab675af7c else 0) else (if j = 156 then 0x22b17ce5aa44fea4f8e2ffcd362f2d4c146 else 0)) else (if j < 196 then (if j = 161 then 0x1b3a4f29623cfef2d13de9cd745bff5850c else 0) else (if j = 196 then 0x72401cde47590e0dc0cdf9cd46f91ad0d2a else 0))))) else (if j < 272 then (if j < 248 then (if j < 215 then (if j < 209 then (if j = 205 then 0x707ff59f6d423c847d3c82f5f587562414f else 0) else (if j = 209 then 0x1fb43db96f42bff4a4f1fdd0b6537c39509 else 0)) else (if j < 218 then (if j = 215 then 0x807ff43975563a92e3c452935303f953f78 else 0) else (if j = 218 then 0x7c3ff4076e55fbf4a95162faa46f7a4651d else 0))) else (if j < 264 then (if j < 254 then (if j = 248 then 0x7efff4898b22fb545bfd865002f7674979e else 0) else (if j = 254 then 0xc2d0c899effce76d0a6c5082d8e785b920 else 0)) else (if j < 269 then (if j = 264 then 0xa7433cfe415a801e298bf31ae464bffa0c7 else 0) else (if j = 269 then 0x8ac3ec96465e464dcd45ffd4e5c0eadb0ec else 0)))) else (if j < 335 then (if j < 282 then (if j < 278 then (if j = 272 then 0x7e3ff317734d3c269d2b33bd349bba53532 else 0) else (if j = 278 then 0x74fde371793c3b4423ff6a50937bd541f94 else 0)) else (if j < 307 then (if j = 282 then 0xfb4ee5da338fff56c88f18be667ce2ad6b else 0) else (if j = 307 then 0x803ff3e5704ebdb2bfd3600da38fac55fbf else 0))) else (if j < 355 then (if j < 352 then (if j = 335 then 0x24766df950493ff41d07fbcd743b9757d37 else 0) else (if j = 352 then 0xbae2dd174ff44b5b562ffc7aefd714a52e else 0)) else (if j < 377 then (if j = 355 then 0x14f04df9b92c3eb508ebffcdc73f5c35d23 else 0) else (if j < 387 then (if j = 377 then 0x11b74e9d7f3afff404f0fb0a250fc14894b else 0) else (if j = 387 then 0x26392ed92746be245d11e552b433ff45520 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j < 402 then (if j = 223 then 0x80001b1a148215350a895e1759527b69a9e else 0) else (if j = 402 then 0x80001726ad86d089d9f075e179d228651e2 else 0)) else (if j < 405 then (if j = 403 then 0x803ffab739a38405c9da4fac2712b7715c1 else 0) else (if j = 405 then 0x80390795a5a1c5b657ff2367978a5a69f17 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 246 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 246 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 246 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 246 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 246 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 246 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 246 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 246 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 246 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 246 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 246 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 246 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 246 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 246 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 246 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 246 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 246 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 246 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 246 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 246 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 246 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 246 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 246 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 246 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 246 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 246 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 246. -/
theorem checked : Rows 246 247 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row246

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
