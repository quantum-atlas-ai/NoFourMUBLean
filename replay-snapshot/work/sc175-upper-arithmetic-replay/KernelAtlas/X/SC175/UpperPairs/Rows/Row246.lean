import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row246
private def orth (j : Nat) : Nat := (if j < 282 then (if j < 269 then (if j < 254 then (if j = 248 then 0x7efff4898b22fb545bfd865002f7674979e else 0) else (if j < 264 then (if j = 254 then 0xc2d0c899effce76d0a6c5082d8e785b920 else 0) else (if j = 264 then 0xa7433cfe415a801e298bf31ae464bffa0c7 else 0))) else (if j < 272 then (if j = 269 then 0x8ac3ec96465e464dcd45ffd4e5c0eadb0ec else 0) else (if j < 278 then (if j = 272 then 0x7e3ff317734d3c269d2b33bd349bba53532 else 0) else (if j = 278 then 0x74fde371793c3b4423ff6a50937bd541f94 else 0)))) else (if j < 352 then (if j < 307 then (if j = 282 then 0xfb4ee5da338fff56c88f18be667ce2ad6b else 0) else (if j < 335 then (if j = 307 then 0x803ff3e5704ebdb2bfd3600da38fac55fbf else 0) else (if j = 335 then 0x24766df950493ff41d07fbcd743b9757d37 else 0))) else (if j < 377 then (if j < 355 then (if j = 352 then 0xbae2dd174ff44b5b562ffc7aefd714a52e else 0) else (if j = 355 then 0x14f04df9b92c3eb508ebffcdc73f5c35d23 else 0)) else (if j < 387 then (if j = 377 then 0x11b74e9d7f3afff404f0fb0a250fc14894b else 0) else (if j = 387 then 0x26392ed92746be245d11e552b433ff45520 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j = 402 then 0x80001726ad86d089d9f075e179d228651e2 else 0) else (if j < 405 then (if j = 403 then 0x803ffab739a38405c9da4fac2712b7715c1 else 0) else (if j = 405 then 0x80390795a5a1c5b657ff2367978a5a69f17 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 246 orth unbiased (246 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 246 orth unbiased (246 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 246 orth unbiased (246 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 246 orth unbiased (246 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 246 orth unbiased (246 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 246 orth unbiased (246 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 246 orth unbiased (246 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 246 orth unbiased (246 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 246 orth unbiased (246 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 246 orth unbiased (246 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 2 (fun d => checkPair 246 orth unbiased (246 + (160 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 246 pass both released edge tests. -/
theorem checked : Rows 246 247 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 2)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
  · exact window160
end Row246

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
