import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row219
private def orth (j : Nat) : Nat := (if j < 282 then (if j < 269 then (if j < 254 then (if j = 248 then 0x737ff389b929b6861bd19310e4d71f31f8b else 0) else (if j < 264 then (if j = 254 then 0xee8edb549ffd376108fd44e5d3e72574ab else 0) else (if j = 264 then 0xa6407eb9e043074e0571f296b4ecc1ffcd0 else 0))) else (if j < 278 then (if j < 272 then (if j = 269 then 0x88015e31f945cc9dc52affd0a630f0df8fd else 0) else (if j = 272 then 0x833ff0b3824ef8e86d6f2a3d341bed6190c else 0)) else (if j < 280 then (if j = 278 then 0x6b3f72519f3879755fff7910a47fb52af92 else 0) else (if j = 280 then 0x91001f21ad4c515cf109d99114656aed152 else 0)))) else (if j < 352 then (if j < 307 then (if j = 282 then 0x13730ffd5f37384674a4df0d8617fb29587 else 0) else (if j < 335 then (if j = 307 then 0x76fff3398e54399463a26d0e54cb7a43bad else 0) else (if j = 335 then 0x1e36bffcfb47fb74d0fbf74cb443da4e933 else 0))) else (if j < 377 then (if j < 355 then (if j = 352 then 0xdaace8d28ff8955614affcbeea985470f7 else 0) else (if j = 355 then 0x8309ffd7428fc156ccef78cb6c3d12a92c else 0)) else (if j < 387 then (if j = 377 then 0x15354fe55140f804d8fee18ae4d7ff49174 else 0) else (if j = 387 then 0x2e755fa90b4b75859920cd95047fff48d39 else 0)))))
private def unbiased (j : Nat) : Nat := (if j = 402 then 0x80001722c68b8efa1dcf846259d63d591b4 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 219 orth unbiased (219 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 219 orth unbiased (219 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 219 orth unbiased (219 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 219 orth unbiased (219 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 219 orth unbiased (219 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 219 orth unbiased (219 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 219 orth unbiased (219 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 219 orth unbiased (219 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 219 orth unbiased (219 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 219 orth unbiased (219 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 219 orth unbiased (219 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 13 (fun d => checkPair 219 orth unbiased (219 + (176 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 219 pass both released edge tests. -/
theorem checked : Rows 219 220 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window176
end Row219

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
