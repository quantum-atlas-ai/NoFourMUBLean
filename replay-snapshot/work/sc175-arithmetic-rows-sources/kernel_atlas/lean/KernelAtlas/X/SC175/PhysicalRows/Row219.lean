import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row219

private def orth (j : Nat) : Nat := (if j < 205 then (if j < 113 then (if j < 42 then (if j < 29 then (if j < 24 then (if j = 11 then 0x797fe3f1803bf84447ff9396e2ff743533d else 0) else (if j = 24 then 0x793ff23f793ff75871673b38046bf84556e else 0)) else (if j < 30 then (if j = 29 then 0x84001e697349cd1ded81dbd2253d7bf20dd else 0) else (if j = 30 then 0x56cfebd45ffcb55c4e7ee0baf41c93c903 else 0))) else (if j < 85 then (if j < 60 then (if j = 42 then 0x99801e76124691dc98f5ea1215d8e6e1956 else 0) else (if j = 60 then 0x136afea4e9ffcfe4a149eecf1dcdf659885 else 0)) else (if j < 96 then (if j = 85 then 0x733e72b9704df8a48bff6e15a39fe82fb61 else 0) else (if j = 96 then 0xcb43f10dfffcf25a902f3cffe89dc43ca5 else 0)))) else (if j < 134 then (if j < 125 then (if j < 116 then (if j = 113 then 0x25f1afa9673af235bd32c19115abff4556b else 0) else (if j = 116 then 0x1ff6ff1d393f7b448d2bffd065cf854a4da else 0)) else (if j < 132 then (if j = 125 then 0x1132af04b8ffcd947991ff4f0f1d63500a7 else 0) else (if j = 132 then 0x67801ecd993810fe8126ea0a16658fe68f5 else 0))) else (if j < 156 then (if j < 135 then (if j = 134 then 0x74c01e317b52553cd12ad74db5fda8d095f else 0) else (if j = 135 then 0x7d7ff481a838b644b3c69993b3cb0c43755 else 0)) else (if j < 161 then (if j = 156 then 0x16b25f0d5f3dfb859cc8ffcbe60b813f543 else 0) else (if j < 196 then (if j = 161 then 0x26b68ffd374374746d5bd60fd4bbf25852b else 0) else (if j = 196 then 0x70801e85ed3f14dd5cd3ec8a16fd46d1564 else 0)))))) else (if j < 278 then (if j < 248 then (if j < 215 then (if j < 209 then (if j = 205 then 0x75bff36b6c4238b6698c7035d5038933d4b else 0) else (if j = 209 then 0x16353fc92a397cf56cd4ffd09613c82dcf5 else 0)) else (if j < 218 then (if j = 215 then 0x76fff3ada35bb6144f9065949453bb4174c else 0) else (if j = 218 then 0x81fff153755778d6d99652bad407ae56101 else 0))) else (if j < 264 then (if j < 254 then (if j = 248 then 0x737ff389b929b6861bd19310e4d71f31f8b else 0) else (if j = 254 then 0xee8edb549ffd376108fd44e5d3e72574ab else 0)) else (if j < 269 then (if j = 264 then 0xa6407eb9e043074e0571f296b4ecc1ffcd0 else 0) else (if j < 272 then (if j = 269 then 0x88015e31f945cc9dc52affd0a630f0df8fd else 0) else (if j = 272 then 0x833ff0b3824ef8e86d6f2a3d341bed6190c else 0))))) else (if j < 335 then (if j < 282 then (if j < 280 then (if j = 278 then 0x6b3f72519f3879755fff7910a47fb52af92 else 0) else (if j = 280 then 0x91001f21ad4c515cf109d99114656aed152 else 0)) else (if j < 307 then (if j = 282 then 0x13730ffd5f37384674a4df0d8617fb29587 else 0) else (if j = 307 then 0x76fff3398e54399463a26d0e54cb7a43bad else 0))) else (if j < 355 then (if j < 352 then (if j = 335 then 0x1e36bffcfb47fb74d0fbf74cb443da4e933 else 0) else (if j = 352 then 0xdaace8d28ff8955614affcbeea985470f7 else 0)) else (if j < 377 then (if j = 355 then 0x8309ffd7428fc156ccef78cb6c3d12a92c else 0) else (if j < 387 then (if j = 377 then 0x15354fe55140f804d8fee18ae4d7ff49174 else 0) else (if j = 387 then 0x2e755fa90b4b75859920cd95047fff48d39 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j = 402 then 0x80001722c68b8efa1dcf846259d63d591b4 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 219 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 219 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 219 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 219 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 219 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 219 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 219 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 219 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 219 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 219 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 219 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 219 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 219 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 219 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 219 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 219 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 219 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 219 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 219 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 219 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 219 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 219 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 219 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 219 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 219 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 219 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 219. -/
theorem checked : Rows 219 220 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row219

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
