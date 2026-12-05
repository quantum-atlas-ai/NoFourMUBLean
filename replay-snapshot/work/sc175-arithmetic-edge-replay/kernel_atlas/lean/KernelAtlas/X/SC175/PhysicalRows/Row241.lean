import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row241

private def orth (j : Nat) : Nat := (if j < 205 then (if j < 113 then (if j < 30 then (if j < 24 then (if j < 18 then (if j = 11 then 0x803ff3a942603834b3a577189313823b768 else 0) else (if j = 18 then 0x7dfff31f7a3bf657e5714cb94427d44793f else 0)) else (if j < 29 then (if j = 24 then 0x833ff203d7447856d95e58bad31ffe39946 else 0) else (if j = 29 then 0x66c01eb0d05b4e8ec97dded10475ededcb4 else 0))) else (if j < 60 then (if j < 42 then (if j = 30 then 0x8752fd911ed88c5715afcceaffd4a3310d else 0) else (if j = 42 then 0x7cc01eb1795691bd7909e911a4e55ae112b else 0)) else (if j < 85 then (if j = 60 then 0x10f24fc8acf70e946185ffd17e79a05345f else 0) else (if j < 96 then (if j = 85 then 0x797fa219327278c4f3b6551753b7ff2ff8c else 0) else (if j = 96 then 0x1b3adffca6e24fc57d76fc54ee8d67418b2 else 0))))) else (if j < 135 then (if j < 125 then (if j < 116 then (if j = 113 then 0x32b55fb51f4733554952c755a44fff48955 else 0) else (if j = 116 then 0x2fba1f10da4dbc544157ffd5748379514cc else 0)) else (if j < 132 then (if j = 125 then 0x2137ff508ee3cf3491f8ffd44ed503528bb else 0) else (if j < 134 then (if j = 132 then 0x48401fb0fa43111fc90bf248b581f3e88b7 else 0) else (if j = 134 then 0x57c01e70d963549e192edd8cf51215cf922 else 0)))) else (if j < 159 then (if j < 156 then (if j = 135 then 0x82fff441585ef7650767771564071c4ab86 else 0) else (if j = 156 then 0x23f60ef909493cd528feffd104b77a45d33 else 0)) else (if j < 161 then (if j = 159 then 0x7d3ff3a79047b495e1a771b464379c39167 else 0) else (if j < 196 then (if j = 161 then 0x34ba6ffce34eb693f97ddc95331bf25c911 else 0) else (if j = 196 then 0x54001f39594b53aeb8c5f3495609a1d5126 else 0)))))) else (if j < 280 then (if j < 254 then (if j < 215 then (if j < 209 then (if j = 205 then 0x81fff2f3c84678a5358c8637b3d38e2dd33 else 0) else (if j = 209 then 0x2578cfd4c949bd551102ffd544dbbf344e7 else 0)) else (if j < 218 then (if j = 215 then 0x7cbff3956288b5b48b1a499704c3bd47760 else 0) else (if j < 248 then (if j = 218 then 0x8b7ff15bce59f90539966ffc22efae4b4e8 else 0) else (if j = 248 then 0x777ff2bd6758377673776d52554f37357c7 else 0)))) else (if j < 269 then (if j < 264 then (if j = 254 then 0x131ffa902ffcfe584b5ef8f1e921e47471 else 0) else (if j = 264 then 0x87001ef53f540a4e856eee55041947fb4be else 0)) else (if j < 272 then (if j = 269 then 0x6bc15ebd66518deeb91affcf156157e10dd else 0) else (if j < 278 then (if j = 272 then 0x8b3ff0b3d8527a06a5694c3fb2e3f053cde else 0) else (if j = 278 then 0x6ffff1695b62f995efab595264e7cb2afc6 else 0))))) else (if j < 335 then (if j < 307 then (if j < 282 then (if j = 280 then 0x75401f39325c117d9913db50839dd7e812e else 0) else (if j = 282 then 0x21b73ffd0744b985f0d5e29294a3f92f170 else 0)) else (if j < 308 then (if j = 307 then 0x7c3ff2f54a7cb964bb434dd0e53b8246fd0 else 0) else (if j < 314 then (if j = 308 then 0x7fbff34fd836b736fd4862f673e7da241ab else 0) else (if j = 314 then 0x88fff2ef8f47b836a16d637ba41f7e47118 else 0)))) else (if j < 355 then (if j < 352 then (if j = 335 then 0x2b7abffca4527d845128fbd242a3db5311e else 0) else (if j = 352 then 0x18308ed115e808d57dacffcf6ec52c45519 else 0)) else (if j < 377 then (if j = 355 then 0x1634effd20373ca50cf8f6d035d3cc2e929 else 0) else (if j < 387 then (if j = 377 then 0x23b98fe10949f9c4851ce4cf9373ff4c168 else 0) else (if j = 387 then 0x3bf87fc0c257f6553d3cd198836fff4a131 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j < 361 then (if j = 280 then 0x800015ce36a65d57361b80e64905c7665f8 else 0) else (if j = 361 then 0x80001552b3365dd92af979e2c6ddc184e61 else 0)) else (if j < 403 then (if j = 402 then 0x800016eecd8c12e9a1b28ce55946365998b else 0) else (if j = 403 then 0x803ff9271fbd0694de0583f00766536e10d else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 241 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 241 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 241 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 241 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 241 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 241 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 241 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 241 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 241 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 241 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 241 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 241 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 241 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 241 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 241 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 241 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 241 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 241 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 241 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 241 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 241 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 241 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 241 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 241 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 241 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 241 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 241. -/
theorem checked : Rows 241 242 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row241

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
