import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row241
private def orth (j : Nat) : Nat := (if j < 307 then (if j < 272 then (if j < 264 then (if j < 254 then (if j = 248 then 0x777ff2bd6758377673776d52554f37357c7 else 0) else (if j = 254 then 0x131ffa902ffcfe584b5ef8f1e921e47471 else 0)) else (if j < 269 then (if j = 264 then 0x87001ef53f540a4e856eee55041947fb4be else 0) else (if j = 269 then 0x6bc15ebd66518deeb91affcf156157e10dd else 0))) else (if j < 280 then (if j < 278 then (if j = 272 then 0x8b3ff0b3d8527a06a5694c3fb2e3f053cde else 0) else (if j = 278 then 0x6ffff1695b62f995efab595264e7cb2afc6 else 0)) else (if j < 282 then (if j = 280 then 0x75401f39325c117d9913db50839dd7e812e else 0) else (if j = 282 then 0x21b73ffd0744b985f0d5e29294a3f92f170 else 0)))) else (if j < 352 then (if j < 314 then (if j < 308 then (if j = 307 then 0x7c3ff2f54a7cb964bb434dd0e53b8246fd0 else 0) else (if j = 308 then 0x7fbff34fd836b736fd4862f673e7da241ab else 0)) else (if j < 335 then (if j = 314 then 0x88fff2ef8f47b836a16d637ba41f7e47118 else 0) else (if j = 335 then 0x2b7abffca4527d845128fbd242a3db5311e else 0))) else (if j < 377 then (if j < 355 then (if j = 352 then 0x18308ed115e808d57dacffcf6ec52c45519 else 0) else (if j = 355 then 0x1634effd20373ca50cf8f6d035d3cc2e929 else 0)) else (if j < 387 then (if j = 377 then 0x23b98fe10949f9c4851ce4cf9373ff4c168 else 0) else (if j = 387 then 0x3bf87fc0c257f6553d3cd198836fff4a131 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j < 361 then (if j = 280 then 0x800015ce36a65d57361b80e64905c7665f8 else 0) else (if j = 361 then 0x80001552b3365dd92af979e2c6ddc184e61 else 0)) else (if j < 403 then (if j = 402 then 0x800016eecd8c12e9a1b28ce55946365998b else 0) else (if j = 403 then 0x803ff9271fbd0694de0583f00766536e10d else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 241 orth unbiased (241 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 241 orth unbiased (241 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 241 orth unbiased (241 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 241 orth unbiased (241 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 241 orth unbiased (241 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 241 orth unbiased (241 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 241 orth unbiased (241 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 241 orth unbiased (241 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 241 orth unbiased (241 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 241 orth unbiased (241 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 7 (fun d => checkPair 241 orth unbiased (241 + (160 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 241 pass both released edge tests. -/
theorem checked : Rows 241 242 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 7)] (by decide +kernel)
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
end Row241

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
