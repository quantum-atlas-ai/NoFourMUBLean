import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row289

private def orth (j : Nat) : Nat := (if j < 203 then (if j < 105 then (if j < 57 then (if j < 6 then (if j = 4 then 0xae0223bd53ffcb4fdd15571e3e892fe984a else 0) else (if j < 22 then (if j = 6 then 0x83fff75b4b44b7c2d99b3afb944b385f196 else 0) else (if j = 22 then 0xf135bead1d38942ffd14fc166514a7eb511 else 0))) else (if j < 80 then (if j < 62 then (if j = 57 then 0x7b3ff4f31b5a1cd3a38c423544ad5177f49 else 0) else (if j = 62 then 0x7a3ff433736119822fda37fb34192769f9b else 0)) else (if j < 100 then (if j = 80 then 0x880014c50eedcf3f354a49552ec90efb8da else 0) else (if j = 100 then 0xb00325095fffd23f007d50253e1cfbdbc7c else 0)))) else (if j < 158 then (if j < 122 then (if j < 111 then (if j = 105 then 0xc8b945a34941974ffcd639bb8694fae8d20 else 0) else (if j = 111 then 0x8e804464e4ffd3bf5cf24a584f90b7f48e6 else 0)) else (if j < 145 then (if j = 122 then 0xdc780eb98e2ed4dffcbddf9c569804e4581 else 0) else (if j = 145 then 0x91bf57ab705b3ac0058d573fe333b23d134 else 0))) else (if j < 193 then (if j < 184 then (if j = 158 then 0xe379bed140269b4ffcbff3d0667c69f953e else 0) else (if j = 184 then 0xcef404f6fb4c15affd3f52be956113ca538 else 0)) else (if j < 197 then (if j = 193 then 0x7cbff5a32d2bdff35fe633b334453aa4b21 else 0) else (if j = 197 then 0xd5b4c4e3235b8faffd3e5e7bf44130d712b else 0))))) else (if j < 275 then (if j < 259 then (if j < 211 then (if j = 203 then 0xadc453d121ffd0ef19175b9cbe38d9f6c84 else 0) else (if j < 222 then (if j = 211 then 0xc076b60b0f47963ffcf0437f15b4f6c897d else 0) else (if j = 222 then 0xdc3684ab855110affd045238d51d07fe8e3 else 0))) else (if j < 263 then (if j < 261 then (if j = 259 then 0xdeb7cdd93237dc8ffcb2f98f0500daea568 else 0) else (if j = 261 then 0x843ff45345745be2b36c3f7e8531165336d else 0)) else (if j < 265 then (if j = 263 then 0x7d7ff41b554b9ab36ff03ab5c339778ef3a else 0) else (if j = 265 then 0x9a4015554ef40f9f44c3469fde2940e009f else 0)))) else (if j < 364 then (if j < 312 then (if j < 291 then (if j = 275 then 0xe8f12e88ff3d58bf111ae7d3c5d4b9ffcf9 else 0) else (if j = 291 then 0x703ff61b514c5c31cbc32e387588fa6d7af else 0)) else (if j < 330 then (if j = 312 then 0x87be13eb4d6e1a52a7b43bbff3fd645c73f else 0) else (if j = 330 then 0xd3f7159f6e4d8ffffcf741be351555e18f8 else 0))) else (if j < 381 then (if j < 374 then (if j = 364 then 0xcdf6851b594fd3effce54efdb4dcdde1d4e else 0) else (if j = 374 then 0xe7b13e7ce3361b4f7914ffd294dd05e390e else 0)) else (if j < 395 then (if j = 381 then 0x803f54bb6648daf26bff2cfca381688033a else 0) else (if j = 395 then 0xf1f0cee54334148ffceef01e654c47e8d1e else 0))))))
private def unbiased (j : Nat) : Nat := (if j = 405 then 0x803ff3edbe9cad125b6eb5d8a7154fc3d7c else 0)

private theorem window0 : allNat 16 (fun d => checkPair 289 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 289 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 289 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 289 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 289 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 289 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 289 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 289 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 289 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 289 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 289 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 289 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 289 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 289 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 289 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 289 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 289 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 289 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 289 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 289 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 289 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 289 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 289 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 289 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 289 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 289 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 289. -/
theorem checked : Rows 289 290 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row289

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
