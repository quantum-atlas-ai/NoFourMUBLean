import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row194

private def orth (j : Nat) : Nat := (if j < 140 then (if j < 39 then (if j < 20 then (if j < 10 then (if j < 8 then (if j = 3 then 0xeefc3327dc7e11623fc041bfc2a52d4a7ff else 0) else (if j = 8 then 0x7a3ff4b11bd7d1ddbdce6f947d0540e58e4 else 0)) else (if j < 15 then (if j = 10 then 0xceb7a32b9063106f49424dfff2e97edbd23 else 0) else (if j = 15 then 0xa101a457745efff30d3a42fa817fb172574 else 0))) else (if j < 34 then (if j < 28 then (if j = 20 then 0x79ffff90a864147ec8ebf559332110ead16 else 0) else (if j = 28 then 0xe8b664a7858b8fd187c632bff3f17236fee else 0)) else (if j < 37 then (if j = 34 then 0xecfb33fff341d32ffcd63cbf939ce9fb558 else 0) else (if j = 37 then 0xe4f9f40be55dcedf7cd6433ff24541f594d else 0)))) else (if j < 101 then (if j < 87 then (if j < 52 then (if j = 39 then 0x7b7d4ffc9963535e291ce5d7e46106fa0e4 else 0) else (if j = 52 then 0xd6fcf33f86a8cff29b6349fe14c14e1efff else 0)) else (if j < 89 then (if j = 87 then 0x9500146b8b567c43496b4636b2cbb680912 else 0) else (if j = 89 then 0x81fff4ecdacad31e3601510daed554df15c else 0))) else (if j < 121 then (if j < 106 then (if j = 101 then 0x80bfbffcf45f930e28d5db9d756492ef912 else 0) else (if j = 106 then 0x83fff498a4df516e91fe598e9e9127f5512 else 0)) else (if j < 138 then (if j = 121 then 0xd379a3d7dc6b0e5e4d0a4c37334993ffcf8 else 0) else (if j = 138 then 0x86c0156b74583c62c95a4c3db267ae5c13e else 0))))) else (if j < 300 then (if j < 207 then (if j < 187 then (if j < 173 then (if j = 140 then 0x82ffff010268162d88dbdb175534e6ee134 else 0) else (if j = 173 then 0xa20015274f4f7c8491403bb463478d77d8f else 0)) else (if j < 198 then (if j = 187 then 0x8cbffe780f98e081af7de35df2d4fa60b62 else 0) else (if j = 198 then 0x8a7ff5ccfad1d7de19494ada4e452dcbd45 else 0))) else (if j < 242 then (if j < 227 then (if j = 207 then 0xdc3773278d8810c36ba448bff1e5a95037d else 0) else (if j = 227 then 0x837fff54ef734e5da91fd75f644ce3e9d0f else 0)) else (if j < 285 then (if j = 242 then 0x86feffd4e15999de1ca0de14d5b0aeffd22 else 0) else (if j = 285 then 0xd3ff0203fb5d8eefc13157bf31c94affcf4 else 0)))) else (if j < 356 then (if j < 334 then (if j < 320 then (if j = 300 then 0xd33853bbc154139ead1d487674c562ffce7 else 0) else (if j = 320 then 0xc5fff20fbb708def614952bdb28dc8efcb1 else 0)) else (if j < 343 then (if j = 334 then 0x823ff514d8c7123d7e4567490d614ff754f else 0) else (if j = 343 then 0xab40753785463ff3bd28307c8283867118d else 0))) else (if j < 376 then (if j < 362 then (if j = 356 then 0xc679c33f52a694e3a30e523ff461882df61 else 0) else (if j = 362 then 0x7c0175fb9459bd1241275079729fff58521 else 0)) else (if j < 399 then (if j = 376 then 0xd636541be75ad27dfd0151b613d520ffd46 else 0) else (if j = 399 then 0xdc7bc39fba580f4fd51739bff3f174efceb else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 393 then (if j = 365 then 0x8000181186386cc9de51a198161e679f18f else 0) else (if j < 399 then (if j = 393 then 0x803ffbd4fd9bb265d10677a8d4d9737eaf2 else 0) else (if j = 399 then 0x80001a99ef6022f56264a31a46422a7224f else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 194 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 194 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 194 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 194 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 194 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 194 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 194 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 194 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 194 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 194 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 194 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 194 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 194 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 194 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 194 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 194 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 194 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 194 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 194 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 194 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 194 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 194 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 194 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 194 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 194 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 194 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 194. -/
theorem checked : Rows 194 195 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row194

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
