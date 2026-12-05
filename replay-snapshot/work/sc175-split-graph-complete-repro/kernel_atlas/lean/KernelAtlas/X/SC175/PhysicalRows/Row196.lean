import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row196

private def orth (j : Nat) : Nat := (if j < 143 then (if j < 98 then (if j < 61 then (if j < 20 then (if j = 8 then 0x4ef427bff6d9024af80603d92c939403bd else 0) else (if j < 39 then (if j = 20 then 0x9b0233d3d8357ff620d70477a543668859e else 0) else (if j = 39 then 0x8e401443cc2a7e85ad2913fa66135b6d179 else 0))) else (if j < 81 then (if j < 74 then (if j = 61 then 0xb1c01ef4da671c7d18c0d2d6160ce9f8d05 else 0) else (if j = 74 then 0x7e407467ff4f52dca15659f7939534efd47 else 0)) else (if j < 89 then (if j = 81 then 0x9684750bff4f945c2932517164d12fff146 else 0) else (if j = 89 then 0x16b1a2e3ef56cb064bbd6438f005b871b62 else 0)))) else (if j < 129 then (if j < 106 then (if j < 101 then (if j = 98 then 0xe83da5f422f8554e05ab45945ffca2f2d3a else 0) else (if j = 101 then 0x8e401443e237bed479242d3a548fcd6611f else 0)) else (if j < 108 then (if j = 106 then 0x1b0f1cbff75ca35c7a36f3c00f9b63cf9c else 0) else (if j = 108 then 0xae830ffc3663d6ada969f6d5d43556f5c8e else 0))) else (if j < 137 then (if j < 133 then (if j = 129 then 0xeb7325f473e64fddb60c58134dccfdffcfd else 0) else (if j = 133 then 0x8cc0142bf63753ee0166463c64bd2eea11e else 0)) else (if j < 140 then (if j = 137 then 0x8fc153dfff5a8dfd09805877e35d72f5d01 else 0) else (if j = 140 then 0x8542045fca3a3ff4711c227df43b876dd4c else 0))))) else (if j < 242 then (if j < 198 then (if j < 148 then (if j = 143 then 0xb481dffca26097ad2d17dd586624eef98a8 else 0) else (if j < 153 then (if j = 148 then 0xabc3d48bff5390cc596e4d32b5216efc4fa else 0) else (if j = 153 then 0xdf3148bec54cde3dbcc407ab35d4c4cbff else 0))) else (if j < 227 then (if j < 219 then (if j = 198 then 0x2339d383ee28d096a3de5fb4f0057393b70 else 0) else (if j = 219 then 0x8f801ec8a16fd46d1564e85ed3f14dd5cd3 else 0)) else (if j < 241 then (if j = 227 then 0x9640724fbc437ff55d4d1bba344f7089147 else 0) else (if j = 241 then 0xac001f3495609a1d5126f39594b53aeb8c5 else 0)))) else (if j < 347 then (if j < 249 then (if j < 246 then (if j = 242 then 0x75c095bbde287ff478f5257ec4e3b64e159 else 0) else (if j = 246 then 0x8dc01f9cd46f91ad0d2acde47590e0dc0cd else 0)) else (if j < 334 then (if j = 249 then 0x9fc5938bef51140c21a464af44e94cffcf5 else 0) else (if j = 334 then 0xb2d2273d27210154f7764bff1959848750 else 0))) else (if j < 363 then (if j < 360 then (if j = 347 then 0xaad839bd7664ef41fb44bbff2796a4a7a2 else 0) else (if j = 360 then 0x11f6638fff50502523935af5e305225cfe1 else 0)) else (if j < 378 then (if j = 363 then 0x76801343d14bd26e018a5abd837951dcd1d else 0) else (if j = 378 then 0x1476c3abff3a4e3577ee46fc2091688238f else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 378 then (if j < 363 then (if j = 255 then 0x800013324d6a31c6da6e7263d792a651e29 else 0) else (if j = 363 then 0x8000173e008e25457e46905f17ea655aa05 else 0)) else (if j < 402 then (if j = 378 then 0x80001b39dc95a3d5dd4e89a1994e61595a8 else 0) else (if j = 402 then 0x800012274c8e496dcde96c62b8a65085197 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 196 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 196 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 196 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 196 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 196 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 196 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 196 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 196 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 196 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 196 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 196 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 196 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 196 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 196 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 196 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 196 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 196 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 196 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 196 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 196 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 196 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 196 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 196 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 196 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 196 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 196 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 196. -/
theorem checked : Rows 196 197 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row196

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
