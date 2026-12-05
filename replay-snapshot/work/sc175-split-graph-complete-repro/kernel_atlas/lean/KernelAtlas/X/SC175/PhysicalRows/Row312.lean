import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row312

private def orth (j : Nat) : Nat := (if j < 204 then (if j < 109 then (if j < 43 then (if j < 16 then (if j < 14 then (if j = 2 then 0xb400160cafdd13aff5244dcdccece0e224a else 0) else (if j = 14 then 0xce3e8518bdf458e35fc82f541ffccc617b3 else 0)) else (if j < 25 then (if j = 16 then 0x717d7483ff33d6d533593577d6f96736faf else 0) else (if j = 25 then 0xce3ffdcc71f263c3c925e2984fe87c6c8ca else 0))) else (if j < 67 then (if j < 58 then (if j = 43 then 0x6dfff56bec3b9ab3b3353877f8813f3f745 else 0) else (if j = 58 then 0xc3b9854cfdf4d84453443f57eca10a553ff else 0)) else (if j < 75 then (if j = 67 then 0xa903354116e7925ffcd949cf9e1cc6ebde3 else 0) else (if j = 75 then 0x807ff711553b72f5cb5a4f56a597834ff32 else 0)))) else (if j < 163 then (if j < 150 then (if j < 117 then (if j = 109 then 0x6cff5493ff279814c78c3a3cf748eb44f79 else 0) else (if j = 117 then 0x7bfff8bd1d2af6d4cb693edab3d77b457d6 else 0)) else (if j < 160 then (if j = 150 then 0xeb3aae88e4fa9f347080ffd1efc4e9470ee else 0) else (if j = 160 then 0xa28016092ade911f54f44d8fdf4ce8df196 else 0))) else (if j < 190 then (if j < 169 then (if j = 163 then 0xc3787c00f5d1e8f588d3d3160ffd576506b else 0) else (if j = 169 then 0xcfbe64f8c4f895d427b547162ffcb14aba9 else 0)) else (if j < 200 then (if j = 190 then 0x75bd84ebff389a33ab5938758959383675f else 0) else (if j = 200 then 0x773f3b051d2972e48b2d56dcd0c36d4f3ff else 0))))) else (if j < 287 then (if j < 245 then (if j < 235 then (if j < 231 then (if j = 204 then 0xd07c64c8f0f5d644239b2e936df52f597ff else 0) else (if j = 231 then 0xdffab434f8f952446bd84c102ffd133fbbe else 0)) else (if j < 237 then (if j = 235 then 0xb9bf26347ffc9ad30795241a3e34af64bff else 0) else (if j = 237 then 0xbec676247dd8171ffd2855ceecf8abd467f else 0))) else (if j < 250 then (if j < 247 then (if j = 245 then 0xe239feccf7e72033a4cee9508ffca0700f4 else 0) else (if j = 247 then 0x7abff9654d46ae13e367525763475d65b7e else 0)) else (if j < 266 then (if j = 250 then 0x9d40164cb6e2d6cf60e83991dce8dbeaa3e else 0) else (if j = 266 then 0xbec5c4dd11e090fffd28614bde30d5d7dfe else 0)))) else (if j < 366 then (if j < 325 then (if j < 289 then (if j = 287 then 0xd17ffcd0dde9a75474b7f5551fb1635443a else 0) else (if j = 289 then 0x78be13bbff3fd645c73f3eb4d6e1a52a7b4 else 0)) else (if j < 336 then (if j = 325 then 0x787ff3e7d6345895ff5840f8c5ed333efc8 else 0) else (if j = 336 then 0xddbffe40e2ed5e3408f4f1d3befcbb628fa else 0))) else (if j < 384 then (if j < 371 then (if j = 366 then 0xc23d4628a9f595b3cfa92395de511c597ff else 0) else (if j = 371 then 0x70fe0503ff2356954b79317a756123483f9 else 0)) else (if j < 401 then (if j = 384 then 0xb67e367464e95ab3a3c82698bffcc26d366 else 0) else (if j = 401 then 0xcebc44148effd584cbe444d79f589c423fa else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j = 268 then 0x80001445e2b6141822eb516f5860f6b91d4 else 0) else (if j < 393 then (if j = 392 then 0x803ffd91b91c6b26462f24b15a1478c6643 else 0) else (if j = 393 then 0x803e4b9668703ff3302851b5418ec07be54 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 312 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 312 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 312 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 312 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 312 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 312 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 312 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 312 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 312 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 312 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 312 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 312 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 312 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 312 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 312 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 312 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 312 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 312 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 312 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 312 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 312 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 312 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 312 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 312 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 312 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 312 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 312. -/
theorem checked : Rows 312 313 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row312

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
