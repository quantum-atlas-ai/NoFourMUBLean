import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row168

private def orth (j : Nat) : Nat := (if j < 163 then (if j < 97 then (if j < 67 then (if j < 25 then (if j < 2 then (if j = 0 then 0x173442c545ee11150fff570f5f453431fe4 else 0) else (if j = 2 then 0x71801483962d93f603d43cbc164d20347c8 else 0)) else (if j < 31 then (if j = 25 then 0xaee75512a2c3c44cbdd41d0660bff2e7b9 else 0) else (if j = 31 then 0x7dbf44ba68d8905d1cbc66515ffd01e24ca else 0))) else (if j < 78 then (if j < 77 then (if j = 67 then 0x768013435a4911976bbe54396511732eba8 else 0) else (if j = 77 then 0x723efeb918e71b85f869f28d6ffd2b38554 else 0)) else (if j < 84 then (if j = 78 then 0x783ff55241e10e5c58ed5611fed544e190a else 0) else (if j = 84 then 0x2b77d4c101e0d2d483ff41112ff1215477b else 0)))) else (if j < 144 then (if j < 128 then (if j < 99 then (if j = 97 then 0x72ffff0529df10f698e4d30f6dc0b74e25e else 0) else (if j = 99 then 0x76bff621d5d552dc8cfd65cf9e9d24c8d82 else 0)) else (if j < 136 then (if j = 128 then 0x24b6943d20ec11f4e3cb4252cde95040fff else 0) else (if j = 136 then 0x7dbff59202e593fd347747943f74eeeed19 else 0))) else (if j < 150 then (if j < 147 then (if j = 144 then 0x7e7ff5b96ee3d47d70f14f8ebced24dedfd else 0) else (if j = 147 then 0x1032926d68f00cb5cfff54ca8ed19e307f2 else 0)) else (if j < 155 then (if j = 150 then 0x75c2e52f43ffe437fe209218d3d13338c else 0) else (if j < 160 then (if j = 155 then 0x7a7ffe652add18a5f8c2e64e4e80fe4d5b0 else 0) else (if j = 160 then 0x7a42c47f5332d5978f8740b7648d683fbff else 0)))))) else (if j < 266 then (if j < 229 then (if j < 191 then (if j < 177 then (if j = 163 then 0x16f3f5cd3f3c7a73efbb32d565bf94373ff else 0) else (if j = 177 then 0x79ffffc116e8d8b51c85ec8aefa8c052dac else 0)) else (if j < 208 then (if j = 191 then 0x703fff1972ea93a6245bfb8c2dcd44301da else 0) else (if j = 208 then 0x8c7ff591b8e298cd148941577d74f0f6d5c else 0))) else (if j < 245 then (if j < 237 then (if j = 229 then 0x2b7393e940d8d494bbec5b513ffd0b4ab4d else 0) else (if j = 237 then 0x8000144f2f461715d7c055f7d671123f383 else 0)) else (if j < 250 then (if j = 245 then 0x113404d1633cf8c3b3ff3f8bb707c9473a1 else 0) else (if j < 251 then (if j = 250 then 0x53001403a7495204ebd94538c7e9661979a else 0) else (if j = 251 then 0x2b383470efe7d5041fff4756ef14da46bbd else 0))))) else (if j < 336 then (if j < 287 then (if j < 279 then (if j = 266 then 0x95c0137b4c31941823c749bcd3a51947fec else 0) else (if j = 279 then 0x7c7dfe2902d59e15d4c9da8e5ffced5d550 else 0)) else (if j < 302 then (if j = 287 then 0x26e73613142bf63e3ff1b12e94f83313cc else 0) else (if j = 302 then 0x1eb312bd76e0d15523fc5e8b3ffd5243b75 else 0))) else (if j < 339 then (if j < 337 then (if j = 336 then 0xadf3496635fd3483ff31cc88ffc435b99 else 0) else (if j = 337 then 0x79bffec8dde258e5fcdbd1d0cf2c945ade3 else 0)) else (if j < 358 then (if j = 339 then 0x1e74c4054becce048fff424cbf99614c3b6 else 0) else (if j < 388 then (if j = 358 then 0x6c7ffdf17cdc1186e0c9de8ebd61363c21d else 0) else (if j = 388 then 0x970014fb6226959667d43fbeb50cda55ba4 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 348 then (if j < 333 then (if j = 162 then 0x8000170a33796745d63c8d22660e4c59672 else 0) else (if j = 333 then 0x80001c51af8954493189aa60c709c775dec else 0)) else (if j < 376 then (if j = 348 then 0x803ff8b1f8123a28c1c2a94e69c2c1226bb else 0) else (if j = 376 then 0x803ff7365b6e621a6d646d565991c0a7e23 else 0))) else (if j < 392 then (if j < 388 then (if j = 385 then 0x800010eeb9b58639178e7758988a4f8261f else 0) else (if j = 388 then 0x8000191e4785a9c531739a5838a6526adef else 0)) else (if j < 398 then (if j = 392 then 0x80001b1db04563a4c708945ef5ce6759e7e else 0) else (if j = 398 then 0x803ff566b0566a8bfcf7b95c6a99b033a30 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 168 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 168 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 168 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 168 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 168 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 168 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 168 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 168 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 168 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 168 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 168 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 168 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 168 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 168 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 168 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 168 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 168 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 168 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 168 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 168 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 168 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 168 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 168 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 168 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 168 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 168 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 168. -/
theorem checked : Rows 168 169 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row168

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
