import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row124

private def orth (j : Nat) : Nat := (if j < 193 then (if j < 80 then (if j < 62 then (if j < 46 then (if j < 7 then (if j = 4 then 0xe8f4cd68e8ffca45e5a1e8cede41b85b4bc else 0) else (if j = 7 then 0xd1724c695243beb5414bffd105bf0951135 else 0)) else (if j < 57 then (if j = 46 then 0xc7390cecd64f3ff4bd84f692b3b76060d2b else 0) else (if j = 57 then 0x75fff574d743bcd3fff2759981d7954377a else 0))) else (if j < 71 then (if j < 70 then (if j = 62 then 0x77fff569223cbd13e3c97a53f2cf434e7a8 else 0) else (if j = 70 then 0x8a801cc5c15609ceb96ce3d2c63d50e94c1 else 0)) else (if j < 72 then (if j = 71 then 0x78001d25be634bad515ed755849d7de5512 else 0) else (if j = 72 then 0x8efdd437be33f9d6513649f71517ff29d7d else 0)))) else (if j < 111 then (if j < 100 then (if j < 94 then (if j = 80 then 0xf0300d0563ffc416fd5df18a7e55b349526 else 0) else (if j = 94 then 0x8f7ff527de36fb2435406d35d53bd512d82 else 0)) else (if j < 104 then (if j = 100 then 0xd9362c9d02e447f62e3cffcf4e70fc4f538 else 0) else (if j = 104 then 0x827ff45fa537bbf5ad3c4afc257b9b3ad30 else 0))) else (if j < 151 then (if j < 141 then (if j = 111 then 0xe7b42ce971ef813639f6f74b4ffcfd39d8d else 0) else (if j = 141 then 0xd7ba0e291f37bd44b577d39123efff5614e else 0)) else (if j < 178 then (if j = 151 then 0x94bff51bac20bd15dd4456f7e67fc31dd4e else 0) else (if j = 178 then 0xdd76ddb534363ff4f94af292c59fa63b90e else 0))))) else (if j < 271 then (if j < 263 then (if j < 236 then (if j < 203 then (if j = 193 then 0x79bff4fd1e653b23139849d7a2f7d25936c else 0) else (if j = 203 then 0xeebd3da8fef2c5163dedfd4d2ffd2937933 else 0)) else (if j < 261 then (if j = 236 then 0xebb4de3d781ebff5093fe7ccc597d342155 else 0) else (if j = 261 then 0x857ff5b55019fad50fed935512b75b3d765 else 0))) else (if j < 267 then (if j < 265 then (if j = 263 then 0x6f3ff5f0fb4e7ca2fbc872d851cf5e5d36b else 0) else (if j = 265 then 0xe3f04cfd26f946a63dbdffcc9d8d745a0f8 else 0)) else (if j < 268 then (if j = 267 then 0xcbb71c153046bfe4b187ffd345870759102 else 0) else (if j = 268 then 0x903ff53fc2397c43656d807785b78f1b51e else 0)))) else (if j < 297 then (if j < 291 then (if j < 288 then (if j = 271 then 0x833ff2d3e2373d46253237fe649bf642915 else 0) else (if j = 288 then 0x64401cedeb5ec49e0596f2d904d0e7f28c0 else 0)) else (if j < 292 then (if j = 291 then 0x7d7ff4350f4b3c14b7ca4fd533fbaa3ffc7 else 0) else (if j = 292 then 0x95801c116566ce1e1d93c59375e9e0ddce2 else 0))) else (if j < 353 then (if j < 321 then (if j = 297 then 0x84fff373ea3f7c64fd385d3a940bed2ed39 else 0) else (if j = 321 then 0xe0b58cc17c32bff51944fb4f769f4140533 else 0)) else (if j < 354 then (if j = 353 then 0xdaf6ad394c403ff45950fd0de47b6559547 else 0) else (if j < 359 then (if j = 354 then 0xd27a6db5113e7ff3f18ef614144f8e5b8d9 else 0) else (if j = 359 then 0x92ff94cbbc263936e52e3eb535dfff209bc else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j = 386 then 0x803ff750d6bb136da9cb5530f6ceec5bd8f else 0) else (if j < 407 then (if j = 402 then 0x803ff15269a164c9f1f7342b03a3b29d170 else 0) else (if j = 407 then 0x803ce92ec9c28e5bf0016498266f0365ab9 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 124 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 124 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 124 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 124 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 124 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 124 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 124 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 124 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 124 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 124 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 124 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 124 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 124 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 124 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 124 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 124 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 124 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 124 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 124 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 124 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 124 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 124 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 124 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 124 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 124 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 124 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 124. -/
theorem checked : Rows 124 125 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row124

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
