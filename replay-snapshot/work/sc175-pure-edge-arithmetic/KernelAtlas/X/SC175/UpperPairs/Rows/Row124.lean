import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row124
private def orth (j : Nat) : Nat := (if j < 268 then (if j < 236 then (if j < 178 then (if j < 151 then (if j = 141 then 0xd7ba0e291f37bd44b577d39123efff5614e else 0) else (if j = 151 then 0x94bff51bac20bd15dd4456f7e67fc31dd4e else 0)) else (if j < 193 then (if j = 178 then 0xdd76ddb534363ff4f94af292c59fa63b90e else 0) else (if j < 203 then (if j = 193 then 0x79bff4fd1e653b23139849d7a2f7d25936c else 0) else (if j = 203 then 0xeebd3da8fef2c5163dedfd4d2ffd2937933 else 0)))) else (if j < 263 then (if j < 261 then (if j = 236 then 0xebb4de3d781ebff5093fe7ccc597d342155 else 0) else (if j = 261 then 0x857ff5b55019fad50fed935512b75b3d765 else 0)) else (if j < 265 then (if j = 263 then 0x6f3ff5f0fb4e7ca2fbc872d851cf5e5d36b else 0) else (if j < 267 then (if j = 265 then 0xe3f04cfd26f946a63dbdffcc9d8d745a0f8 else 0) else (if j = 267 then 0xcbb71c153046bfe4b187ffd345870759102 else 0))))) else (if j < 297 then (if j < 288 then (if j < 271 then (if j = 268 then 0x903ff53fc2397c43656d807785b78f1b51e else 0) else (if j = 271 then 0x833ff2d3e2373d46253237fe649bf642915 else 0)) else (if j < 291 then (if j = 288 then 0x64401cedeb5ec49e0596f2d904d0e7f28c0 else 0) else (if j < 292 then (if j = 291 then 0x7d7ff4350f4b3c14b7ca4fd533fbaa3ffc7 else 0) else (if j = 292 then 0x95801c116566ce1e1d93c59375e9e0ddce2 else 0)))) else (if j < 353 then (if j < 321 then (if j = 297 then 0x84fff373ea3f7c64fd385d3a940bed2ed39 else 0) else (if j = 321 then 0xe0b58cc17c32bff51944fb4f769f4140533 else 0)) else (if j < 354 then (if j = 353 then 0xdaf6ad394c403ff45950fd0de47b6559547 else 0) else (if j < 359 then (if j = 354 then 0xd27a6db5113e7ff3f18ef614144f8e5b8d9 else 0) else (if j = 359 then 0x92ff94cbbc263936e52e3eb535dfff209bc else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j = 386 then 0x803ff750d6bb136da9cb5530f6ceec5bd8f else 0) else (if j < 407 then (if j = 402 then 0x803ff15269a164c9f1f7342b03a3b29d170 else 0) else (if j = 407 then 0x803ce92ec9c28e5bf0016498266f0365ab9 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 124 orth unbiased (124 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 124 orth unbiased (124 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 124 orth unbiased (124 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 124 orth unbiased (124 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 124 orth unbiased (124 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 124 orth unbiased (124 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 124 orth unbiased (124 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 124 orth unbiased (124 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 124 orth unbiased (124 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 124 orth unbiased (124 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 124 orth unbiased (124 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 124 orth unbiased (124 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 124 orth unbiased (124 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 124 orth unbiased (124 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 124 orth unbiased (124 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 124 orth unbiased (124 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 124 orth unbiased (124 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 12 (fun d => checkPair 124 orth unbiased (124 + (272 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 124 pass both released edge tests. -/
theorem checked : Rows 124 125 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window192
  · exact window208
  · exact window224
  · exact window240
  · exact window256
  · exact window272
end Row124

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
