import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row269

private def orth (j : Nat) : Nat := (if j < 143 then (if j < 98 then (if j < 61 then (if j < 17 then (if j = 8 then 0x56e72b3799e96329f57573ff4d53e25b9c else 0) else (if j < 48 then (if j = 17 then 0x23359ed4018720e1cbafe41a13acd96477a else 0) else (if j = 48 then 0xfff5f2b13ee1ca7e9a427989be1d98f009f else 0))) else (if j < 81 then (if j < 74 then (if j = 61 then 0x98821ffd2558574dd094d416261c8ef795b else 0) else (if j = 74 then 0x75c013eb746451bea53d5cba838d4adf53b else 0)) else (if j < 89 then (if j = 81 then 0x9280145bbd5f120e74f352b584452effd21 else 0) else (if j = 89 then 0x174a1efb07b5023a3ff533fb09dcf51380 else 0)))) else (if j < 129 then (if j < 106 then (if j < 101 then (if j = 98 then 0xebfd93bcf6f6138f553554d6cffcf0de4d9 else 0) else (if j = 101 then 0x7d4014b76a51fd63816b4bf5b333ba6e936 else 0)) else (if j < 108 then (if j = 106 then 0x70f19f5fa6d1943779633eb2e9d820f73 else 0) else (if j = 108 then 0x96450ffcca5a93bdbd22e557a4f10eec8f6 else 0))) else (if j < 137 then (if j < 133 then (if j = 129 then 0xfff58340faf3cbffbdb86052cea932ff47a else 0) else (if j = 133 then 0x8580140f624e141fb1364cfec4b540d8911 else 0)) else (if j < 140 then (if j = 137 then 0x86801383856e8ccf05535bfb931590e4cf1 else 0) else (if j = 140 then 0x7601f47f714cbff36d643f39e2ef6e77d5f else 0))))) else (if j < 227 then (if j < 153 then (if j < 146 then (if j = 143 then 0x9984effd1d53149d78f1d3595674a3f011d else 0) else (if j < 148 then (if j = 146 then 0x80011ffd41658ebd30f3d0df35cc93de54a else 0) else (if j = 148 then 0xa900141f8c64500ec52c523614998df60cc else 0))) else (if j < 216 then (if j < 198 then (if j = 153 then 0x7f2e49f82851350dbd838be1531402cbff else 0) else (if j = 198 then 0x13fc92fba155d523e7ff51b9313d8573787 else 0)) else (if j < 219 then (if j = 216 then 0xfffa73e4f9d90cdfe5e44d4b7f7d6af34fd else 0) else (if j = 219 then 0x78015ffd0a630f0df8fde31f945cc9dc52a else 0)))) else (if j < 249 then (if j < 242 then (if j < 241 then (if j = 227 then 0x82c012e33a5c3eb439a6453492935691d62 else 0) else (if j = 241 then 0x94415ffcf156157e10ddebd66518deeb91a else 0)) else (if j < 246 then (if j = 242 then 0x65802607843afff375353cbc43a3a45516a else 0) else (if j = 246 then 0x7543effd4e5c0eadb0ecc96465e464dcd45 else 0))) else (if j < 347 then (if j < 334 then (if j = 249 then 0x9a8012bfaa5e511e698262f5f43150fd8c3 else 0) else (if j = 334 then 0x12ebb2d73b9b5813c7315cfff3d5a836318 else 0)) else (if j < 363 then (if j = 347 then 0x126bd4234e8d9682078b483ff4a56e36f6e else 0) else (if j = 363 then 0x6d0273532664124f657a5cfff3cd69c1d2b else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 372 then (if j < 317 then (if j = 255 then 0x800013c61d6c70573e6d811be72ae566df4 else 0) else (if j < 363 then (if j = 317 then 0x800018269295de4829209e23e56675651e7 else 0) else (if j = 363 then 0x8000178e3485e5448e5ba7d3f72e487a626 else 0))) else (if j < 378 then (if j = 372 then 0x800019a57c2d6de652f59f57e58e4075e8c else 0) else (if j < 402 then (if j = 378 then 0x80001aa9dd836327a152a556f7d26584193 else 0) else (if j = 402 then 0x800013b31b8a8bbc95ee7c1d885e5b81dbe else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 269 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 269 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 269 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 269 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 269 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 269 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 269 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 269 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 269 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 269 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 269 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 269 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 269 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 269 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 269 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 269 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 269 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 269 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 269 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 269 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 269 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 269 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 269 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 269 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 269 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 269 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 269. -/
theorem checked : Rows 269 270 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row269

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
