import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row253

private def orth (j : Nat) : Nat := (if j < 148 then (if j < 98 then (if j < 48 then (if j < 20 then (if j = 15 then 0xe3fa185da61478148f4e5b8d83efef347ff else 0) else (if j < 39 then (if j = 20 then 0x7fbfff3d1ffad543a8e9fcce2e9cdc4c975 else 0) else (if j = 39 then 0x81fffdf93bf4d2c4b51bf4517da52143980 else 0))) else (if j < 73 then (if j < 50 then (if j = 48 then 0xd5f3544977ffd0852b26568d4d15794c3e4 else 0) else (if j = 50 then 0x8a3ff41dbdf48b8ef0f656880ffd36ee937 else 0)) else (if j < 87 then (if j = 73 then 0x7dbff45d3bf7105f3cff4dc8de7d1df3db0 else 0) else (if j = 87 then 0xe07277e9b7147944435a4d0f851f9e3bfff else 0)))) else (if j < 133 then (if j < 101 then (if j = 98 then 0xce38e58521ffd313cf5a4ad37ec4e655bb1 else 0) else (if j < 129 then (if j = 101 then 0x753ffeb4fcf2d3e3d159e2d38db48c5ddcd else 0) else (if j = 129 then 0xdf34452127ffcd458b5d54921e5d373ffc1 else 0))) else (if j < 138 then (if j < 137 then (if j = 133 then 0x85c016038e1759762b73337bf67d0952385 else 0) else (if j = 137 then 0x7d00151f642796486739393993f17d503cb else 0)) else (if j < 140 then (if j = 138 then 0xf3b3e635d900fc25af6956cb55e7d6287ff else 0) else (if j = 140 then 0x7b3fff7937f28f136d55e20d9e187c6460c else 0))))) else (if j < 257 then (if j < 227 then (if j < 173 then (if j = 148 then 0xa600155ba72a18e5f74f2c7556d589403bc else 0) else (if j < 216 then (if j = 173 then 0xee35a69978207ff3ef662c5786579c2c7f5 else 0) else (if j = 216 then 0xd9b7357126ffce14d76a450e8f014e543a6 else 0))) else (if j < 242 then (if j < 232 then (if j = 227 then 0x823ffeb918ef15f42915e40f5fa4bc5c964 else 0) else (if j = 232 then 0x8c3ff3f54ef68cff5d3661415f4d46e19c7 else 0)) else (if j < 244 then (if j = 242 then 0x787ffefd3fed09f4b183df129bf0815528a else 0) else (if j = 244 then 0x853ff52d38ea919e452952cbde6141e4d8d else 0)))) else (if j < 343 then (if j < 293 then (if j < 262 then (if j = 257 then 0xc9f5a55152ffd3941f1a4b926ca53d53bf9 else 0) else (if j = 262 then 0x847ff50177f2d14e9cc242912fb909f5918 else 0)) else (if j < 317 then (if j = 293 then 0x8a3ff4adf9e98bfda10f58ce9fe94ee90c8 else 0) else (if j = 317 then 0xe17614394fffcee4eb7b5a4caf912b4939b else 0))) else (if j < 363 then (if j < 362 then (if j = 343 then 0xf53b55f1c417fe84037936d016b7bb2f3ff else 0) else (if j = 362 then 0xe4f0476598063a957b6f610c74dfff367a7 else 0)) else (if j < 372 then (if j = 363 then 0x62c0156b5811d928037537fd4388f25fff9 else 0) else (if j = 372 then 0xcb3595c10cf85384ff2b4ad90c1121487ff else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 365 then (if j < 362 then (if j = 327 then 0x803fff0e1a2be32675a5cdd34aa5bbbd83a else 0) else (if j = 362 then 0x800016025186e7f7a5ad815eea69ae9c555 else 0)) else (if j < 379 then (if j = 365 then 0x803f6bb1bb036afad5e7c7d59b9968ce001 else 0) else (if j < 385 then (if j = 379 then 0x8000197eda30185a15fd8e25d9017a721e9 else 0) else (if j = 385 then 0x803f113a8effcd175a7d57a39ebce3abd27 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 253 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 253 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 253 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 253 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 253 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 253 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 253 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 253 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 253 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 253 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 253 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 253 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 253 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 253 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 253 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 253 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 253 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 253 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 253 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 253 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 253 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 253 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 253 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 253 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 253 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 253 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 253. -/
theorem checked : Rows 253 254 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row253

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
