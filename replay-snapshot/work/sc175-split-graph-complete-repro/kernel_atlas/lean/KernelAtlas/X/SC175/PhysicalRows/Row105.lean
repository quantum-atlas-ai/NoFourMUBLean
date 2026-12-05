import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row105

private def orth (j : Nat) : Nat := (if j < 191 then (if j < 97 then (if j < 43 then (if j < 25 then (if j < 16 then (if j = 14 then 0x7ffff4c910d2545e459f56d39e5d32de12b else 0) else (if j = 16 then 0x2abb036baa64ce9ffd02487e13b973f2cd3 else 0)) else (if j < 35 then (if j = 25 then 0x7e0015b36c5ebab27d645476f2e3e560921 else 0) else (if j = 35 then 0x23b2e4b3548756816ba13b3ff4915a41b91 else 0))) else (if j < 77 then (if j < 58 then (if j = 43 then 0x1ab90477c956d13ffcae457e4384f9f6553 else 0) else (if j = 58 then 0x893ff45d4fde511e29866d994cf549e10ad else 0)) else (if j < 91 then (if j = 77 then 0x823fffc8c360105ee90cee5c5388e3ed908 else 0) else (if j = 91 then 0x7d3ece58017ba1e253c8e55883f0e06af5c else 0)))) else (if j < 155 then (if j < 149 then (if j < 109 then (if j = 97 then 0x70fedf89095658be589bd6d6b5dc7bffd49 else 0) else (if j = 109 then 0x2ff524175858d38f99214efff3fd35d0551 else 0)) else (if j < 150 then (if j = 149 then 0xcb5e437915e9801cff5323ff2c94e6a391 else 0) else (if j = 150 then 0x57c015f368463e63a534363ab2ef84661a7 else 0))) else (if j < 169 then (if j < 163 then (if j = 155 then 0x827fcffcf550d42e88e6e559c59c8ef5506 else 0) else (if j = 163 then 0x5a0013d331623b93b1ae487512af6a8795c else 0)) else (if j < 177 then (if j = 169 then 0x7b3ff45cdce7d40e9d875dd3fe38f0f64f3 else 0) else (if j < 190 then (if j = 177 then 0x817fff0d105a144e8cdfe8da448cc9e094b else 0) else (if j = 190 then 0x25f944078a4dd45ffcfa42fd54fd2bedd00 else 0)))))) else (if j < 289 then (if j < 231 then (if j < 210 then (if j < 204 then (if j = 191 then 0x82ff2ffca64f989ee8dbf7d14458fcfd904 else 0) else (if j = 204 then 0x857ff4f145c2cefdfe0664903d0189e6d07 else 0)) else (if j < 230 then (if j = 210 then 0x20f794a3798815b19b7e43397594fe3efff else 0) else (if j = 230 then 0x193ff2e3a07f535293d2417ea2c560473e4 else 0))) else (if j < 245 then (if j < 235 then (if j = 231 then 0x86bff3e8eadc4fce7213614c1e7537f9103 else 0) else (if j = 235 then 0x83bff53d75e354be1cdd5ba40d5939c1cbc else 0)) else (if j < 279 then (if j = 245 then 0x5dc0253b9c4e3ff1f1643dbdc24fab6f933 else 0) else (if j < 287 then (if j = 279 then 0x807fffd538654acdbd23d763755482dd121 else 0) else (if j = 287 then 0x6b80161f5843b764418d4577f47b4c6ad58 else 0))))) else (if j < 336 then (if j < 299 then (if j < 290 then (if j = 289 then 0x37b9439bb8694fae8d205a34941974ffcd6 else 0) else (if j = 290 then 0x30f9637b3e9c5552f363487ff4298e3377b else 0)) else (if j < 325 then (if j = 299 then 0x2b76842bb651d4bead034db5756111ffd0a else 0) else (if j = 325 then 0x2f3c22ffaa614fdffd1658bea2c935eed11 else 0))) else (if j < 358 then (if j < 337 then (if j = 336 then 0x7700169782423a72e96f45fce3bf9859d2d else 0) else (if j = 337 then 0x72bfffd5235912ee94b1d2dfe5bc36ef556 else 0)) else (if j < 371 then (if j = 358 then 0x793bbf50dc56986dbd00d71445d4dfffd0c else 0) else (if j < 384 then (if j = 371 then 0x3b37d41f3069105f913c4f7ff3cd9fc3923 else 0) else (if j = 384 then 0x793ff56526da15ceb90f44ddee8d2ec9918 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 390 then (if j < 333 then (if j = 325 then 0x800016c9cd9fe516ae069757b7ce227da1d else 0) else (if j = 333 then 0x80001d1d2ba3d1c791ffac9997fdac7ce17 else 0)) else (if j < 407 then (if j = 390 then 0x800019c1b0b5a0188ce5961798c6208bdae else 0) else (if j = 407 then 0x803a1f45d0945ed88001e621e491e2519fd else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 105 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 105 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 105 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 105 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 105 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 105 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 105 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 105 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 105 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 105 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 105 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 105 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 105 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 105 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 105 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 105 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 105 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 105 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 105 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 105 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 105 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 105 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 105 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 105 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 105 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 105 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 105. -/
theorem checked : Rows 105 106 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row105

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
