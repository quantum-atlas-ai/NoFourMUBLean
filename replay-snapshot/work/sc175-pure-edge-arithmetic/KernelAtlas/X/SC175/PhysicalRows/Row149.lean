import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row149

private def orth (j : Nat) : Nat := (if j < 178 then (if j < 100 then (if j < 46 then (if j < 6 then (if j = 4 then 0x7d0013d529f750660f7d5051cdb15b3abf1 else 0) else (if j < 12 then (if j = 6 then 0x66c3fffd03de95a550d6e450bef4d953d80 else 0) else (if j = 12 then 0x5d00bfe884e71bf528dcf113bffcd64bcfc else 0))) else (if j < 80 then (if j < 72 then (if j = 46 then 0x9cc016c134473b243342411b150f7243b88 else 0) else (if j = 72 then 0x18bf63b4ebf8d26ffd2158493e04dcf41e0 else 0)) else (if j < 94 then (if j = 80 then 0x60c0139166e94f76b36e5e0dae8d993fb74 else 0) else (if j = 94 then 0xdb50431afeb92ce98c55a910ffcf4edcdc else 0)))) else (if j < 118 then (if j < 105 then (if j < 104 then (if j = 100 then 0x78c014b4f6ed55e53f7a4e556e89074ef8d else 0) else (if j = 104 then 0x47bb33992ffc83eed636445fe5198e4155 else 0)) else (if j < 111 then (if j = 105 then 0xf3b5e323ff2c94e6a391437915e9801cff5 else 0) else (if j = 111 then 0x67c0137946e6d3c5af9a61900fed2845f41 else 0))) else (if j < 145 then (if j < 141 then (if j = 118 then 0x72c01fdcb2e0d4c5ad1cdbd58ef48657998 else 0) else (if j = 141 then 0x9340150979307ac5bb6b5991e587b134b99 else 0)) else (if j < 151 then (if j = 145 then 0x77845ffcdfde12d4b94fc894ee70406c204 else 0) else (if j = 151 then 0xd3b0361b2ef515e6d095b10ce0d2bffcdc else 0))))) else (if j < 236 then (if j < 203 then (if j < 184 then (if j = 178 then 0x810013d941417fb55f713d979883862bf3b else 0) else (if j < 197 then (if j = 184 then 0xf1ec833b772857e90f5a4eb8a329424cbff else 0) else (if j = 197 then 0xe9a9733f0d3c18cadef056b3a17da55a7ff else 0))) else (if j < 222 then (if j < 211 then (if j = 203 then 0x8840135542ec52564b8162132e5539357a2 else 0) else (if j = 211 then 0xf8b563c3d718d587a39540bff3e50e493d4 else 0)) else (if j < 225 then (if j = 222 then 0xf02d52737e4495395f2a59b2b355f32a7ff else 0) else (if j = 225 then 0x7d005ffd00e34f9640ebe552be44d83e5de else 0)))) else (if j < 281 then (if j < 268 then (if j < 265 then (if j = 236 then 0x67c012e196463c35eb5d4ad1d9cf80386e4 else 0) else (if j = 265 then 0x6380150518eed2c5576c46d14e2d61513a1 else 0)) else (if j < 270 then (if j = 268 then 0x873438e2dde4ede0509750f1ffd42e007a else 0) else (if j = 270 then 0x5dc53f5cb9d85a157910ce948ffc9764157 else 0))) else (if j < 354 then (if j < 304 then (if j = 281 then 0xd7b60dbba02ba3d81801ddf47730ed3c998 else 0) else (if j = 304 then 0x7f821ffd31d08c661542d1d26d308b6063b else 0)) else (if j < 364 then (if j = 354 then 0x9bc015e5373afda40f8836d775d36b39fe8 else 0) else (if j = 364 then 0xfff3620faf359348ff8552bc62e17437be7 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 353 then (if j < 297 then (if j = 203 then 0x80001721f36e2679f9a8a36397063a76d64 else 0) else (if j < 330 then (if j = 297 then 0x80001726857daa7465fd9a6877122a5d1ad else 0) else (if j = 330 then 0x8000195dcfa315f7820f9f5b496a237dd5c else 0))) else (if j < 354 then (if j = 353 then 0x800019f67d9715383949a662e7edc07e585 else 0) else (if j < 386 then (if j = 354 then 0x800017f1ba9ad957ee4ea3e16865dc7e56c else 0) else (if j = 386 then 0x803ff595f1949c89ce1e8519ca1dcaa955a else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 149 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 149 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 149 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 149 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 149 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 149 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 149 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 149 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 149 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 149 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 149 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 149 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 149 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 149 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 149 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 149 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 149 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 149 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 149 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 149 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 149 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 149 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 149 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 149 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 149 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 149 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 149. -/
theorem checked : Rows 149 150 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row149

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
