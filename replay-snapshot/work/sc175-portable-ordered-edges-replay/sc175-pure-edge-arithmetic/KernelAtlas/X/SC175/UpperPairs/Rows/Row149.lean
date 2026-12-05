import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row149
private def orth (j : Nat) : Nat := (if j < 236 then (if j < 203 then (if j < 184 then (if j < 178 then (if j = 151 then 0xd3b0361b2ef515e6d095b10ce0d2bffcdc else 0) else (if j = 178 then 0x810013d941417fb55f713d979883862bf3b else 0)) else (if j < 197 then (if j = 184 then 0xf1ec833b772857e90f5a4eb8a329424cbff else 0) else (if j = 197 then 0xe9a9733f0d3c18cadef056b3a17da55a7ff else 0))) else (if j < 222 then (if j < 211 then (if j = 203 then 0x8840135542ec52564b8162132e5539357a2 else 0) else (if j = 211 then 0xf8b563c3d718d587a39540bff3e50e493d4 else 0)) else (if j < 225 then (if j = 222 then 0xf02d52737e4495395f2a59b2b355f32a7ff else 0) else (if j = 225 then 0x7d005ffd00e34f9640ebe552be44d83e5de else 0)))) else (if j < 281 then (if j < 268 then (if j < 265 then (if j = 236 then 0x67c012e196463c35eb5d4ad1d9cf80386e4 else 0) else (if j = 265 then 0x6380150518eed2c5576c46d14e2d61513a1 else 0)) else (if j < 270 then (if j = 268 then 0x873438e2dde4ede0509750f1ffd42e007a else 0) else (if j = 270 then 0x5dc53f5cb9d85a157910ce948ffc9764157 else 0))) else (if j < 354 then (if j < 304 then (if j = 281 then 0xd7b60dbba02ba3d81801ddf47730ed3c998 else 0) else (if j = 304 then 0x7f821ffd31d08c661542d1d26d308b6063b else 0)) else (if j < 364 then (if j = 354 then 0x9bc015e5373afda40f8836d775d36b39fe8 else 0) else (if j = 364 then 0xfff3620faf359348ff8552bc62e17437be7 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 353 then (if j < 297 then (if j = 203 then 0x80001721f36e2679f9a8a36397063a76d64 else 0) else (if j < 330 then (if j = 297 then 0x80001726857daa7465fd9a6877122a5d1ad else 0) else (if j = 330 then 0x8000195dcfa315f7820f9f5b496a237dd5c else 0))) else (if j < 354 then (if j = 353 then 0x800019f67d9715383949a662e7edc07e585 else 0) else (if j < 386 then (if j = 354 then 0x800017f1ba9ad957ee4ea3e16865dc7e56c else 0) else (if j = 386 then 0x803ff595f1949c89ce1e8519ca1dcaa955a else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 149 orth unbiased (149 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 149 orth unbiased (149 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 149 orth unbiased (149 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 149 orth unbiased (149 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 149 orth unbiased (149 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 149 orth unbiased (149 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 149 orth unbiased (149 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 149 orth unbiased (149 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 149 orth unbiased (149 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 149 orth unbiased (149 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 149 orth unbiased (149 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 149 orth unbiased (149 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 149 orth unbiased (149 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 149 orth unbiased (149 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 149 orth unbiased (149 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 149 orth unbiased (149 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 3 (fun d => checkPair 149 orth unbiased (149 + (256 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 149 pass both released edge tests. -/
theorem checked : Rows 149 150 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row149

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
