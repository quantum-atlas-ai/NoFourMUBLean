import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row232
private def orth (j : Nat) : Nat := (if j < 308 then (if j < 272 then (if j < 254 then (if j = 253 then 0x743ff61415f4d46e19c73f54ef68cff5d36 else 0) else (if j = 254 then 0x908043afd068cf745797463ff2dd744cb8c else 0)) else (if j < 282 then (if j = 272 then 0xd2f74513c73a91ee356047bff4053dd3159 else 0) else (if j < 284 then (if j = 282 then 0x85bffe24c5629dbd80eccdd655f4f2fd500 else 0) else (if j = 284 then 0xf03172c3c639bff571490bfb84c76a86965 else 0)))) else (if j < 335 then (if j < 311 then (if j = 308 then 0xc8f36543f24614ec414852efc58110ffd4a else 0) else (if j < 314 then (if j = 311 then 0xe433962fd8233e64b4fe173ff5079055180 else 0) else (if j = 314 then 0xde74a44bff45cf6dd56e47b9c4995af6ceb else 0))) else (if j < 361 then (if j = 335 then 0x887ffd78d763984d6d5ee5dbf45d4acf10e else 0) else (if j < 380 then (if j = 361 then 0x758014b7d662cfa37f993e3ba4653644fec else 0) else (if j = 380 then 0xe66df5efa63d7c736949393ff4238c51543 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 377 then (if j = 355 then 0x800017a2e2545d58c5e06b6968024552a2e else 0) else (if j = 377 then 0x8000154afd961f2639d8622a589e3d4c63f else 0)) else (if j < 396 then (if j = 386 then 0x803ab62401b2ed29aa6f736a056726162bd else 0) else (if j < 404 then (if j = 396 then 0x80001a92b09459366d2d90ab36067f505c9 else 0) else (if j = 404 then 0x803ff635367e113b6b58baeb335ecc85ca7 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 232 orth unbiased (232 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 232 orth unbiased (232 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 232 orth unbiased (232 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 232 orth unbiased (232 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 232 orth unbiased (232 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 232 orth unbiased (232 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 232 orth unbiased (232 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 232 orth unbiased (232 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 232 orth unbiased (232 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 232 orth unbiased (232 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 232 orth unbiased (232 + (160 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 232 pass both released edge tests. -/
theorem checked : Rows 232 233 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row232

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
