import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row198
private def orth (j : Nat) : Nat := (if j < 284 then (if j < 256 then (if j < 221 then (if j < 215 then (if j = 209 then 0x7f7fff68e8f29085810ced92fdfcdf3b1d1 else 0) else (if j = 215 then 0xd3baa49122ffcf157b6b484e1ef95f4abb8 else 0)) else (if j < 248 then (if j = 221 then 0x78bff40587ec516e013165880e753cddd9b else 0) else (if j = 248 then 0xbffa236968ff4b66f74d59ccdd35ba31bff else 0))) else (if j < 269 then (if j < 264 then (if j = 256 then 0x6f3ff35617eb8d7dd51b6d08bf495ce3507 else 0) else (if j = 264 then 0xcbbef33b3b3916c8e76d4ff2a489b7303ff else 0)) else (if j < 278 then (if j = 269 then 0xec7c951b9313d85737872fba155d523e7ff else 0) else (if j < 282 then (if j = 278 then 0xc138a3d965f950c62b2a5b126c7d7337bff else 0) else (if j = 282 then 0x883fbffd26e585666557d011ed147e472c4 else 0))))) else (if j < 341 then (if j < 311 then (if j < 307 then (if j = 284 then 0xad8056219f2dfe6417373917663b662cfff else 0) else (if j = 307 then 0xc73774395ffdd0057f3d4d0ded118948bff else 0)) else (if j < 335 then (if j = 311 then 0xbb82137db8373ff563363b941a1f742db21 else 0) else (if j = 335 then 0x7cfd5ffcfbec93c49cf1e34f3f20ae525c2 else 0))) else (if j < 380 then (if j < 349 then (if j = 341 then 0x7b7ff43992f0532dd4f84e8f9d852df6166 else 0) else (if j = 349 then 0x71bff485feea0c0cb94c5f0cbe1da7ded11 else 0)) else (if j < 386 then (if j = 380 then 0x93001465cf24bad65744550e1823922ff73 else 0) else (if j < 387 then (if j = 386 then 0x84bee41203ed531de89a58d42ffd00ea8b2 else 0) else (if j = 387 then 0x88ffff98b3ebd5c52514d813df5870571c1 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 355 then (if j = 341 then 0x80001a29d459aa08cd6aa31d580a7f561c6 else 0) else (if j < 377 then (if j = 355 then 0x800017d66e4264f9edca7cde485a8b82d7d else 0) else (if j = 377 then 0x8000156aaf816557d9a7851c680ebf7bd75 else 0))) else (if j < 404 then (if j < 402 then (if j = 391 then 0x8000193e564e6c6571ff98625835b96a20c else 0) else (if j = 402 then 0x800012d6579c08ac5ee37755e91a78869ed else 0)) else (if j < 406 then (if j = 404 then 0x803ff786de35d4ce8d7bc108da431520a48 else 0) else (if j = 406 then 0x803ff8261bab039ec1477132d7d9da48e1a else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 198 orth unbiased (198 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 198 orth unbiased (198 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 198 orth unbiased (198 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 198 orth unbiased (198 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 198 orth unbiased (198 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 198 orth unbiased (198 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 198 orth unbiased (198 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 198 orth unbiased (198 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 198 orth unbiased (198 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 198 orth unbiased (198 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 198 orth unbiased (198 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 198 orth unbiased (198 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 198 orth unbiased (198 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 2 (fun d => checkPair 198 orth unbiased (198 + (208 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 198 pass both released edge tests. -/
theorem checked : Rows 198 199 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 2)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row198

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
