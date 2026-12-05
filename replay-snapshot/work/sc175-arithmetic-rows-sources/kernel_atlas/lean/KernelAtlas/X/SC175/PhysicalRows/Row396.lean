import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row396

private def orth (j : Nat) : Nat := (if j < 101 then (if j < 48 then (if j < 39 then (if j = 20 then 0x753fffc0dff5190410c9fe107fa0a74a549 else 0) else (if j = 39 then 0x797ffe84f7f39894b0e5f6d2cec5054193d else 0)) else (if j < 50 then (if j = 48 then 0xd0f4d3a542ffd4c5d3175d108cf5394afe4 else 0) else (if j < 98 then (if j = 50 then 0x823ff35d81f28ffeb13458cb1e8d0bf1579 else 0) else (if j = 98 then 0xcb3ad460f5ffd574c36d51932edcc1547bf else 0)))) else (if j < 227 then (if j < 129 then (if j = 101 then 0x6d3fffa0b7f396e40d22f1141f3c5c57175 else 0) else (if j < 140 then (if j = 129 then 0xd975447902ffd1c5f3485653bddd1d42bcd else 0) else (if j = 140 then 0x727e3ffceeea93140536e990ff30415f9c0 else 0))) else (if j < 257 then (if j = 227 then 0x78bdbf10ede01a34dcf4e211cffcaa5b547 else 0) else (if j < 262 then (if j = 257 then 0xc436648d26ffd6854afe55540c8d1053fe8 else 0) else (if j = 262 then 0x7bbff44d5bee962df0fa4ed2de74e4f1d50 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 326 then (if j < 173 then (if j < 87 then (if j < 74 then (if j < 15 then (if j = 8 then 0x803ff3a34e0cf226f2b9a2b1d6e63d694bf else 0) else (if j = 15 then 0x8000176234a35c5845919ce36bbd18990ed else 0)) else (if j < 81 then (if j = 74 then 0x80001861cca72356bd9db11aabbdbc800e8 else 0) else (if j = 81 then 0x800019757f9423591959ac594acdbe940f9 else 0))) else (if j < 138 then (if j < 137 then (if j = 87 then 0x800018420c979a682dd5a5234ae93392502 else 0) else (if j = 137 then 0x80001815cfa91e7709dfacdb6b99a4868f4 else 0)) else (if j < 148 then (if j = 138 then 0x800017d23591da88fda8a2e42acd2396504 else 0) else (if j = 148 then 0x800019796e951fb885c3a9dada95b497cf4 else 0)))) else (if j < 250 then (if j < 242 then (if j < 232 then (if j = 173 then 0x80001a09ef8d157991a1b523aa4d0d9090f else 0) else (if j = 232 then 0x8000190ab36067f505c9a92b09459366d2d else 0)) else (if j < 244 then (if j = 242 then 0x800016327856a8096dc87de1e9221293d41 else 0) else (if j = 244 then 0x8000197a4457a5e63615aa65091dc465967 else 0))) else (if j < 293 then (if j < 287 then (if j = 250 then 0x803ff7e54fa45cbc3550932f1a10f7569ee else 0) else (if j = 287 then 0x803ffb09c1a354b795c083998b91f67859f else 0)) else (if j < 299 then (if j = 293 then 0x800018ca006b6126c65e9de3688dc16e9b5 else 0) else (if j = 299 then 0x803ff739fd499cf986df8f579e0d848f107 else 0))))) else (if j < 347 then (if j < 333 then (if j < 330 then (if j < 327 then (if j = 326 then 0x80001ae66e7cd205ae5ab4e2f9e97a7a121 else 0) else (if j = 327 then 0x803ffc89f2316318c5c5cb17d981a3b687b else 0)) else (if j < 332 then (if j = 330 then 0x803fffd1f15712f5da1cf6dd36c59a585a7 else 0) else (if j = 332 then 0x800019460da715a47a8e9e6629d9145a232 else 0))) else (if j < 343 then (if j < 336 then (if j = 333 then 0x803ffc197eb417e6cd7c5a59a88e9178a67 else 0) else (if j = 336 then 0x803ff8b5feac5c0701a48558bb21b4829db else 0)) else (if j < 346 then (if j = 343 then 0x800019d63a8b95696574ad250a4d0c93111 else 0) else (if j = 346 then 0x800018f20a9d56a8a5b39e62fa395591130 else 0)))) else (if j < 388 then (if j < 368 then (if j < 348 then (if j = 347 then 0x803ff50f8705ec17069d97f286be416e8cf else 0) else (if j = 348 then 0x803ff5fe1c2971d7d2aeb0a07ca8db6c182 else 0)) else (if j < 371 then (if j = 368 then 0x803ff62cc6cb6d29415f80abff280eb04a6 else 0) else (if j = 371 then 0x803ff6cb2561d7f4daed980f7cd1b19e14c else 0))) else (if j < 392 then (if j < 389 then (if j = 388 then 0x803ff62e09b023684167a12a19cd0b65dc6 else 0) else (if j = 389 then 0x803e2ae53052583533ff4d2a86453184353 else 0)) else (if j < 403 then (if j = 392 then 0x800019f5e74f5297c3467ce22c94ea785fa else 0) else (if j = 403 then 0x803c9ffdeb635ab5518adf1e16119d611fd else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 396 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 396 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 396 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 396 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 396 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 396 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 396 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 396 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 396 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 396 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 396 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 396 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 396 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 396 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 396 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 396 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 396 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 396 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 396 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 396 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 396 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 396 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 396 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 396 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 396 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 396 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 396. -/
theorem checked : Rows 396 397 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row396

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
