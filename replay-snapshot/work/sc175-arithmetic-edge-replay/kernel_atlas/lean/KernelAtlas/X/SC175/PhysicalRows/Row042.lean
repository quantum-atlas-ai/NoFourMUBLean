import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row042

private def orth (j : Nat) : Nat := (if j < 140 then (if j < 89 then (if j < 48 then (if j < 20 then (if j = 8 then 0x795333ec791092efa0467f93d129383f2 else 0) else (if j < 39 then (if j = 20 then 0x714245876c377ff46d3c18f824a357799b4 else 0) else (if j = 39 then 0x6300164b67283e34397525bc8533565e587 else 0))) else (if j < 74 then (if j < 61 then (if j = 48 then 0xfc2ee47905ea081e0e316c0b9e2166ffcaa else 0) else (if j = 61 then 0x88001e75515197ddf4d3cbd88670cfe0d5b else 0)) else (if j < 81 then (if j = 74 then 0x5b001527a44e0f4e794852bae3ad3fe6148 else 0) else (if j = 81 then 0x790015a3d64ad03e39074435c4c528fe542 else 0)))) else (if j < 108 then (if j < 101 then (if j < 98 then (if j = 89 then 0x157b2343ce58cc74ebff47f7a14dbc7677f else 0) else (if j = 98 then 0xefb6a550b5ffcf7ed54c4b57df3d05ef0c6 else 0)) else (if j < 106 then (if j = 101 then 0x62c0162b9438bff279633e3c33efd659111 else 0) else (if j = 106 then 0x7b325fbe844b649bbe57bb6245c23abaf else 0))) else (if j < 133 then (if j < 129 then (if j = 108 then 0x89001fb4bb4e521e9558f616e4e12bea4ac else 0) else (if j = 129 then 0xf26d653cd1f24b5e75c55914ddcd3dffca1 else 0)) else (if j < 137 then (if j = 133 then 0x6c8015378a3651bf85533f7fe4dd40dad22 else 0) else (if j = 137 then 0x6ec014abab5a0a7ecd6950bb339d7eeb0f9 else 0))))) else (if j < 241 then (if j < 212 then (if j < 148 then (if j < 143 then (if j = 140 then 0x5f045607723e7ff2956f353e43db766494a else 0) else (if j = 143 then 0x8c801f7d2847d39e2518d91ab688cae74e9 else 0)) else (if j < 153 then (if j = 148 then 0x8d40154fb14f0e4e1d5543b5e5496ff4d01 else 0) else (if j = 153 then 0x1ef8d5f7925dd11297c52d37d505584dfff else 0))) else (if j < 219 then (if j < 216 then (if j = 212 then 0xd937a9a0c5dd366005f7491a8c737f77cba else 0) else (if j = 216 then 0xfd32b58cbfe5c9af1de63f4eaf1153ffd03 else 0)) else (if j < 227 then (if j = 219 then 0x66801ea1215d8e6e1956e76124691dc98f5 else 0) else (if j = 227 then 0x6a81047f61453ff36195313b23c36a7954b else 0)))) else (if j < 317 then (if j < 249 then (if j < 242 then (if j = 241 then 0x83401e911a4e55ae112beb1795691bd7909 else 0) else (if j = 242 then 0x4e839777812abfc2d946383ff443ad44d51 else 0)) else (if j < 257 then (if j = 249 then 0x840013cfc24d103e298b5af4d4bd42ff8da else 0) else (if j = 257 then 0xf5b7b4a10dffca1ed5766756ae694ef144c else 0))) else (if j < 347 then (if j < 334 then (if j = 317 then 0xf5ab44e88eeb4f3e220f4fca5ef50effd52 else 0) else (if j = 334 then 0xc75330ba47c12440f83507ff2d59f49348 else 0)) else (if j < 363 then (if j = 347 then 0xf354473b06b50e29bd335bff3a56b49fb0 else 0) else (if j = 363 then 0x56c2c43f594e908f3d8757fff3bd68ca123 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 372 then (if j < 317 then (if j = 255 then 0x8000137dfd6db356ee7f715ab856d56f5e8 else 0) else (if j < 363 then (if j = 317 then 0x800017aebf98dc4899088ba4e6e29065da5 else 0) else (if j = 363 then 0x800016be29912714b247865569827e7a9c9 else 0))) else (if j < 401 then (if j < 378 then (if j = 372 then 0x80001931b22ced0692db899b76fe4d6d263 else 0) else (if j = 378 then 0x80001b21da94a42655358c1a79aa7076974 else 0)) else (if j < 402 then (if j = 401 then 0x803ff6acd69b65a48f955bdc8c11ef9d162 else 0) else (if j = 402 then 0x800012335793c8fdd1cb67a1b8ee578fd76 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 42 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 42 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 42 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 42 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 42 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 42 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 42 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 42 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 42 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 42 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 42 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 42 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 42 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 42 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 42 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 42 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 42 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 42 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 42 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 42 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 42 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 42 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 42 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 42 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 42 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 42 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 42. -/
theorem checked : Rows 42 43 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row042

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
