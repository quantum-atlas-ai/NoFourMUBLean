import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row117

private def orth (j : Nat) : Nat := (if j < 178 then (if j < 72 then (if j < 56 then (if j < 45 then (if j < 7 then (if j = 4 then 0xf9f6cfc4f0ffd25434eedb0cbeb2345349c else 0) else (if j = 7 then 0xd5f2ede57956fc6490c8ffd10543384d535 else 0)) else (if j < 46 then (if j = 45 then 0x7fc2ad860f638cdd94cfffd224f8fedb535 else 0) else (if j = 46 then 0xd23c4f60f75dfff36ce0ff52829bcd5211e else 0))) else (if j < 62 then (if j < 57 then (if j = 56 then 0x50856005a4a14f3eb736654d8379e8d6b73 else 0) else (if j = 57 then 0x78fef30d3f6278f3a3ff6817b1fbe93d78a else 0)) else (if j < 70 then (if j = 62 then 0x7bfff2d16560bab37bdb6a111307a647bc2 else 0) else (if j < 71 then (if j = 70 then 0x95001e55ba54498f58f1fa4d352947f04f2 else 0) else (if j = 71 then 0x82401ebdb3634bae28cdef10536976ead45 else 0))))) else (if j < 111 then (if j < 94 then (if j < 80 then (if j = 72 then 0x847ff3bb864db906792859f743b7c23d182 else 0) else (if j = 80 then 0xfff0aed57dfb4dc5d491e447ae8a2949107 else 0)) else (if j < 100 then (if j = 94 then 0x813ff4c77858b6e4b9597e73f3af603c58c else 0) else (if j < 104 then (if j = 100 then 0xf03a0f64f2ec0d346d97ffcd8f31304fcee else 0) else (if j = 104 then 0x75bff3eb465db8863533583c341b435613d else 0)))) else (if j < 151 then (if j < 141 then (if j = 111 then 0xf1b43ea98ee5ca551d46e84a4ffd4f43560 else 0) else (if j = 141 then 0xd0f73f515f573634090cccd29427ff4b170 else 0)) else (if j < 170 then (if j = 151 then 0x883ff4ef3f463946514569b63543503f959 else 0) else (if j < 172 then (if j = 170 then 0x378aa266456b401e37e86d4d435985e7b7e else 0) else (if j = 172 then 0xacc22e21a260500ec0a4ffc7e61180cf542 else 0)))))) else (if j < 288 then (if j < 265 then (if j < 236 then (if j < 193 then (if j = 178 then 0xe978afed5748fec3e8a4fb51652bff2ad0a else 0) else (if j = 193 then 0x7bbd436d77833632fb814994c39bff4e771 else 0)) else (if j < 261 then (if j = 236 then 0xee74cff5993cfba41cb6ebcba56bff37d5f else 0) else (if j < 263 then (if j = 261 then 0x89bf62d5904438a48bff7dd282ebbd3a382 else 0) else (if j = 263 then 0x72bff3b14f6db98287d5629661e3ca50f8b else 0)))) else (if j < 268 then (if j < 267 then (if j = 265 then 0xfcb2df7116ffcdb47916fc499e5dd3560b4 else 0) else (if j = 267 then 0xd3b90e315658bce3b102ffd3b4fb5a4ccfb else 0)) else (if j < 271 then (if j = 268 then 0x813ff4935161f8540d7c8b36d3ff2047d29 else 0) else (if j < 274 then (if j = 271 then 0x76fff233925b7b368122433f3347b754928 else 0) else (if j = 274 then 0x3a8341da437cc01e33c8650d32bda9f7b63 else 0))))) else (if j < 321 then (if j < 292 then (if j < 291 then (if j = 288 then 0x6f003e39e060457e9914ffd60374f3f70f6 else 0) else (if j = 291 then 0x7f7ff1c1536a39b43feb49d0c447fd377e1 else 0)) else (if j < 297 then (if j = 292 then 0xa2801e314b610e0f18ffe68aa4e5d1e4d20 else 0) else (if j < 312 then (if j = 297 then 0x7a3ff3539b5d3aa5152e687ba2d79d45d3d else 0) else (if j = 312 then 0x847ff3edab3d77b457d68bd1d2af6d4cb69 else 0)))) else (if j < 353 then (if j < 322 then (if j = 321 then 0xeb373f0da744bc8454a7ffced66b8f32921 else 0) else (if j = 322 then 0x8a001dc1cc5b4f3e24dbea4fa5713be313a else 0)) else (if j < 354 then (if j = 353 then 0xe4395f79514bff239cc9ffcd93efcf4a536 else 0) else (if j < 381 then (if j = 354 then 0xd6bc7fdd1f4f3cd2f923eed4f3e3ff474e3 else 0) else (if j = 381 then 0x803ff37d886f78934f80595183efc251781 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 321 then (if j = 297 then 0x800016ade3a25f3712328017a845d29225b else 0) else (if j = 321 then 0x80001712546a538ac65669ddd685dfa2e71 else 0)) else (if j < 407 then (if j = 386 then 0x803ff7a8efbb165c6dba77eac556d6611c6 else 0) else (if j = 407 then 0x803bc7beaac6547c18018392e6467f71aef else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 117 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 117 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 117 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 117 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 117 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 117 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 117 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 117 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 117 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 117 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 117 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 117 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 117 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 117 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 117 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 117 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 117 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 117 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 117 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 117 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 117 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 117 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 117 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 117 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 117 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 117 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 117. -/
theorem checked : Rows 117 118 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row117

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
