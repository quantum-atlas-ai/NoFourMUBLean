import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row117
private def orth (j : Nat) : Nat := (if j < 271 then (if j < 236 then (if j < 172 then (if j < 151 then (if j = 141 then 0xd0f73f515f573634090cccd29427ff4b170 else 0) else (if j < 170 then (if j = 151 then 0x883ff4ef3f463946514569b63543503f959 else 0) else (if j = 170 then 0x378aa266456b401e37e86d4d435985e7b7e else 0))) else (if j < 178 then (if j = 172 then 0xacc22e21a260500ec0a4ffc7e61180cf542 else 0) else (if j < 193 then (if j = 178 then 0xe978afed5748fec3e8a4fb51652bff2ad0a else 0) else (if j = 193 then 0x7bbd436d77833632fb814994c39bff4e771 else 0)))) else (if j < 265 then (if j < 261 then (if j = 236 then 0xee74cff5993cfba41cb6ebcba56bff37d5f else 0) else (if j < 263 then (if j = 261 then 0x89bf62d5904438a48bff7dd282ebbd3a382 else 0) else (if j = 263 then 0x72bff3b14f6db98287d5629661e3ca50f8b else 0))) else (if j < 267 then (if j = 265 then 0xfcb2df7116ffcdb47916fc499e5dd3560b4 else 0) else (if j < 268 then (if j = 267 then 0xd3b90e315658bce3b102ffd3b4fb5a4ccfb else 0) else (if j = 268 then 0x813ff4935161f8540d7c8b36d3ff2047d29 else 0))))) else (if j < 312 then (if j < 291 then (if j < 274 then (if j = 271 then 0x76fff233925b7b368122433f3347b754928 else 0) else (if j < 288 then (if j = 274 then 0x3a8341da437cc01e33c8650d32bda9f7b63 else 0) else (if j = 288 then 0x6f003e39e060457e9914ffd60374f3f70f6 else 0))) else (if j < 292 then (if j = 291 then 0x7f7ff1c1536a39b43feb49d0c447fd377e1 else 0) else (if j < 297 then (if j = 292 then 0xa2801e314b610e0f18ffe68aa4e5d1e4d20 else 0) else (if j = 297 then 0x7a3ff3539b5d3aa5152e687ba2d79d45d3d else 0)))) else (if j < 353 then (if j < 321 then (if j = 312 then 0x847ff3edab3d77b457d68bd1d2af6d4cb69 else 0) else (if j < 322 then (if j = 321 then 0xeb373f0da744bc8454a7ffced66b8f32921 else 0) else (if j = 322 then 0x8a001dc1cc5b4f3e24dbea4fa5713be313a else 0))) else (if j < 354 then (if j = 353 then 0xe4395f79514bff239cc9ffcd93efcf4a536 else 0) else (if j < 381 then (if j = 354 then 0xd6bc7fdd1f4f3cd2f923eed4f3e3ff474e3 else 0) else (if j = 381 then 0x803ff37d886f78934f80595183efc251781 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 321 then (if j = 297 then 0x800016ade3a25f3712328017a845d29225b else 0) else (if j = 321 then 0x80001712546a538ac65669ddd685dfa2e71 else 0)) else (if j < 407 then (if j = 386 then 0x803ff7a8efbb165c6dba77eac556d6611c6 else 0) else (if j = 407 then 0x803bc7beaac6547c18018392e6467f71aef else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 117 orth unbiased (117 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 3 (fun d => checkPair 117 orth unbiased (117 + (288 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 117 pass both released edge tests. -/
theorem checked : Rows 117 118 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window272
  · exact window288
end Row117

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
